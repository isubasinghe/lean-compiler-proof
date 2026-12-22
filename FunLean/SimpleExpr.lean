import Std.Data.HashMap

namespace SimpleExpr

abbrev Env := String -> Int

def env: Env
  | "x" => 5
  | "y" => 10
  | _ => 0

inductive Op where
  | add
  | multiply
  | minus
  deriving Repr

inductive Expr where
  | var: String -> Expr
  | const: Int -> Expr
  | binop: Op -> Expr -> Expr -> Expr
  deriving Repr

def x := Expr.var "x"
def lhs := Expr.binop Op.add x (Expr.const 2)
def rhs := Expr.binop Op.minus (Expr.const 3) x
def equation := Expr.binop Op.multiply lhs rhs


inductive StackInstr where
  | push: Int -> StackInstr
  | load: String -> StackInstr
  | apply: Op -> StackInstr
  deriving Repr


def compile: Expr -> List StackInstr
  | .var name => [.load name]
  | .const n => [.push n]
  | .binop op lhs rhs => [.apply op] ++ (compile lhs) ++ (compile rhs)


def eval (env: Env) (e: Expr) : Int :=
  match e with
  | .var name => env name
  | .const n => n
  | .binop op lhs rhs =>
    match op with
    | .add => (eval env lhs + eval env rhs)
    | .multiply => (eval env lhs * eval env rhs)
    | .minus => (eval env lhs - eval env rhs)


def evalStack (env: Env) (instrs: List StackInstr) : Option (List Int) :=
  match instrs with
  | [] => some []
  | instr :: rest =>
    match evalStack env rest with
    | none => none
    | some l =>
      match instr with
      | .push n => some (n :: l)
      | .load n => some (env n :: l)
      | .apply op =>
        match l with
        | [] => none
        | [_] => none
        | lhs :: rhs :: stack =>
          match op with
          | .add => some ((lhs + rhs) :: stack)
          | .multiply => some ((lhs * rhs) :: stack)
          | .minus => some ((lhs - rhs) :: stack)


#eval evalStack env (compile equation)

theorem compile_pushes_one (env : Env) (e : Expr)
    (rest : List StackInstr) (stack : List Int)
    (h : evalStack env rest = some stack) :
    ∃ v : Int,
      evalStack env (compile e ++ rest) = some (v :: stack) := by
        induction e generalizing rest stack with
        | var name =>
          unfold compile
          unfold evalStack
          simp
          rw [h]
          simp
        | const n => 
          unfold compile
          unfold evalStack
          simp
          rw [h]
          simp
        | binop op lhs rhs ilhs irhs => 
          obtain ⟨r, hr⟩ := irhs rest stack h
          obtain ⟨l, hl⟩ := ilhs (compile rhs ++ rest) (r :: stack) hr
          unfold compile
          unfold evalStack
          simp
          rw [hl]
          simp
          cases op <;> dsimp
          simp
          simp
          simp
          
          
theorem compile_well_defined (env: Env) (e: Expr):
    ∃ stack : List Int, evalStack env (compile e) = some stack := by
      obtain ⟨v, hv⟩ := compile_pushes_one env e [] [] rfl
      rw [List.append_nil] at hv
      rw [hv]
      simp

theorem compile_pushes_eval (env : Env) (e : Expr)
    (rest : List StackInstr) (stack : List Int)
    (h : evalStack env rest = some stack) :
    evalStack env (compile e ++ rest) =
      some (eval env e :: stack) := by
  induction e generalizing rest stack with
  | var name =>
    unfold compile
    simp
    unfold evalStack
    simp
    rw [h]
    simp
    unfold eval
    rfl
  | const n =>
    unfold compile
    simp
    unfold evalStack
    simp
    rw [h]
    simp
    unfold eval
    rfl
  | binop op lhs rhs ilhs irhs =>
    have hr := irhs rest stack h
    have hl := ilhs _ _ hr
    unfold compile
    simp
    rw [evalStack, hl]
    dsimp [eval]
    cases op
    simp
    simp
    simp

theorem eval_both_eq (env : Env) (e : Expr) :
    evalStack env (compile e) = some [eval env e] := by
      have h := compile_pushes_eval env e [] [] rfl
      rw [List.append_nil] at h
      rw [h]

end SimpleExpr
