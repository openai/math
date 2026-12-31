module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Positivity.Basic

/-!
# Absorbing polynomial losses

A tactic to concentrate on *which* costs are being incurred, not the particular
exponents in high-derivative estimates (which can become complicated expressions
in the order). See `cost`, `costs`.
-/

namespace OAI

public section

namespace Tactic.Cost

/-! Implementation. We certify costs bottom-up by constructing proofs of
`Bound`. Then `finish` (or `finish_one`) works for any larger exponent. Each
call of `cost` can request an exponent; the enclosing `costs` picks the max.
We don't have to compute exponents (only degrees in a weight). -/

structure Env where
  K : ℝ
  d : ℝ
  hK : 2 ≤ K
  hd : 0 ≤ d

theorem Env.K_one (e : Env) : 1 ≤ e.K := one_le_two.trans e.hK

-- Bound a subexpression: exponent p for the large parameter K; degree n in the weight d.
def Bound (e : Env) (x : ℝ) (p n : ℕ) : Prop := |x| ≤ e.K ^ p * e.d ^ n

variable {e : Env} {x y : ℝ} {p q m n : ℕ}

theorem base (e : Env) : Bound e e.K 1 0 := by
  simp [Bound, abs_of_nonneg (zero_le_one.trans e.K_one)]

theorem weight (e : Env) : Bound e e.d 0 1 := by simp [Bound, abs_of_nonneg e.hd]

theorem const (e : Env) (x : ℝ) : Bound e x ⌈|x|⌉₊ 0 := by
  rw [Bound, pow_zero, mul_one]
  refine (Nat.le_ceil _).trans ?_
  have (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  exact (this _).trans (pow_le_pow_left₀ (by positivity) e.hK _)

theorem via_le (h : x ≤ y) (hn : 0 ≤ x) (hy : Bound e y p n) : Bound e x p n :=
  (abs_of_nonneg hn).le.trans <| (h.trans (le_abs_self _)).trans hy

theorem via_exp (h : Bound e x p n) (hp : p ≤ q) : Bound e x q n :=
  le_trans h (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e.K_one hp) (pow_nonneg e.hd _))

theorem max_bound (hx : Bound e x p n) (hy : Bound e y q n) :
    Bound e (max x y) (max p q) n :=
  abs_max_le_max_abs_abs.trans <|
    max_le (via_exp hx (le_max_left ..)) (via_exp hy (le_max_right ..))

theorem add_bound (hx : Bound e x p n) (hy : Bound e y q n) :
    Bound e (x + y) (max p q + 1) n := by
  unfold Bound
  refine (abs_add_le ..).trans <| (add_le_add (via_exp hx (le_max_left p q))
    (via_exp hy (le_max_right p q))).trans ?_
  rw [← two_mul, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_right e.hK
    (mul_nonneg (pow_nonneg (zero_le_one.trans e.K_one) _) (pow_nonneg e.hd _))

theorem mul_bound (hx : Bound e x p n) (hy : Bound e y q m) :
    Bound e (x * y) (p + q) (n + m) := by
  rw [Bound, abs_mul, pow_add, pow_add, mul_mul_mul_comm]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem pow_bound (hx : Bound e x p 0) (k : ℕ) : Bound e (x ^ k) (p * k) 0 := by
  rw [Bound, abs_pow, pow_mul, pow_zero, mul_one]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Bound, pow_zero, mul_one] using hx) _

theorem finish (hx : Bound e x p 0) (h : p ≤ q) : x ≤ e.K ^ q :=
  (le_abs_self _).trans <| by simpa only [Bound, pow_zero, mul_one] using via_exp hx h

theorem finish_one (hx : Bound e x p 1) (h : p ≤ q) : x ≤ e.K ^ q * e.d :=
  (le_abs_self _).trans <| by simpa only [Bound, pow_one] using via_exp hx h

-- Record exponent requests by accumulating lower bounds on c.
def Permit (c p : ℕ) : Prop := p ≤ c

theorem takeLeft {c : ℕ} (h : Permit c (max p q)) : p ≤ c := (le_max_left ..).trans h
theorem keepRight {c : ℕ} (h : Permit c (max p q)) : Permit c q := (le_max_right ..).trans h

theorem choose (P : ℕ → Prop) (p : ℕ) (h : ∀ c, Permit c p → P c) :
    ∃ c, P c := ⟨_, h p (show p ≤ p from le_rfl)⟩

meta section
open Lean Meta Elab Tactic Qq

private def leArgs (t : Expr) : MetaM (Expr × Expr) := do
  let t ← instantiateMVars t
  match_expr t with
  | LE.le _ _ x y => return (x, y)
  | _ => throwError "expected _ ≤ _, got {t}"

private partial def bound (env K : Expr) (d? : Option Expr) (facts : List Expr)
    (x : Expr) : MetaM Expr := do
  unless ← isDefEq (← inferType x) (mkConst ``Real) do throwError "expected a real cost"
  let eq (a : Expr) := withReducible do
    return (← isDefEq (← inferType a) (mkConst ``Real)) && (← isDefEq a x)
  if ← eq K then return mkApp (mkConst ``base) env
  if let some d := d? then
    if ← eq d then return mkApp (mkConst ``weight) env
  let mut rest := facts
  for h in facts do
    rest := rest.tail
    let (a, b) ← leArgs (← inferType h)
    if ← eq a then
      return ← mkAppM ``via_le #[h, ← Mathlib.Meta.Positivity.proveNonneg a,
        ← bound env K d? rest b]
  let recur := bound env K d? facts
  let bin n a b := do mkAppM n #[← recur a, ← recur b]
  match_expr x with
  | HAdd.hAdd _ _ _ _ a b => bin ``add_bound a b
  | HMul.hMul _ _ _ _ a b => bin ``mul_bound a b
  | Max.max _ _ a b => bin ``max_bound a b
  | HPow.hPow _ β _ _ a b =>
    if ← isDefEq β (mkConst ``Nat) then
      mkAppM ``pow_bound #[← recur a, b]
    else mkAppM ``const #[env, x]
  | _ => mkAppM ``const #[env, x]

-- From `Permit c (max ?p₁ (max ?p₂ (... 0)))`, setting the first free request,
-- produce a proof of p ≤ c.
private partial def request (c p : Expr) : MetaM Expr := do
  for d in ← getLCtx do
    match_expr ← instantiateMVars d.type with
    | Permit c' w => if c == c' then return ← fill d.toExpr w
    | _ => pure ()
  throwError "no costs context found for {c}"
where
  fill (h w : Expr) : MetaM Expr := do
    match_expr w with
    | Max.max _ _ s t =>
      if s.isMVar then
        unless ← withAssignableSyntheticOpaque (isDefEq s p) do
          throwError "could not request exponent {p} (must be in scope at costs)"
        mkAppM ``takeLeft #[h]
      else fill (← mkAppM ``keepRight #[h]) t
    | _ => throwError "no more free requests"

private def solve (target : Expr) (facts : List Expr) : MetaM Expr := do
  let (x, rhs) ← leArgs target
  let (y, w?, lemmaName) ←
    match_expr rhs with
    | HMul.hMul _ _ _ _ y w => pure (y, some w, ``finish_one)
    | _ => pure (rhs, none, ``finish)
  let (K, c) ← match_expr y with
    | HPow.hPow _ _ _ _ a b => pure (a, b)
    | _ => throwError "expected polynomial budget K ^ C"
  unless ← isDefEq (← inferType K) (mkConst ``Real) do throwError "expected a real base"
  let K : Q(ℝ) := K
  let some hK ← withReducible <| findLocalDeclWithType? q(2 ≤ $K)
    | throwError "expected hypothesis 2 ≤ {K}"
  let d := w?.getD q((1 : ℝ))
  unless ← isDefEq (← inferType d) (mkConst ``Real) do throwError "expected a real weight"
  let env ← mkAppM ``Env.mk #[K, d, .fvar hK, ← Mathlib.Meta.Positivity.proveNonneg d]
  let h ← bound env K w? facts x
  match_expr ← inferType h with
  | Bound _ _ p _ => mkAppM lemmaName #[h, ← request c p]
  | _ => throwError "expected a bound"

/-- Bound a polynomial cost with an exponent chosen by `costs`.

Example:

    example (r : ℝ) (k : ℕ) :
        ∃ C : ℕ, ∀ K : ℝ, 2 ≤ K → r * K ^ k + K ≤ K ^ C := by
      costs C =>
        intro K hK
        cost

Input goal `e ≤ K ^ C` (`K : ℝ`), optionally `e ≤ K ^ C * d` if `e` is homogeneous
of degree one in `d` (`0 ≤ d` by positivity). Need hypothesis `2 ≤ K`. Supports `+`,
`*`, `max`, nat powers (no `d` inside), arbitrary real constants and natural exponents
in scope at `costs`. By syntax (no preprocessing; reducible defeq for matching
`K`, the weight, and facts).

With `cost [h1, h2, ...]` can also use the listed facts, of the form `x ≤ y` with
`0 ≤ x` by positivity. Use the first matching LHS; then only subsequent facts
are used to recursively estimate `y`.

Works by adding exponent requests to a hidden hypothesis via metavariables,
so use at the same metavariable depth, avoiding tactics that manipulate the
local context too much. Use for goals and facts determined (no metavariables
in costs) in an ordinary `ℝ` context.
-/
syntax &"cost" (ppSpace colGt "[" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| cost $[[$hs,*]]?) => closeMainGoalUsing `cost fun target _ => do
  let fs ← (hs.map (·.getElems) |>.getD #[]).mapM fun h => Tactic.elabTerm h none
  let pr ← solve target fs.toList
  unless ← isDefEq (← inferType pr) target do throwError "unexpected cost target"
  return pr

/-- To find an exponent, work with a sufficiently large one. Up to eight
calls of `cost` in the block. See `cost`. -/
elab &"costs " x:ident " => " body:tacticSeq : tactic =>
  closeMainGoalUsing `costs fun target tag => do
    let t ← whnf target
    match_expr t with
    | Exists d P =>
      unless ← isDefEq d (mkConst ``Nat) do throwError "expected existential over ℕ"
      let slots ← (List.range 8).mapM fun _ => mkFreshExprSyntheticOpaqueMVar (mkConst ``Nat)
      let p ← slots.foldrM (fun a b => mkAppM ``Max.max #[a, b]) (mkNatLit 0)
      withLocalDeclD x.getId d fun c => do
        withLocalDecl (← mkFreshUserName `_permit) .default
            (mkApp2 (mkConst ``Permit) c p) (kind := .implDetail) fun h => do
          let proof ← mkFreshExprSyntheticOpaqueMVar (P.beta #[c]) tag
          pushGoal proof.mvarId!
          focusAndDone (evalTactic body)
          for s in slots do
            unless ← s.mvarId!.isAssigned do
              unless ← withAssignableSyntheticOpaque (isDefEq s (mkNatLit 0)) do
                throwError "cannot finalize cost"
          mkAppM ``choose #[P, p, ← mkLambdaFVars #[c, h] proof]
    | _ => throwError "expected existential"

end
end Tactic.Cost

end

end OAI
