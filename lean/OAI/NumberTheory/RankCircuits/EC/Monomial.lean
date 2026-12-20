module
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Tactic.Ring

/-!
# Monomial normalization in a commutative group with zero
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.EC.Monomial

noncomputable section

variable {M : Type*} [CommGroupWithZero M]

open Classical in
def val : (M →₀ ℤ) →ₗ[ℤ] Additive Mˣ :=
  Finsupp.lift _ _ _ fun x ↦ if h : x ≠ 0 then Additive.ofMul (Units.mk0 x h) else 0

def Good (x : M) (c : M → ℤ) : Prop :=
  ∃ f : M →₀ ℤ, ↑f = c ∧ (x ≠ 0 → (val f).toMul.val = x)

lemma atom (x : M) : Good x (fun i ↦ Finsupp.single x 1 i) :=
  ⟨_, rfl, by intro h; simp [val, h]⟩

lemma one (_ : M) : Good (1 : M) (fun _ ↦ 0) :=
  ⟨0, rfl, by simp⟩

variable {x y : M} {c d : M → ℤ}

lemma mul (hx : Good x c) (hy : Good y d) : Good (x*y) (fun i ↦ c i + d i) := by
  obtain ⟨f, rfl, hf⟩ := hx
  obtain ⟨g, rfl, hg⟩ := hy
  refine ⟨f+g, rfl, fun h ↦ ?_⟩
  simp [hf (left_ne_zero_of_mul h), hg (right_ne_zero_of_mul h)]

lemma inv (hx : Good x c) : Good x⁻¹ (fun i ↦ - c i) := by
  obtain ⟨f, rfl, hf⟩ := hx
  exact ⟨-f, rfl, fun h ↦ by simp [hf (by simpa using h)]⟩

lemma div (hx : Good x c) (hy : Good y d) : Good (x/y) (fun i ↦ c i + - d i) := by
  rw [div_eq_mul_inv]
  exact mul hx (inv hy)

lemma int_pow (hx : Good x c) (n : ℤ) : Good (x ^ n) (fun i ↦ n * c i) := by
  obtain ⟨f, rfl, hf⟩ := hx
  refine ⟨n • f, ?_, fun h ↦ ?_⟩
  · funext; simp
  by_cases hn : n = 0
  · simp [hn]
  rw [Ne, zpow_eq_zero_iff hn] at h
  simp [hf h]

lemma nat_pow (hx : Good x c) (n : ℕ) : Good (x ^ n) (fun i ↦ (n : ℤ) * c i) := by
  rw [← zpow_natCast]
  exact int_pow hx _

lemma prove (hx : Good x c) (hy : Good y d) (h : ∀ i, c i = d i) (h0 : x = 0 ↔ y = 0) : x = y := by
  obtain ⟨f, rfl, hf⟩ := hx
  obtain ⟨g, rfl, hg⟩ := hy
  have : f = g := Finsupp.ext h
  subst g
  by_cases hz : x = 0
  · exact hz.trans (h0.mp hz).symm
  · exact (hf hz).symm.trans (hg (h0.not.mp hz))

lemma cancel {a b : M} (e : a = b) (h : x*b = y*a) (ha : a ≠ 0) : x = y :=
  mul_right_cancel₀ ha (by rwa [←e] at h)

end

lemma int_pow_eq_zero {M : Type*} [CommGroupWithZero M] {x : M} {n : ℤ} :
    x ^ n = 0 ↔ x = 0 ∧ n ≠ 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [zpow_eq_zero_iff hn]; simp [hn]

open Lean Meta in
meta partial def parse (x : Expr) : MetaM Expr := do
  let x := x.consumeMData.headBeta
  match_expr x with
  | HMul.hMul _ _ _ _ a b => mkAppM ``mul #[← parse a, ← parse b]
  | HDiv.hDiv _ _ _ _ a b => mkAppM ``div #[← parse a, ← parse b]
  | Inv.inv _ _ a => mkAppM ``inv #[← parse a]
  | HPow.hPow _ ty _ _ a n =>
    if ← isDefEq ty (mkConst ``Nat) then
      mkAppM ``nat_pow #[← parse a, n]
    else if ← isDefEq ty (mkConst ``Int) then
      mkAppM ``int_pow #[← parse a, n]
    else mkAppM ``atom #[x]
  | _ =>
    if x.nat? == some 1 then
      mkAppM ``one #[x]
    else mkAppM ``atom #[x]

end OAI.NumberTheory.RankCircuits.EC.Monomial

namespace OAI.NumberTheory.RankCircuits.EC

open Lean Meta Elab Tactic in
scoped elab "monomial_match" : tactic =>
  liftMetaTactic fun g ↦ g.withContext do
    let some (_,x,y) := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData.eq? | throwError "expected equality"
    g.apply (← mkAppM ``Monomial.prove #[← Monomial.parse x, ← Monomial.parse y])

open Lean.Parser.Tactic

/--
Proves identities between monomials in a commutative group with zero,
allowing multiplication, division, inversion, signed or unsigned powers.
Optional simp args for showing left side zero iff right side zero (which
can remain as a goal).
-/
scoped syntax "mon_eq" (" [" (simpStar <|> simpErase <|> simpLemma),* "]")? : tactic

macro_rules
| `(tactic| mon_eq $[[$args,*]]?) =>
  let arr := args.getD {}
  `(tactic|
    (monomial_match
     · intro; ring1
     simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero,
       or_and_right, or_assoc, or_left_comm, or_comm, $arr,*]))

end OAI.NumberTheory.RankCircuits.EC
