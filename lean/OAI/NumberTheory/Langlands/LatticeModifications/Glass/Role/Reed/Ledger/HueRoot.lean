module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed.Ledger.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Hue

/-!
# Flicker at the root
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed.Ledger

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

variable [Serre.Available.{u}]
  {X : Role U r} {b : Audio f C P v} {D : Program} {n : ℕ}

variable {L : Reed X b a N D n} {δ : ℝ} (M : L.Ledger δ)

lemma base (t) {ε : ℝ} (he : 0 < ε) :
    On N U n fun i m => ∀ s : ℝ, 0 ≤ s →
      |rk (dunk s (M.flame t D.keys.root i m))/X.cash b (cheap a t) i -
        max (v.width i * D.P - s) 0| ≤ ε * (v.width i * D.H) := by
  let z := ε/2 * D.H
  have zp : 0 < z := mul_pos (half_pos he) D.Hpos
  filter_upwards [(L.gem t).g.cost n (div_pos zp D.Ppos), v.wide D.P,
    M.near t D.keys.root _ (mul_pos zp (X.factor_pos (cheap a t)))]
    with i cost wide near m hm
  have diff : |rk ((L.stone t).stone i m) - X.cash b (cheap a t) i| ≤
      z/D.P * X.cash b (cheap a t) i :=
    cost _ (Pass.seatTier L.play hm)
  apply dunk_error (z := rk ((L.stone t).stone i m)) (cash_pos ..)
    _ (M.root _ _ _)
  · refine (near m hm).trans ?_
    rw [X.cash_scale b (cheap _ _)]
    unfold z buck
    exact le_of_eq (by ring)
  · have pos := mul_nonneg (v.width_pos i).le D.Ppos.le
    rw [max_eq_left pos]
    refine (mul_le_mul_of_nonneg_left diff pos).trans ?_
    unfold z
    have := D.Ppos.ne'
    exact le_of_eq (by field_simp)
  · intro s hs
    change rk (dunk s (genTail _ _ ((L.stone t).stone i m))) = _
    rw [dunk_gen wide hs, rk_genTail_of_le (le_trans (sub_le_self _ hs) wide)]

lemma root_flicker (t) {ε : ℝ} (he : 0 < ε) :
    On N U n fun i m =>
      flicker (M.flame t D.keys.root i m) (v.width i * D.H) 0 /
        X.cash b (cheap a t) i ≤ 1 + ε := by
  filter_upwards [M.base t (half_pos he)] with i hi m hm
  exact flicker_bound (mul_pos (v.width_pos i) D.Hpos) _ (hi m hm)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed.Ledger
