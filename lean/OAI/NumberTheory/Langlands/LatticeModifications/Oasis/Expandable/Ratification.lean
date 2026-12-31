module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Boiler
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.Combinatorics.Langlands.GapSup

/-!
# Ratification

Transfer era funding from the trident, which need only treat
plaints with rational fares.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Filter _root_.Topology Anchor Almanac

variable [GenericKit.{0}] {B : Backdrop} {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {I : Type}
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape} {b : Banner l a}
  {T : I → Terrain l (fun _ => a)} {s : I → Shipment}

def Expandable (U : UFrame I) (P : Placard o b T s) :=
  ∀ {Ω} {d : b.Plaint (venues T)}, d.Good U Ω →
    ∃ t : b.Invoice (venues T), t.Good U Ω ∧
      Tendsto (fun i => gap (P.sale d i) (P.sale t.plaint i) / (actualTariff o T s U).fee i)
        U.f (𝓝 0)

variable {U : UFrame I} {P : Placard o b T s}
  (h : Expandable U P) {μ : ℝ}

namespace Expandable

open CategoryTheory.Langlands Combinatorics.Langlands

include h

variable {W : I → ℝ} (pos : ∀ᶠ i in U.f, 0 < W i)

include pos in
lemma width {Ω} {d : b.Plaint (venues T)} (gd : d.Good U Ω) :
    ∃ t : b.Invoice (venues T), t.Good U Ω ∧
      Tendsto (fun i => gap (P.saleW W d i) (P.saleW W t.plaint i) /
        (widthTariff o T s U W).fee i) U.f (𝓝 0) := by
  obtain ⟨t,gt,z⟩ := h gd

  have nn := (widthTariff o T s U W).nonneg
  refine ⟨_,gt,squeeze_zero' (nn.mono fun _ n => div_nonneg (gap_nonneg ..) n) ?_ z⟩
  filter_upwards [pos,nn] with i wi n
  apply le_trans (div_le_div_of_nonneg_right
    ((genRedMono (W i) _).gap_le (P.sale d i) (P.sale t.plaint i)) n)
  change max (W i) 0 * _ / ((actualTariff o T s U).fee i * max (W i) 0) ≤ _
  rw [max_eq_left wi.le,mul_comm _ (W i),mul_div_mul_left _ _ wi.ne']

include pos in
lemma quorum (dep : P.Deploys U μ W) : Quorum U P W := by
  intro Ω d gd
  obtain ⟨_,gt,z⟩ := h.width pos gd
  exact ⟨_,gt,((dep.tracks gd).le_iff (dep.tracks gt)).mpr z⟩

omit h [GenericKit] in
private lemma spend_le {A X : Type} [Lattice X] [OrderBot X] [Ranked X]
    {v : ℝ} (n : 0 ≤ v) (s : Finset A) (f g : A → X) :
    rk (s.sup f) / v - rk (s.sup g) / v ≤ ∑ j ∈ s, gap (f j) (g j) / v := by
  rw [← sub_div, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ (gap_sup ..)) n
  exact sub_le_sub_left (rk_mono inf_le_right) _

lemma invests [U.CI] (paid : Crest.Paid FareRat U P μ) : P.Invests U μ := by
  refine Placard.invests_iff.mpr ?_
  intro W high Ω n ε e
  let A := {d : b.Plaint (venues T) // d.Good U Ω}

  have wp := high.eventually (eventually_gt_atTop 0)
  choose t gt z using fun j : A => h.width wp j.property
  have fund := paid _ high Ω (fun j => (t j).plaint) (fun j => ⟨gt j,(t j).q,rfl⟩)
    n _ (half_pos e)
  have zsum := tendsto_finsetSum n (fun j _ => z j)
  rw [Finset.sum_const_zero] at zsum
  filter_upwards [(widthTariff o T s U W).nonneg,fund,zsum.eventually (ge_mem_nhds (half_pos e))]
    with i nn f zi
  calc
    _ ≤ ε / 2 + Crest.spend U P W (fun j => (t j).plaint) n i :=
      sub_le_iff_le_add.mp ((spend_le nn n _ _).trans zi)
    _ ≤ ε / 2 + (budget μ Ω + ε / 2) := by gcongr
    _ = _ := by ring

end Expandable

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
