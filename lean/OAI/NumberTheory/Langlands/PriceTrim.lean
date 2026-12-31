module

public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.Price.HeartCost
public import OAI.NumberTheory.Langlands.Cuts.Coh
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.MassBasic
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.TriCat.TriShift
import OAI.NumberTheory.Langlands.BUP.UltraEvent
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic

/-!
# Trimming roofs

For P5 reservoir coefficients. A near-splitting property of a source
object lets us "trim" roofs out of that object in a bounded ultraproduct:
the denominator can also be taken out of that object. In particular,
ordinary arrow vanishing out of such objects transfers.
-/

public section

open CategoryTheory Limits

namespace OAI.NumberTheory.Langlands

namespace Price

variable {C : TriCat.{0}} {P : Price C} {X : C} {c : ℝ}

/-- Near-splitting trim condition: for any arrow of small cost into
`X`, one can approximately lift the identity, i.e. lift a small-cost
endomorphism. -/
@[expose] def Trims (P : Price C) (X : C) (c : ℝ) : Prop :=
  ∀ ⦃Y⦄ (f : Y ⟶ X), ∃ g : X ⟶ Y, P.cost (g ≫ f) ≤ c * P.cost f

lemma trims_iff :
    P.Trims X c ↔ ∀ ⦃Z⦄ (f : X ⟶ Z),
      ∃ s : X ⟶ X, s ≫ f = 0 ∧ P.cost s ≤ c * P.mass Z := by
  constructor
  · intro h Z f
    obtain ⟨_, k, t⟩ := C.fiber f
    obtain ⟨g, hg⟩ := h k
    rw [P.cost_eq t] at hg
    exact ⟨_, by rw [Category.assoc, t.comp, comp_zero], hg⟩
  · intro h Y f
    obtain ⟨_, a, t⟩ := C.cone f
    obtain ⟨s, hs, hc⟩ := h a
    obtain ⟨g, hg⟩ := t.lift hs
    exact ⟨g, by rwa [hg, P.cost_eq t]⟩

end Price

namespace BUP.Matches

open DG Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  [Law] [U.CI] {K : BUP U C} {P : Prices C} (m : K.MatchesNow P)
  {X Y : K.pre.Obj} {c : ℝ}

include m

lemma mass_now (X : K.pre.Obj) :
    Tendsto (fun i => (P i).mass (X.1 i)) U.f (𝓝 ((K.nowPrice P m.priced).mass (K.ob X))) := by
  rw [m.mass]
  exact (m.bulk.mp X.prop).tendsto_mass

lemma cost_now (f : X ⟶ Y) :
    Tendsto (fun i => (P i).cost ((K.eval i).h.map f)) U.f
      (𝓝 ((K.nowPrice P m.priced).cost (K.q.h.map f))) := by
  let := m.valid.pre_stable
  obtain ⟨Z, _, t⟩ := K.pre.triCat.cone f
  rw [Price.cost_eq _ (m.eventuallyExact.exact t)]
  exact (m.mass_now Z).congr (fun i => (Price.cost_eq _ ((K.eval i).exact t)).symm)

private lemma lift_trim (h : ∀ᶠ i in U.f, (P i).Trims (X.1 i) c) (f : Y ⟶ X) :
    ∃ g : X ⟶ Y, (K.nowPrice P m.priced).cost (K.q.h.map (g ≫ f)) ≤
      c * (K.nowPrice P m.priced).cost (K.q.h.map f) := by
  obtain ⟨g, hg⟩ := K.assemble_hom (X := X) (Y := Y)
    (p := fun i g => (P i).cost (g ≫ (K.eval i).h.map f) ≤ c * (P i).cost ((K.eval i).h.map f))
    (h.mono fun i hi => hi ((K.eval i).h.map f))
  refine ⟨g, le_of_tendsto_of_tendsto (m.cost_now _) ((m.cost_now _).const_mul _) ?_⟩
  filter_upwards [hg] with i hi
  rwa [Functor.map_comp]

lemma roof_trim (h : ∀ᶠ i in U.f, (P i).Trims (X.1 i) c) (f : K.ob X ⟶ K.ob Y) :
    ∃ (s : X ⟶ X) (g : X ⟶ Y), IsIso (K.q.h.map s) ∧ K.q.h.map s ≫ f = K.q.h.map g := by
  obtain ⟨Z, t, g, ht, e⟩ := m.valid.verdier.roof f
  obtain ⟨k, hk⟩ := m.lift_trim h t
  let Q := K.nowPrice P m.priced
  rw [Q.cost_isIso (K.q.h.map t), mul_zero] at hk
  refine ⟨k ≫ t, k ≫ g, Q.cost_eq_zero_iff.mp (hk.antisymm (Q.cost_nonneg _)), ?_⟩
  rw [Functor.map_comp, Category.assoc, e, Functor.map_comp]

lemma zero_trim (h : ∀ᶠ i in U.f, (P i).Trims (X.1 i) c)
    (hy : ∀ᶠ i in U.f, ∀ g : X.1 i ⟶ Y.1 i, g = 0) (f : K.ob X ⟶ K.ob Y) : f = 0 := by
  obtain ⟨s, g, hs, e⟩ := m.roof_trim h f
  rw [← cancel_epi (K.q.h.map s), comp_zero, e, ← m.eventuallyExact.exact.map_zero]
  exact m.eventuallyExact.map_eq (hy.mono fun i hi => (hi _).trans (hi _).symm)

lemma zero_shift_trim (h : ∀ᶠ i in U.f, (P i).Trims (X.1 i) c)
    {n : ℤ}
    (hy : ∀ᶠ i in U.f, ∀ g : X.1 i ⟶ (C i).triCat.shift (Y.1 i) n, g = 0)
    (f : K.ob X ⟶ K.cat.triCat.shift (K.ob Y) n) : f = 0 := by
  let := m.valid.pre_stable
  obtain ⟨e⟩ := m.eventuallyExact.exact.shift Y n
  rw [← cancel_mono e.inv, zero_comp]
  refine m.zero_trim h ?_ _
  filter_upwards [hy] with i hi
  intro g
  obtain ⟨d⟩ := (K.eval i).exact.shift Y n
  change (K.pre.triCat.shift Y n).1 i ≅ (C i).triCat.shift (Y.1 i) n at d
  rw [← cancel_mono d.hom, zero_comp]
  exact hi _

end BUP.Matches

namespace Price
open Mor
open scoped Ac
variable {C : TriCat.{0}} {P : Price C} {p : ℝ} {A : Ac} [Abel A]
  {F : AF A (P.heart p)} {X : A}

lemma trims_of_self_cover
    (ex : F.Exact) (fl : F.Full) (es : F.EssSurj)
    (ℓ : Length A ℝ) (hm : ∀ X, P.mass (F X).val = ℓ X)
    (cov : ∀ S : Sb X, ∃ t : Mor X S.obj, t.Epic)
    (detect : ∀ ⦃Z⦄ (f : (F X).val ⟶ Z), P.Hmap p f = 0 → f = 0) :
    P.Trims (F X).val 2 := by
  rw [trims_iff]
  intro Z f
  obtain ⟨Y, ⟨e⟩⟩ := es (P.H p Z)
  let d := P.Hiso p (F X)
  obtain ⟨g, hg⟩ := fl (d.hom ≫ₐ (P.Hmap p f ≫ₐ e.inv))
  obtain ⟨t, ht⟩ := cov g.ker
  let s := t ≫ₐ g.ker.incl
  have hs : s.range = g.ker := (ht.range_seq _).trans (by simp)
  refine ⟨(F.map s).unheart, detect _ ?_, ?_⟩
  · have z := Mor.range_le_ker_iff.mp hs.le
    rw [P.Hmap_comp]
    apply d.hom_epic.cancel.mp
    apply e.inv_monic.cancel.mp
    rw [seq_zero, zero_seq, ← seq_assoc d.hom, ← P.Hiso_nat]
    rw [seq_assoc, seq_assoc, ← hg, ← F.map_seq, z, F.map_zero]
  · rw [cost_heart_len ex ℓ hm, sub_self, zero_add, hs, ← ℓ.rk_eq_quot_ker]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (ℓ.rk_le_tgt _).trans ?_
    rw [← hm, P.mass_iso e.unheart]
    exact P.mass_piece_le _ _ _

end Price
end OAI.NumberTheory.Langlands
