module

public import OAI.NumberTheory.Langlands.BUP.Matches.UltraPhase
public import OAI.NumberTheory.Langlands.DSeries
import OAI.NumberTheory.Langlands.BUP.UltraEvent

/-!
# Cuts through bounded ultraproducts

Apply to ordinary prices via `aligned_now`. Object-level here;
for the maps use `Matches.eventuallyExact` and `EventuallyExact.map_tri`
to apply the corresponding cut triangles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Filter Topology

lemma DSeries.Aligned.high_upper_of_null
    {I : Type*} {U : UFrame I} {C : I → TriCat.{0}} {s : DSeries U C}
    {P : ∀ i, Price (C i)} {x : ∀ i, C i} (h : s.Aligned P x)
    {p : ℝ} (hz : s.τ x {p} = 0) {v} (hv : Tendsto v U.f (𝓝 p)) :
    s.High p (fun i => (P i).upper (v i) (x i)) := by
  rw [h.τ_split (Eventually.of_forall fun i => (P i).cut (v i) (x i)),
    Measure.add_apply, add_eq_zero] at hz
  have e : ∀ᵐ q ∂(s.τ (fun i => (P i).upper (v i) (x i))), q ≠ p := by
    simpa [ae_iff, Set.ofPred_eq_eq_singleton] using hz.1
  filter_upwards [h.ge_upper hv, e] with q ql ne
  exact lt_of_le_of_ne ql ne.symm

namespace BUP

open DG CategoryTheory


variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {s : Series U C} {P : Prices C}

namespace Matches

variable (m : K.Matches s)

/-- Pack a witness aligned family as a bulk object. -/
abbrev run {x : ∀ i, (C i).Obj} (h : s.Aligned P x) : K.pre.Obj :=
  ⟨x, m.bulk.mpr h.bulk⟩

variable [Law] [U.CI]
variable {x : ∀ i, (C i).Obj} (h : s.Aligned P x) {p : ℝ}

lemma cut {v : I → ℝ} (hv : Tendsto v U.f (𝓝 p))
    (hi : s.High p (fun i => (P i).upper (v i) (x i))) :
    (K.price s m.priced).IsCut p (K.ob (m.run (h.upper v))) (K.ob (m.run h))
      (K.ob (m.run (h.lower v))) :=
  ⟨(m.high ..).mpr hi, (m.low ..).mpr (h.low_lower hv),
    m.triangle (Eventually.of_forall fun i => ((P i).cut ..).ext)⟩

lemma cut_of_null {v : I → ℝ} (hv : Tendsto v U.f (𝓝 p))
    (hz : (K.price s m.priced).τ (K.ob (m.run h)) {p} = 0) :
    (K.price s m.priced).IsCut p (K.ob (m.run (h.upper v))) (K.ob (m.run h))
      (K.ob (m.run (h.lower v))) := by
  rw [m.τ] at hz
  exact m.cut h hv (h.high_upper_of_null hz hv)


lemma slow_cut (p : ℝ) :
    ∃ v : I → ℝ, Tendsto v U.f (𝓝 p) ∧ (∀ i, p < v i) ∧
      ∀ w : I → ℝ, Tendsto w U.f (𝓝 p) → (∀ᶠ i in U.f, v i ≤ w i) →
        (K.price s m.priced).IsCut p (K.ob (m.run (h.upper w))) (K.ob (m.run h))
          (K.ob (m.run (h.lower w))) :=
  let ⟨v, hv, v', g⟩ := h.slow p
  ⟨v,hv,v',fun w hw d => m.cut h hw (g w hw d)⟩

lemma exists_cut (p : ℝ) :
    ∃ v : I → ℝ, Tendsto v U.f (𝓝 p) ∧
      (K.price s m.priced).IsCut p (K.ob (m.run (h.upper v))) (K.ob (m.run h))
        (K.ob (m.run (h.lower v))) :=
  let ⟨v,hv,hi⟩ := h.exists_threshold p
  ⟨v, hv, m.cut h hv hi⟩

lemma mass_limit : Tendsto (fun i => (P i).mass (x i)) U.f
    (𝓝 ((K.price s m.priced).mass (K.ob (m.run h)))) := by
  rw [m.mass]
  exact h.mass

lemma Z_limit : Tendsto (fun i => (P i).Z (x i)) U.f
    (𝓝 ((K.price s m.priced).Z (K.ob (m.run h)))) := by
  rw [m.charge]
  exact h.tendsto_Z

end Matches

lemma MatchesNow.aligned_now (m : K.MatchesNow P) (x : K.pre.Obj) :
    (series U P).Aligned P x.1 :=
  DSeries.aligned_now (m.bulk.mp x.2)

end BUP
end OAI.NumberTheory.Langlands
