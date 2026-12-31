module

public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev
import OAI.NumberTheory.Langlands.PNT.Consequences

/-! Support and normalization of element weights. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.PNT
open Finset

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois F K]

lemma exists_of_elementWeight_ne_zero {g : Gal(K/F)} {v : FinPlace F}
    (h : elementWeight g v ≠ 0) :
    ∃ u : FinPlace K, u.restrict (algebraMap F K) = v ∧ u.arFrob F = g := by
  classical
  by_contra! hn
  apply h
  unfold elementWeight
  rw [sum_eq_zero, zero_div]
  exact fun u hu => ite_eq_right (hn u ((u.mem_over _ _).mp hu))

variable (K) in
lemma sum_elementWeight (v : FinPlace F) : ∑ g : Gal(K/F), elementWeight g v = 1 := by
  classical
  have hp : 0 < (v.over (algebraMap F K)).card := by
    obtain ⟨u, hu⟩ := FinPlace.restrict_surjective (algebraMap F K) v
    exact card_pos.mpr ⟨u, (u.mem_over _ _).mpr hu⟩
  unfold elementWeight
  rw [← sum_div, sum_comm]
  simp [hp.ne']

/-- Element model omitting ramified places and higher absolute degree, useful
for density. -/
def goodElementWeight (g : Gal(K/F)) : FinPlace F → ℝ :=
  {v : FinPlace F | v.q = v.p.val ∧ v.Unram K}.indicator (elementWeight g)

lemma goodElementModel (g : Gal(K/F)) : ElementModel ∅ g (goodElementWeight g) where
  nonneg v := Set.indicator_nonneg (fun v _ => elementWeight_nonneg g v) _
  le_one v := by
    classical
    unfold goodElementWeight Set.indicator
    split
    · exact elementWeight_le_one g v
    · exact zero_le_one
  eq v h hu _ := Set.indicator_of_mem (by exact ⟨h,hu⟩) _

lemma goodElementWeight_spec {g : Gal(K/F)} {v : FinPlace F} (h : goodElementWeight g v ≠ 0) :
    v.q = v.p.val ∧ v.Unram K ∧
    ∃ u : FinPlace K, u.restrict (algebraMap F K) = v ∧ u.arFrob F = g := by
  unfold goodElementWeight at h
  have hm := Set.mem_of_indicator_ne_zero h
  rw [Set.indicator_of_mem hm] at h
  exact ⟨hm.1, hm.2, exists_of_elementWeight_ne_zero h⟩

open _root_.Filter

theorem Chebotarev.frequently [Chebotarev] (g : Gal(K/F)) :
    ∃ᶠ v in degreeOne F, v.Unram K ∧
      ∃ u : FinPlace K, u.restrict (algebraMap F K) = v ∧ u.arFrob F = g := by
  intro h
  refine (Chebotarev.standard.model (goodElementModel g)).frequently ?_ ?_
  · exact inv_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
  · exact (eventually_degreeOne_iff.mp h).mono fun _ hx hv =>
      hx (goodElementWeight_spec hv).1 (goodElementWeight_spec hv).2

end OAI.NumberTheory.Langlands.PNT
