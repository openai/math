module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Short

/-!
# Complex conjugation and Weierstrass uniformization
-/

@[expose] public section
noncomputable section

open UpperHalfPlane PeriodPair
open scoped ComplexConjugate

attribute [local simp] map_ofNat

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

def LatticeConj (L M : PeriodPair) : Prop :=
  ∀ z : ℂ, conj z ∈ M.lattice ↔ z ∈ L.lattice

variable {L M : PeriodPair}

lemma LatticeConj.flip (h : LatticeConj L M) : LatticeConj M L := by
  intro z
  rw [← h,starRingEnd_self_apply]

lemma std_conj (τ : ℍ) : LatticeConj (stdPair τ) (stdPair (J • τ)) := by
  intro z
  rw [mem_lat,mem_lat,coe_J_smul]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨-a,b,by simpa using congrArg conj h⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨-a,b,by simp⟩

namespace LatticeConj

variable (h : LatticeConj L M)
include h

lemma series (f g : ℂ → ℂ) (hfg : ∀ z, conj (f z) = g (conj z)) :
    conj (∑' z : L.lattice, f z) = ∑' z : M.lattice, g z := by
  let e : L.lattice ≃ M.lattice := (Complex.conjAe.toEquiv).subtypeEquiv (fun z => (h z).symm)
  rw [Complex.conj_tsum, ← e.tsum_eq]
  exact tsum_congr fun z => hfg z

lemma conj_wp (z) : conj (℘[L] z) = ℘[M] (conj z) := by
  exact h.series (fun u => 1 / (z-u)^2 - 1 / u^2) (fun u => 1 / (conj z-u)^2 - 1 / u^2)
    (by simp)

lemma conj_wp' (z) : conj (℘'[L] z) = ℘'[M] (conj z) := by
  rw [derivWeierstrassP, derivWeierstrassP, map_neg]
  exact congrArg _ (h.series (fun u => 2 / (z-u)^3) (fun u => 2 / (conj z-u)^3) (by simp))

lemma conj_G (n : ℕ) : conj (L.G n) = M.G n :=
  h.series (fun u => (u^n)⁻¹) (fun u => (u^n)⁻¹) (by simp)

lemma conj_g₂ : conj L.g₂ = M.g₂ := by simp [g₂,h.conj_G]

lemma conj_g₃ : conj L.g₃ = M.g₃ := by simp [g₃,h.conj_G]

end LatticeConj
end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

namespace OAI.NumberTheory.Transcendence.Modularity.EC
open MixedTate.Elliptic

lemma conj_short (τ : ℍ) : (Short τ).map conj = Short (J • τ) := by
  ext <;> simp [Short,shortW,(std_conj τ).conj_g₂,(std_conj τ).conj_g₃]

private lemma aff_ext {E E' : EC ℂ} (e : E = E') {x : E.Pt} {y : E'.Pt} (hx : x.IsAff)
    (hy : y.IsAff) (p : x.x = y.x) (q : x.y = y.y) : x.val = y.val := by
  subst e
  rw [hx.ext hy p q]

private lemma zero_ext {E E' : EC ℂ} (e : E = E') : (0 : E.Pt).val = (0 : E'.Pt).val :=
  e ▸ rfl

lemma conj_unif (τ : ℍ) (z) :
    ((unif τ z).map conj).val = (unif (J • τ) (conj z)).val := by
  by_cases h : z ∈ lat τ
  · rewrite [unif_zero.mpr h, unif_zero.mpr ((std_conj τ z).mpr h), Pt.map_zero]
    exact zero_ext (conj_short τ)
  rewrite [unif_aff h, unif_aff (mt (std_conj τ z).mp h)]
  refine aff_ext (conj_short τ) ((isAff_aff ..).map _) (isAff_aff ..) ?_ ?_
  · rw [Pt.IsAff.x_map (isAff_aff ..), x_aff, x_aff, (std_conj τ).conj_wp]
  · rw [Pt.IsAff.y_map (isAff_aff ..), y_aff, y_aff, map_div₀, (std_conj τ).conj_wp',map_ofNat]

lemma conj_shortLevel (τ : ℍ) (n : ℕ) [NeZero n] (x : Fin 2 → ZMod n) :
    ((shortLevel τ n x).map conj).val =
      (shortLevel (J • τ) n ![x 0, -x 1]).val := by
  obtain ⟨v,rfl⟩ := colMod_surj _ x
  have e : ![colMod n v 0,-colMod n v 1] = colMod n ![v 0,-v 1] := by
    funext i
    fin_cases i <;> simp [colMod]
  rewrite [e, shortLevel_colMod,shortLevel_colMod]
  change ((unif τ _).map _).val = (unif _ _).val
  rewrite [conj_unif]
  simp [coe_J_smul]

end OAI.NumberTheory.Transcendence.Modularity.EC
