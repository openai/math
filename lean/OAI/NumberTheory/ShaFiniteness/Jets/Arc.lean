module

public import OAI.NumberTheory.ShaFiniteness.Jets.Based
public import OAI.NumberTheory.ShaFiniteness.Jets.Toeplitz

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Jet Classical

variable {E : Geo} {K : Amb} {P Q : Pt} {k : ℕ}

namespace Chart

lemma change_apply (L M : Chart E P) (p : Jet k ℂ) :
    L.changeParam M k p = L.via (M.jet k) p := rfl

lemma change_symm (L M : Chart E P) (k) :
    (L.changeParam M k).symm = M.changeParam L k := rfl

lemma change_pow (L M : Chart E P) (k i) :
    L.changeParam M k (ind ^ i) = (M.jet k).get (L.t ^ i) :=
  via_ind_pow ..

lemma change_based {L M : Chart E P} (hL : L.Based K) (hM : M.Based K)
    {p : Jet k ℂ} (hp : p.Based K) :
    (L.changeParam M k p).Based K :=
  hp.subst ((hM.jet k).get hL.t) ((M.jet k).nil L.van)

end Chart

/-- A path through zero with nonzero derivative: prescribe for
`L` the series given by function `M.t` of the probe variable. -/
structure Arc (E : Geo) (K : Amb) where
  L : Chart E 0
  M : Chart E 0
  hL : L.Based K
  hM : M.Based K

namespace Arc

variable (a : Arc E K)

def read (k : ℕ) : Read E 0 (Jet k ℂ) :=
  (a.L.jet k).post (a.M.changeParam (Chart.std E 0) k).toAlgHom

lemma read_get (f) : (a.read k).get f =
    a.M.changeParam (Chart.std E 0) k ((a.L.jet k).get f) := rfl

lemma read_L (k) : (a.read k).get a.L.t = (taylorAt E k 0).get a.M.t := by
  rw [read_get, Chart.get_t, Chart.change_apply, Chart.via_ind]

lemma based (k) : (a.read k).Based K :=
  a.hL.path (by
    rw [a.read_L]
    exact ((Chart.based_std (zero_mem _)).jet k).get a.hM.t)

/-- Reparameterization from a reference chart to the arc. -/
def change (L : Chart E 0) (k) : Jet k ℂ ≃ₐ[ℂ] Jet k ℂ :=
  (L.changeParam a.L k).trans (a.M.changeParam (Chart.std E 0) k)

lemma post_change (L : Chart E 0) (k) :
    (L.jet k).post (a.change L k).toAlgHom = a.read k := by
  apply Read.ext
  intro f _
  simp [read_get, change, Chart.change_apply]

lemma change_symm (L : Chart E 0) (k) :
    (a.change L k).symm =
      ((Chart.std E 0).changeParam a.M k).trans (a.L.changeParam L k) := rfl

lemma change_based {L : Chart E 0} (h : L.Based K) {p : Jet k ℂ} (hp : p.Based K) :
    (a.change L k p).Based K :=
  Chart.change_based a.hM (Chart.based_std (zero_mem _))
    (Chart.change_based h a.hL hp)

lemma change_based_symm {L : Chart E 0} (h : L.Based K) {p : Jet k ℂ} (hp : p.Based K) :
    ((a.change L k).symm p).Based K :=
  Chart.change_based a.hL h
    (Chart.change_based (Chart.based_std (zero_mem _)) a.hM hp)

end Arc

/-- Read along a path based at `P` (`none`: constant). -/
def along (P : Pt) (a : Option (Arc E K)) (k : ℕ) : Read E P (Jet k ℂ) :=
  match a with
  | none => Read.constantAt _ _ _
  | some a => (a.read k).atPoint P

lemma based_along (hP : P ∈ Defined E K) (a : Option (Arc E K)) (k) :
    (along P a k).Based K := by
  cases a with
  | none => exact Read.based_constantAt hP
  | some a => exact (a.based k).atPoint hP

lemma along_atPoint (a : Option (Arc E K)) :
    (along P a k).atPoint Q = along Q a k := by cases a <;> simp [along]

lemma along_some (a : Arc E K) :
    along 0 (some a) k = a.read k := by simp [along]

open Polynomial

lemma exists_along (L : Chart E P) (hL : L.Based K) (p : ℂ[X])
    (h0 : p.coeff 0 = 0) (h1 : p.coeff 1 ≠ 0) (hp : ∀ i, p.coeff i ∈ K) :
    ∃ a : Arc E K, ∀ k, (along P (some a) k).get L.t = Jet.trunc k p := by
  let X₀ := Chart.std E 0
  have hj : (aeval X₀.t p).Jump 0 1 := by
    have hv := (X₀.poly_van p 1).mpr (by rw [pow_one, X_dvd_iff, h0])
    exact hv.jump_of_not fun h => h1 (X_pow_dvd_iff.mp ((X₀.poly_van p 2).mp h) 1 (by decide))
  let M : Chart E 0 := ⟨_,hj⟩
  have hM : M.Based K :=
    ⟨zero_mem _, (Chart.based_std (zero_mem _)).t.poly hp⟩
  let a : Arc E K := ⟨L.atPoint 0,M,hL.atPoint (zero_mem _),hM⟩
  refine ⟨a, fun k => ?_⟩
  change (a.read k).get a.L.t = _
  rw [a.read_L]
  exact X₀.get_poly ..

end OAI.NumberTheory.ShaFiniteness.Jets
