module

public import OAI.NumberTheory.Langlands.SmRep.Fixed
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Jacquet vanishing
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open Filter Topology
variable {G : Type} [Group G] [TopologicalSpace G] {π : SmRep G}

/-- An invariant pairing, linear on right, detecting nonzero vectors. -/
structure Mirror (π : SmRep G) where
  pair : π → π →ₗ[ℂ] ℂ
  move (g v w) : pair v (π.ρ g w) = pair (π.ρ g⁻¹ v) w
  flip (v w) : pair v w = 0 → pair w v = 0
  ne (v : π) : v ≠ 0 → pair v v ≠ 0

lemma mirror (h : π.Unitarizable) : Nonempty (Mirror π) := by
  obtain ⟨c, hc⟩ := h
  let := c
  refine ⟨⟨fun v => {
    toFun := c.inner v
    map_add' := fun _ _ => InnerProductSpace.Core.inner_add_right ..
    map_smul' := fun _ _ => InnerProductSpace.Core.inner_smul_right ..
  }, ?_, ?_, fun v hv e => hv (c.definite _ e)⟩⟩
  · intro g v w
    simpa using (hc g⁻¹ v (π.ρ g w)).symm
  · intro v w he
    change c.inner v w = 0 at he
    change c.inner w v = 0
    rw [← c.conj_inner_symm, he, map_zero]

/-- Vanishing Jacquet module, as nonexistence of invariant forms. -/
def Vanishes (π : SmRep G) (U : Subgroup G) : Prop :=
  ∀ l : π →ₗ[ℂ] ℂ, (∀ g ∈ U, ∀ v, l (π.ρ g v) = l v) → l = 0

namespace Vanishes
variable {U : Subgroup G} {I : Type}

lemma conjugates {U' : Subgroup G} (h : Vanishes π U) (x : G)
    (hx : ∀ u ∈ U, x*u*x⁻¹ ∈ U') : Vanishes π U' := by
  intro l hl
  have e : l.comp (π.ρ x) = 0 := by
    apply h
    intro g hg v
    simpa only [LinearMap.comp_apply, ← π.ρ_mul, inv_mul_cancel_right] using
      hl _ (hx g hg) (π.ρ x v)
  ext v
  simpa [π.ρ_ρ_inv] using DFunLike.congr_fun e (π.ρ x⁻¹ v)

lemma all (h : Vanishes π U) (S : Submodule ℂ π)
    (hs : ∀ g ∈ U, ∀ w, π.ρ g w - w ∈ S) (v : π) :
    v ∈ S := by
  by_contra hn
  have hne : S.mkQ v ≠ 0 := by simpa
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℂ hne
  have e : l.comp S.mkQ = 0 := by
    apply h
    intro g hg w
    have z : S.mkQ (π.ρ g w - w) = 0 := by
      rw [← LinearMap.mem_ker, S.ker_mkQ]
      exact hs g hg w
    rw [map_sub, sub_eq_zero] at z
    simp [z]
  exact hl (DFunLike.congr_fun e v)

lemma eventually_mem (h : Vanishes π U) (l : Filter I) (S : I → Submodule ℂ π)
    (hs : ∀ g ∈ U, ∀ w, ∀ᶠ i in l, π.ρ g w - w ∈ S i) (v : π) :
    ∀ᶠ i in l, v ∈ S i :=
  h.all {
    carrier := {v | ∀ᶠ i in l, v ∈ S i}
    zero_mem' := Eventually.of_forall (fun i => (S i).zero_mem)
    add_mem' := fun ha hb => (Eventually.and ha hb).mono (fun i h => (S i).add_mem h.1 h.2)
    smul_mem' := fun c _ hv => Eventually.mono hv (fun i => (S i).smul_mem c)
  } hs v

lemma eventually_orthogonal (h : Vanishes π U) (l : Filter I) (R : I → Set π)
    (hr : ∀ g ∈ U, ∀ᶠ i in l, ∀ w ∈ R i, π.ρ g w = w)
    (m : Mirror π) (v : π) :
    ∀ᶠ i in l, ∀ w ∈ R i, m.pair w v = 0 := by
  refine h.eventually_mem l (fun i => {
    carrier := {v | ∀ w ∈ R i, m.pair w v = 0}
    zero_mem' := by simp
    add_mem' := fun ha hb w hw => by rw [map_add, ha w hw, hb w hw, add_zero]
    smul_mem' := fun c _ ha w hw => by rw [map_smul, ha w hw, smul_zero]
  }) ?_ v
  intro g hg u
  filter_upwards [hr _ (U.inv_mem hg)] with i hi
  intro w hw
  rw [map_sub, m.move, hi w hw, sub_self]

lemma contradictory [IsTopologicalGroup G] (h : Vanishes π U) (l : Filter I)
    (R : I → Set π) (hr : ∀ g ∈ U, ∀ᶠ i in l, ∀ w ∈ R i, π.ρ g w = w)
    (m : Mirror π) (v : π) {C : Set G} (hc : IsCompact C)
    (paired : ∃ᶠ i in l, ∃ c ∈ C, ∃ w ∈ R i, m.pair (π.ρ c v) w ≠ 0) :
    False := by
  have k := (eventually_all_finite (π.finite_image_ρ v hc)).mpr
    (fun v _ => h.eventually_orthogonal l R hr m v)
  apply paired
  filter_upwards [k] with i e
  rintro ⟨c, hc, w, hw, hn⟩
  exact hn (m.flip _ _ (e _ ⟨c, hc, rfl⟩ w hw))


lemma run_left_right (P : ℝ → Prop) (h0 : P 0)
    (right : ∀ t, 0 ≤ t → P t → ∀ᶠ s in 𝓝[>] t, P s)
    (left : ∀ t, 0 ≤ t → ∀ᶠ s in 𝓝[<] t, P s → P t) :
    ∃ᶠ s in atTop, P s := by
  intro hp
  obtain ⟨a, ha⟩ := eventually_atTop.mp hp
  let S := {s | P s}
  let t := sSup S
  have hb : BddAbove S :=
    ⟨a, fun s hs => le_of_not_ge (fun h => ha s h hs)⟩
  have h : 0 ≤ t := le_csSup hb h0
  have ht : P t := by
    obtain ⟨l, hl, hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (left t h)
    obtain ⟨s, hs, hls⟩ := exists_lt_of_lt_csSup (s := S) ⟨0, h0⟩ hl
    rcases lt_or_eq_of_le (le_csSup hb hs) with h|rfl
    · exact hl' ⟨hls,h⟩ hs
    · exact hs
  obtain ⟨s, hs, hs'⟩ := ((right t h ht).and self_mem_nhdsWithin).exists
  exact (show t < s from hs').not_ge (le_csSup hb hs)

/-- Sliding principle. At jumps from the left, require detection
of the left eigenspace by compact translates on the right. -/
lemma sliding [IsTopologicalGroup G] (h : Vanishes π U) (unitary : π.Unitarizable)
    (C : Subgroup G) (hc : IsCompact (C : Set G)) (R : ℝ → Set π)
    (hr : ∀ g ∈ U, ∀ᶠ i in atTop, ∀ w ∈ R i, π.ρ g w = w)
    (right : ∀ t, 0 ≤ t → ∀ᶠ s in 𝓝[>] t, R t ⊆ R s)
    (left : ∀ t, 0 ≤ t → ∀ᶠ s in 𝓝[<] t,
      ∀ v ∈ R s, ∀ l : π →ₗ[ℂ] ℂ, l v ≠ 0 → ∃ c ∈ C, ∃ w ∈ R t, l (π.ρ c w) ≠ 0)
    (v : π) (hv : v ∈ R 0) : v = 0 := by
  obtain ⟨m⟩ := mirror unitary
  by_contra hn
  apply h.contradictory atTop R hr m v hc
  refine run_left_right _ ⟨1, C.one_mem, v, hv, by simpa using m.ne _ hn⟩ ?_ ?_
  · rintro t ht ⟨c, hc, w, hw, e⟩
    exact (right t ht).mono fun _ r => ⟨c, hc, w, r hw, e⟩
  · intro t ht
    filter_upwards [left t ht] with s hs
    rintro ⟨c, hc, w, hw, e⟩
    obtain ⟨d, hd, w', hw', z⟩ := hs w hw _ e
    rw [m.move, ← π.ρ_mul] at z
    exact ⟨_, C.mul_mem (C.inv_mem hd) hc, w', hw', z⟩

end Vanishes
end OAI.RepresentationTheory.Langlands.SCusp
