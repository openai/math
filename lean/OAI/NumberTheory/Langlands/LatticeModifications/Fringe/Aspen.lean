module

public import OAI.NumberTheory.Langlands.LatticeModifications.Witness.Witness
public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Field

/-!
# Witt witnesses: notation and mix membership
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Witness

variable {p n : ℕ} [Fact p.Prime]
  {A B : Type} [CommRing A] [CommRing B]
  {ι : Type} [Fintype ι]
local notation "Te" => WittVector.teichmuller p
local notation "W" => WittVector p
local notation "V" => Vec p n

@[simp] lemma vmap_apply (φ : A →+* B) (v : V A) (i) :
    map φ v i = WittVector.map φ (v i) := rfl

@[simp] lemma vmap_id (v : V A) : map (RingHom.id A) v = v := by
  funext; simp

lemma vmap_comp {C : Type} [CommRing C] (ψ : B →+* C) (φ : A →+* B) (v : V A) :
    map (ψ.comp φ) v = map ψ (map φ v) := by
  ext; simp

lemma mix_map (v : ι → V A) (z) (φ : A →+* B) :
    mix (map φ ∘ v) (φ ∘ z) = map φ (mix v z) := by
  funext; simp [mix, Finset.sum_apply]

lemma mix_scale (v : ι → V A) (z) (a : A) :
    mix v (a • z) = Te a • mix v z := by
  simp [mix, Finset.smul_sum, mul_smul]

@[simp] lemma mix_zero (v : ι → V A) : mix v 0 = 0 := by simp [mix]

@[simp] lemma mix_single [DecidableEq ι] (v : ι → V A) (i : ι) (z) :
    mix v (Pi.single i z) = Te z • v i := by
  unfold mix
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

lemma mix_cons {d : ℕ} (v : V A) (w : Fin d → V A) (z) :
    mix (Fin.cons v w) z = Te (z 0) • v + mix w (z ∘ Fin.succ) := by
  simp [mix, Fin.sum_univ_succ]

variable [ZeroCast A p] [PerfectRing A p] [ZeroCast B p] [PerfectRing B p]

def aspen : V A →ₗ[W A] Lat.Vec p n A :=
  (Lat.std ..).sub.subtype ∘ₗ (Lat.stdEquiv ..).toLinearMap

lemma aspen_map (φ : A →+* B) (v : V A) :
    aspen (map φ v) = Lat.mapVec φ (aspen v) := by
  funext i
  exact (Ghost.map_witt φ (v i)).symm

/-- Membership submodule inside the standard lattice. -/
def bole (L : Lat p n A) : Submodule (W A) (V A) := L.sub.comap aspen

variable {L M : Lat p n A} {v : Vec p n A}

lemma bole_mem : v ∈ bole L ↔ aspen v ∈ L.sub := Iff.rfl

lemma in_bole : In L v ↔ v ∈ bole L := Iff.rfl

lemma bole_std (v : V A) : v ∈ bole (Lat.std ..) := (Lat.stdEquiv p n A v).property

lemma bole_mono (h : L ≤ M) : bole L ≤ bole M := fun _ hv => h hv

lemma bole_le (h : L ≤ Lat.std ..) : bole L ≤ bole M ↔ L ≤ M := by
  refine ⟨fun hm x hx => ?_, bole_mono⟩
  obtain ⟨v,hv⟩ := (Lat.stdEquiv p n A).surjective ⟨x, h hx⟩
  have : aspen v = x := congrArg Subtype.val hv
  subst x
  exact hm (show v ∈ bole L from hx)

lemma bole_map (φ : A →+* B) (hv : v ∈ bole L) : map φ v ∈ bole (L.map φ) := by
  rw [bole_mem, aspen_map, Lat.map_sub]
  exact Submodule.subset_span ⟨aspen v,hv,rfl⟩

lemma bole_mix {w : ι → V A} (hw : ∀ i, w i ∈ bole L) (z) : mix w z ∈ bole L :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hw i)

variable {K F : Type} [Field K] [ZeroCast K p] [PerfectRing K p]
  [Field F] [ZeroCast F p] [PerfectRing F p] {N : Lat p n K}

lemma bote {v : V K} {a} (ha : a ≠ (0 : K)) (hv : Te a • v ∈ bole N) : v ∈ bole N := by
  simpa only [← mul_smul, ← map_mul, inv_mul_cancel₀ ha, map_one, one_smul] using
    (bole N).smul_mem (Te a⁻¹) hv

lemma bole_reflect {φ : K →+* F} {v : V K} (h : N ≤ Lat.std ..)
    (hv : map φ v ∈ bole (N.map φ)) : v ∈ bole N := by
  let z := aspen v
  let y := N.sub ⊔ Submodule.span (W K) {z}
  have hy : y ≤ (Lat.std p n K).sub :=
    sup_le h ((Submodule.span_singleton_le_iff_mem ..).mpr (bole_std v))
  obtain ⟨T,hT⟩ := Lat.between (A := N) le_sup_left hy
  suffices T.map φ ≤ N.map φ from
    Lat.map_le_map_iff.mp this (show z ∈ T.sub by
      rw [hT]
      exact Submodule.mem_sup_right (Submodule.subset_span rfl))
  change (T.map φ).sub ≤ _
  rw [Lat.map_sub, hT]
  rw [spanMap_le]
  exact sup_le (spanMap_le.mp le_rfl) ((Submodule.span_singleton_le_iff_mem ..).mpr (by
    change Lat.mapVec φ (aspen v) ∈ (N.map φ).sub
    rwa [← aspen_map]))

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
