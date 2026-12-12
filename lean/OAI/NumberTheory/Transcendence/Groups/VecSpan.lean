module

public import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap
public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeRank

/-!
# Vector subspaces in coordinates and extension of scalars

`Groups.vecSpan σ S` extends a subspace via a field homomorphism.
We use column vectors to go with the matrix API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open Function (Injective)

variable {n m : Type*}
variable {K L F : Type*} [Field K] [Field L] [Field F]
variable (σ : K →+* L) (τ : L →+* F)

/-- Coefficient map on column vectors. -/
def vecMap : (n → K) →ₛₗ[σ] (n → L) where
  toFun v := σ ∘ v
  map_add' _ _ := funext fun _ => map_add σ _ _
  map_smul' _ _ := funext fun _ => map_mul σ _ _

lemma vecMap_eq (v : n → K) : vecMap σ v = σ ∘ v := rfl

@[simp]
lemma vecMap_apply (v : n → K) (i) : vecMap σ v i = σ (v i) := rfl

lemma vecMap_injective : Injective (vecMap (n := n) σ) :=
  fun _ _ h => funext fun i => σ.injective (congrFun h i)

lemma vecMap_id : vecMap (n := n) (RingHom.id K) = LinearMap.id := rfl

lemma vecMap_vecMap (v : n → K) :
    vecMap τ (vecMap σ v) = vecMap (τ.comp σ) v := rfl

lemma vecMap_mulVec [Fintype n] (A : Matrix m n K) (v : n → K) :
    vecMap σ (A *ᵥ v) = A.map σ *ᵥ vecMap σ v :=
  funext (σ.map_mulVec A v)

lemma vecMap_single [DecidableEq n] (i : n) (x : K) :
    vecMap σ (Pi.single i x) = Pi.single i (σ x) := by
  ext j
  simp [Pi.single_apply, apply_ite σ]

lemma vecMap_dotProduct [Fintype n] (u v : n → K) :
    σ (u ⬝ᵥ v) = vecMap σ u ⬝ᵥ vecMap σ v :=
  σ.map_dotProduct _ _

lemma vecMap_vecTensor (u : n → K) (v : m → K) :
    vecMap σ (vecTensor u v) = vecTensor (vecMap σ u) (vecMap σ v) :=
  funext fun _ => map_mul σ _ _

lemma isBC_vecMap [Finite n] : IsBC σ (vecMap (n := n) σ) :=
  IsBC.pi fun _ => IsBC.ringHom σ

/-- Extend a coordinate subspace along a field homomorphism. -/
def vecSpan (S : Submodule K (n → K)) : Submodule L (n → L) :=
  S.spanMap (vecMap σ)

/-- Descent (inverse image) of a coordinate subspace. -/
def vecLift (T : Submodule L (n → L)) : Submodule K (n → K) :=
  T.comap (vecMap σ)

lemma vecSpan_eq_span (S : Submodule K (n → K)) :
    vecSpan σ S = Submodule.span L ((fun v => σ ∘ v) '' S) := rfl

lemma mem_vecLift {T : Submodule L (n → L)} {v} :
    v ∈ vecLift σ T ↔ vecMap σ v ∈ T := Iff.rfl

lemma mem_vecSpan_of_mem {S : Submodule K (n → K)} {v} (hv : v ∈ S) :
    vecMap σ v ∈ vecSpan σ S :=
  Submodule.mem_spanMap_of_mem _ hv

lemma gc_vecSpan_vecLift :
    GaloisConnection (vecSpan (n := n) σ) (vecLift σ) :=
  Submodule.gc_spanMap_comap _

lemma vecSpan_mono : Monotone (vecSpan (n := n) σ) :=
  (gc_vecSpan_vecLift σ).monotone_l

lemma vecLift_mono : Monotone (vecLift (n := n) σ) :=
  (gc_vecSpan_vecLift σ).monotone_u

variable (S : Submodule K (n → K)) (T : Submodule L (n → L))

lemma vecSpan_le_iff : vecSpan σ S ≤ T ↔ ∀ v ∈ S, vecMap σ v ∈ T := by
  rw [gc_vecSpan_vecLift σ]
  exact ⟨fun h _ hx => h hx, fun h _ => h _⟩

lemma vecSpan_vecLift_le : vecSpan σ (vecLift σ T) ≤ T :=
  (gc_vecSpan_vecLift σ).l_u_le _

@[simp]
lemma vecSpan_id : vecSpan (RingHom.id K) S = S :=
  Submodule.spanMap_id _

@[simp]
lemma vecLift_id : vecLift (RingHom.id K) S = S :=
  rfl

lemma vecSpan_vecSpan :
    vecSpan τ (vecSpan σ S) = vecSpan (τ.comp σ) S :=
  eq_of_forall_ge_iff fun _ => by
    rw [gc_vecSpan_vecLift τ, gc_vecSpan_vecLift σ, gc_vecSpan_vecLift (τ.comp σ)]
    rfl

lemma vecLift_vecLift (U : Submodule F (n → F)) :
    vecLift σ (vecLift τ U) = vecLift (τ.comp σ) U := rfl

@[simp]
lemma vecSpan_bot : vecSpan (n := n) σ ⊥ = ⊥ :=
  Submodule.spanMap_bot _

lemma vecSpan_sup (S' : Submodule K (n → K)) :
    vecSpan σ (S ⊔ S') = vecSpan σ S ⊔ vecSpan σ S' :=
  Submodule.spanMap_sup ..

lemma vecSpan_iSup {ι : Sort*} (s : ι → Submodule K (n → K)) :
    vecSpan σ (⨆ i, s i) = ⨆ i, vecSpan σ (s i) :=
  Submodule.spanMap_iSup ..

lemma vecSpan_span (s : Set (n → K)) :
    vecSpan σ (Submodule.span K s) = Submodule.span L (vecMap σ '' s) :=
  Submodule.spanMap_span ..

lemma vecSpan_span_range {ι : Type*} (v : ι → n → K) :
    vecSpan σ (Submodule.span K (Set.range v)) =
      Submodule.span L (Set.range (fun i => vecMap σ (v i))) :=
  Submodule.spanMap_span_range ..

lemma vecSpan_span_singleton (v : n → K) :
    vecSpan σ (Submodule.span K {v}) = Submodule.span L {vecMap σ v} := by
  rw [vecSpan_span, Set.image_singleton]

section

variable [Finite n]

@[simp]
lemma vecSpan_top : vecSpan (n := n) σ ⊤ = ⊤ :=
  (isBC_vecMap σ).spanMap_top

@[simp]
lemma vecLift_vecSpan : vecLift σ (vecSpan σ S) = S :=
  (isBC_vecMap σ).comap_spanMap _

lemma vecMap_mem_vecSpan_iff {S : Submodule K (n → K)} {v : n → K} :
    vecMap σ v ∈ vecSpan σ S ↔ v ∈ S :=
  (isBC_vecMap σ).apply_mem_spanMap_iff

lemma vecSpan_injective : Injective (vecSpan (n := n) σ) :=
  (isBC_vecMap σ).spanMap_injective

lemma vecSpan_le_vecSpan_iff {S S' : Submodule K (n → K)} :
    vecSpan σ S ≤ vecSpan σ S' ↔ S ≤ S' :=
  (isBC_vecMap σ).spanMap_le_spanMap_iff

lemma vecSpan_inf (S' : Submodule K (n → K)) :
    vecSpan σ (S ⊓ S') = vecSpan σ S ⊓ vecSpan σ S' :=
  (isBC_vecMap σ).spanMap_inf ..

lemma vecSpan_iInf {ι : Sort*} (s : ι → Submodule K (n → K)) :
    vecSpan σ (⨅ i, s i) = ⨅ i, vecSpan σ (s i) :=
  (isBC_vecMap σ).spanMap_iInf ..

lemma isBC_vecSpan :
    IsBC σ (fun v : S =>
      (⟨vecMap σ v, mem_vecSpan_of_mem _ v.prop⟩ : vecSpan σ S)) :=
  (isBC_vecMap σ).restrict_spanMap S

lemma finrank_vecSpan : Module.finrank L (vecSpan σ S) = Module.finrank K S :=
  (isBC_vecSpan σ S).finrank_eq

end

/-! ## Interaction with matrices -/

variable [Fintype n] (A : Matrix m n K)

lemma vecSpan_map :
    vecSpan σ (S.map A.mulVecLin) =
      (vecSpan σ S).map (A.map σ).mulVecLin :=
  Submodule.spanMap_map (fun x => (vecMap_mulVec σ A x).symm) _

lemma vecSpan_comap [Finite m] (U : Submodule K (m → K)) :
    vecSpan σ (U.comap A.mulVecLin) =
      (vecSpan σ U).comap (A.map σ).mulVecLin :=
  (isBC_vecMap σ).spanMap_comap (isBC_vecMap σ)
    (fun x => (vecMap_mulVec σ A x).symm) _

lemma vecSpan_range :
    vecSpan σ (LinearMap.range A.mulVecLin) =
      LinearMap.range (A.map σ).mulVecLin :=
  (isBC_vecMap σ).spanMap_range (fun x => (vecMap_mulVec σ A x).symm)

lemma vecSpan_ker [Finite m] :
    vecSpan σ (LinearMap.ker A.mulVecLin) = LinearMap.ker (A.map σ).mulVecLin :=
  (isBC_vecMap σ).spanMap_ker (isBC_vecMap σ) (fun x => (vecMap_mulVec σ A x).symm)

lemma vecLift_comap (U : Submodule L (m → L)) :
    vecLift σ (U.comap (A.map σ).mulVecLin) = (vecLift σ U).comap A.mulVecLin := by
  ext
  simp only [mem_vecLift, Submodule.mem_comap, mulVecLin_apply, vecMap_mulVec]

lemma map_vecSpan_le_iff (B : Matrix m n L) (U : Submodule L (m → L)) :
    (vecSpan σ S).map B.mulVecLin ≤ U ↔ ∀ v ∈ S, B *ᵥ vecMap σ v ∈ U := by
  rw [Submodule.map_le_iff_le_comap, vecSpan_le_iff]
  rfl

lemma map_vecSpan_le_vecSpan_iff [Finite m] (U : Submodule K (m → K)) :
    (vecSpan σ S).map (A.map σ).mulVecLin ≤ vecSpan σ U ↔ S.map A.mulVecLin ≤ U := by
  rw [← vecSpan_map, vecSpan_le_vecSpan_iff]

lemma matStable_vecSpan_iff (A : Matrix n n K) :
    MatStable (A.map σ) (vecSpan σ S) ↔ MatStable A S := by
  change vecSpan σ S ≤ (vecSpan σ S).comap (A.map σ).mulVecLin ↔
    S ≤ S.comap A.mulVecLin
  rw [← vecSpan_comap, vecSpan_le_vecSpan_iff]

lemma matStable_vecSpan (B : Matrix n n L) :
    MatStable B (vecSpan σ S) ↔ ∀ v ∈ S, B *ᵥ vecMap σ v ∈ vecSpan σ S :=
  vecSpan_le_iff σ S ((vecSpan σ S).comap B.mulVecLin)

end OAI.NumberTheory.Transcendence.Groups
