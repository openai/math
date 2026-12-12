module

public import OAI.NumberTheory.Transcendence.Arcs.Blocks
public import OAI.NumberTheory.Transcendence.Arcs.Pairing

/-!
# Block diagonal pairings

* `Blocks.Splits` for spaces stable under the componentwise action.
* `BlockPairing` extends `Blocks` and `Pairing`. `parts`: the tuple of alternating pairings.
* `BlockPairing.Triple`: spaces closed under a ternary product defined using this tuple.
* `BlockPairing.Tied`: equivalence relation tying blocks by equality of forms on a subspace.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs
open Matrix
open scoped ComplexConjugate

variable {ι I : Type*} {V : Submodule ℂ (ι → ℂ)}

namespace Blocks

variable {x y : ι → ℂ} {S : Blocks ι I}

/-- Stable by all componentwise scalars. -/
def Splits (S : Blocks ι I) (V : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ (c : I → ℂ) ⦃x⦄, x ∈ V → S.scale c x ∈ V

theorem splits_top : S.Splits ⊤ := fun _ _ _ => Submodule.mem_top

theorem Splits.cut (h : S.Splits V) (b : Set I) (hx : x ∈ V) : S.cut b x ∈ V :=
  h _ hx

theorem Splits.atBlock (h : S.Splits V) (i : I) (hx : x ∈ V) : S.atBlock i x ∈ V :=
  h _ hx

theorem splits_iff [Finite I] :
    S.Splits V ↔ ∀ i : I, ∀ x ∈ V, S.atBlock i x ∈ V := by
  refine ⟨fun h i _ => h.atBlock i, fun h c x hx => ?_⟩
  cases nonempty_fintype I
  rw [S.scale_eq_sum]
  exact V.sum_mem fun i _ => V.smul_mem _ (h i x hx)

theorem Splits.mem_iff [Finite I] (h : S.Splits V) :
    x ∈ V ↔ ∀ i, S.atBlock i x ∈ V := by
  cases nonempty_fintype I
  refine ⟨fun hx i => h.atBlock i hx, fun hi => ?_⟩
  rw [← S.sum_atBlock x]
  exact V.sum_mem fun i _ => hi i

theorem Splits.join [Finite I] (h : S.Splits V) {f : I → ι → ℂ}
    (hf : ∀ i, f i ∈ V) : S.join f ∈ V :=
  h.mem_iff.mpr fun i => by rw [atBlock_join]; exact h.atBlock i (hf i)

variable (S)

theorem cut_vx (b : Set I) (p : ι → ℂ) : S.cut b (vx p) = vx (S.cut b p) := by
  rw [vx_eq, map_smul, map_add, cut_star, ← vx_eq]

theorem cut_vy (b : Set I) (p : ι → ℂ) : S.cut b (vy p) = vy (S.cut b p) := by
  rw [vy_eq, map_smul, map_sub, cut_star, ← vy_eq]

theorem atBlock_vx (i : I) (p : ι → ℂ) : S.atBlock i (vx p) = vx (S.atBlock i p) :=
  S.cut_vx _ _

theorem atBlock_vy (i : I) (p : ι → ℂ) : S.atBlock i (vy p) = vy (S.atBlock i p) :=
  S.cut_vy _ _

end Blocks

/-- A pairing and a decomposition into pairwise orthogonal blocks. -/
@[ext] structure BlockPairing (ι I : Type*) extends Blocks ι I, Pairing ι where
  aligned : toBlocks.Aligned mat

namespace BlockPairing
open Pairing Blocks

section
variable [Fintype ι] (ω : BlockPairing ι I)

/-- The tuple of alternating forms. -/
def parts : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] (I → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y i => ω.bilin (ω.atBlock i x) y)
    (by intros; funext; simp) (by intros; funext; simp)
    (by intros; funext; simp) (by intros; funext; simp)

variable (x y : ι → ℂ)

/-- Left-slot definition. -/
theorem parts_apply (i : I) :
    ω.parts x y i = ω.bilin (ω.atBlock i x) y := rfl

theorem bilin_scale (c : I → ℂ) :
    ω.bilin (ω.scale c x) y = ω.bilin x (ω.scale c y) := by
  rw [bilin_eq, bilin_eq, scale_dot, ω.aligned.scale_mulVec]

theorem bilin_cut (b : Set I) :
    ω.bilin (ω.cut b x) y = ω.bilin x (ω.cut b y) :=
  ω.bilin_scale ..

theorem bilin_atBlock (i : I) :
    ω.bilin (ω.atBlock i x) y = ω.bilin x (ω.atBlock i y) :=
  ω.bilin_scale ..

theorem parts_apply' (i : I) :
    ω.parts x y i = ω.bilin x (ω.atBlock i y) :=
  ω.bilin_atBlock ..

theorem parts_eq (i : I) :
    ω.parts x y i = ω.bilin (ω.atBlock i x) (ω.atBlock i y) := by
  rw [parts_apply', bilin_atBlock]; simp

theorem parts_sum [Fintype I] :
    ∑ i, ω.parts x y i = ω.bilin x y := by
  simp_rw [parts_apply']
  rw [← map_sum, sum_atBlock]

theorem parts_comm : ω.parts x y = -ω.parts y x := by
  funext i
  rw [Pi.neg_apply, parts_eq, parts_eq, ω.comm]

@[simp] theorem parts_self : ω.parts x x = 0 := by funext; simp [parts_eq]

@[simp] theorem star_parts : star (ω.parts x y) = ω.parts (star x) (star y) := by
  funext; simp [parts_apply, atBlock_star]

theorem parts_scale_left (c : I → ℂ) :
    ω.parts (ω.scale c x) y = c * ω.parts x y := by
  funext; simp [parts_apply]

theorem parts_scale_right (c : I → ℂ) :
    ω.parts x (ω.scale c y) = c * ω.parts x y := by
  funext; simp [parts_apply']

theorem parts_cut_left (b : Set I) :
    ω.parts (ω.cut b x) y = b.indicator (ω.parts x y) := by
  rw [cut, parts_scale_left]
  funext i; by_cases h : i ∈ b <;> simp [h]

theorem parts_cut_right (b : Set I) :
    ω.parts x (ω.cut b y) = b.indicator (ω.parts x y) := by
  rw [cut, parts_scale_right]
  funext i; by_cases h : i ∈ b <;> simp [h]

@[simp] theorem parts_atBlock_left (i : I) :
    ω.parts (ω.atBlock i x) y i = ω.parts x y i := by
  simp [atBlock, parts_cut_left]

@[simp] theorem parts_atBlock_right (i : I) :
    ω.parts x (ω.atBlock i y) i = ω.parts x y i := by
  simp [atBlock, parts_cut_right]

@[simp] theorem parts_join_left (f : I → ι → ℂ) (i : I) :
    ω.parts (ω.join f) y i = ω.parts (f i) y i := by simp [parts_apply]

@[simp] theorem parts_join_right (f : I → ι → ℂ) (i : I) :
    ω.parts x (ω.join f) i = ω.parts x (f i) i := by simp [parts_apply']

theorem splits_rad : ω.Splits ω.rad := by
  intro c v hv
  rw [mem_rad, ← ω.aligned.scale_mulVec, ω.mem_rad.mp hv, map_zero]

variable {x y}

theorem parts_rad_right (hy : y ∈ ω.rad) (x) : ω.parts x y = 0 :=
  funext fun _ => ω.rad_right hy _

theorem parts_rad_left (hx : x ∈ ω.rad) (y) : ω.parts x y = 0 := by
  rw [parts_comm, ω.parts_rad_right hx, neg_zero]

theorem parts_congr {u v} (hx : x - u ∈ ω.rad) (hy : y - v ∈ ω.rad) :
    ω.parts x y = ω.parts u v := by
  have ex := ω.parts_rad_left hx y
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at ex
  have ey := ω.parts_rad_right hy u
  rw [map_sub, sub_eq_zero] at ey
  exact ex.trans ey

/-- Component areas of a period vector. -/
def areas (p : ι → ℂ) (i : I) : ℝ := ω.area (ω.atBlock i p)

theorem ofReal_areas (p : ι → ℂ) (i : I) :
    (ω.areas p i : ℂ) = ω.parts (vx p) (vy p) i := by
  rw [areas, ofReal_area, parts_eq, atBlock_vx, atBlock_vy]

theorem areas_eq (p : ι → ℂ) (i : I) :
    (ω.areas p i : ℂ) = Complex.I / 2 * ω.parts p (star p) i := by
  rw [areas, area_eq, parts_eq, atBlock_star]

theorem areas_sum [Fintype I] (p : ι → ℂ) : ∑ i, ω.areas p i = ω.area p := by
  apply Complex.ofReal_injective
  simp [ofReal_areas, parts_sum, ofReal_area]

theorem areas_eq_one (p : ι → ℂ) :
    ω.areas p = 1 ↔ ω.parts (vx p) (vy p) = 1 := by
  rw [funext_iff, funext_iff]
  simp [← ofReal_areas]

@[simp] theorem areas_scale (c : I → ℂ) (p : ι → ℂ) (i : I) :
    ω.areas (ω.scale c p) i = ‖c i‖ ^ 2 * ω.areas p i := by simp [areas]

@[simp] theorem areas_scale_real (c : I → ℝ) (p : ι → ℂ) (i : I) :
    ω.areas (ω.scale (fun j => (c j : ℂ)) p) i = (c i) ^ 2 * ω.areas p i := by
  rw [areas_scale]
  simp

theorem areas_add_rad (hy : y ∈ ω.rad) (p) : ω.areas (p + y) = ω.areas p := by
  funext i
  rw [areas, areas, map_add, ω.area_add_rad (ω.splits_rad.atBlock i hy)]

@[fun_prop] theorem continuous_parts {X : Type*} [TopologicalSpace X] {f g : X → ι → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => ω.parts (f x) (g x) := by
  refine continuous_pi fun i => ?_
  simp only [parts_apply]
  exact ω.continuous_bilin ((ω.atBlock (R := ℂ) i).continuous_of_finiteDimensional.comp hf) hg

@[fun_prop] theorem continuous_areas : Continuous ω.areas :=
  continuous_pi fun i => ω.continuous_area.comp
    (ω.atBlock (R := ℂ) i).continuous_of_finiteDimensional

/-- Closed under the ternary operation of scaling a member by a pairing between members. -/
def Triple (V : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ ⦃x y z⦄, x ∈ V → y ∈ V → z ∈ V → ω.scale (ω.parts x y) z ∈ V

theorem triple_of_splits (h : ω.Splits V) : ω.Triple V :=
  fun _ _ _ _ _ hz => h _ hz

/-- Two components tied together: their pairings agree on V. -/
def Tied (V : Submodule ℂ (ι → ℂ)) (i j : I) : Prop :=
  ∀ ⦃x y⦄, x ∈ V → y ∈ V → ω.parts x y i = ω.parts x y j

variable {ω} {i j k : I}

namespace Tied

@[refl] theorem refl (i : I) : ω.Tied V i i :=
  fun _ _ _ _ => rfl

@[symm] theorem symm (h : ω.Tied V i j) : ω.Tied V j i :=
  fun _ _ hx hy => (h hx hy).symm

theorem trans (h : ω.Tied V i j) (h' : ω.Tied V j k) : ω.Tied V i k :=
  fun _ _ hx hy => (h hx hy).trans (h' hx hy)

theorem areas_eq (h : ω.Tied V i j) {p} (hx : vx p ∈ V) (hy : vy p ∈ V) :
    ω.areas p i = ω.areas p j :=
  Complex.ofReal_injective (by rw [ofReal_areas, ofReal_areas, h hx hy])

theorem eq_of_splits (h : ω.Tied V i j) (s : ω.Splits V) (hx : x ∈ V) (hy : y ∈ V)
    (ne : ω.parts x y i ≠ 0) : i = j := by
  by_contra e
  have t := h (s.atBlock i hx) hy
  rw [parts_atBlock_left, atBlock, parts_cut_left,
    Set.indicator_of_notMem (by simpa using Ne.symm e)] at t
  exact ne t

end Tied

theorem tied_equivalence : Equivalence (ω.Tied V) := ⟨.refl, .symm, .trans⟩

end

end BlockPairing
open Pairing Blocks

section sigma
variable {κ : I → Type*}

namespace Blocks

theorem project_star (i : I) (p : (Σ i, κ i) → ℂ) :
    project i (star p) = star (project i p) := rfl

theorem project_vx (i : I) (p : (Σ i, κ i) → ℂ) :
    project i (vx p) = vx (project i p) := rfl

theorem project_vy (i : I) (p : (Σ i, κ i) → ℂ) :
    project i (vy p) = vy (project i p) := rfl

theorem embed_star (i : I) (x : κ i → ℂ) :
    embed i (star x) = star (embed i x) := by
  refine project_ext fun j => ?_
  rw [project_star]
  obtain rfl | h := eq_or_ne j i <;> simp [*]

theorem embed_vx (i : I) (x : κ i → ℂ) :
    embed i (vx x) = vx (embed i x) := by
  rw [vx_eq, vx_eq, map_smul, map_add, embed_star]

theorem embed_vy (i : I) (x : κ i → ℂ) :
    embed i (vy x) = vy (embed i x) := by
  rw [vy_eq, vy_eq, map_smul, map_sub, embed_star]

theorem dot_sigma {R : Type*} [CommRing R] [Fintype I] [∀ i, Fintype (κ i)]
    (x y : (Σ i, κ i) → R) :
    x ⬝ᵥ y = ∑ i, project i x ⬝ᵥ project i y :=
  Fintype.sum_sigma _

end Blocks

variable [DecidableEq I]

@[simp] theorem barM_blockDiagonal' {μ : I → Type*} (A : ∀ i, Matrix (κ i) (μ i) ℂ) :
    barM (blockDiagonal' A) = blockDiagonal' (fun i => barM (A i)) :=
  blockDiagonal'_map A _ (map_zero conj)

namespace BlockPairing
variable (ω : ∀ i, Pairing (κ i))

/-- Orthogonal direct sum. -/
def sigma : BlockPairing (Σ i, κ i) I where
  toBlocks := Blocks.sigma κ
  mat := blockDiagonal' (fun i => (ω i).mat)
  skew := by
    rw [blockDiagonal'_transpose, ← blockDiagonal'_neg]
    exact congrArg blockDiagonal' (funext fun i => (ω i).skew)
  real := by simp [real]
  aligned := aligned_blockDiagonal _

@[simp] theorem sigma_toBlocks : (sigma ω).toBlocks = Blocks.sigma κ := rfl

@[simp] theorem sigma_mat : (sigma ω).mat = blockDiagonal' (fun i => (ω i).mat) := rfl

variable [Fintype I] [∀ i, Fintype (κ i)]

theorem sigma_bilin (x y) :
    (sigma ω).bilin x y = ∑ i, (ω i).bilin (project i x) (project i y) := by
  rw [bilin_eq, dot_sigma]
  simp [bilin_eq]

@[simp] theorem sigma_parts (x y) (i : I) :
    (sigma ω).parts x y i = (ω i).bilin (project i x) (project i y) := by
  rw [parts_apply, sigma_bilin, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

@[simp] theorem sigma_areas (p) (i : I) :
    (sigma ω).areas p i = (ω i).area (project i p) :=
  Complex.ofReal_injective (by rw [ofReal_areas, sigma_parts, project_vx, project_vy, ofReal_area])

theorem sigma_area (p) :
    (sigma ω).area p = ∑ i, (ω i).area (project i p) := by
  rw [← (sigma ω).areas_sum]; simp

@[simp] theorem sigma_bilin_embed_left (i : I) (x y) :
    (sigma ω).bilin (embed i x) y = (ω i).bilin x (project i y) := by
  rw [sigma_bilin, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

@[simp] theorem sigma_bilin_embed_right (i : I) (x y) :
    (sigma ω).bilin x (embed i y) = (ω i).bilin (project i x) y := by
  rw [(sigma ω).comm, sigma_bilin_embed_left, ← (ω i).comm]

theorem sigma_rad {x} :
    x ∈ (sigma ω).rad ↔ ∀ i, project i x ∈ (ω i).rad := by
  simp only [mem_rad, sigma_mat]
  refine ⟨fun h i => by simpa using congrArg (project i) h, fun h => project_ext (fun i => ?_)⟩
  simpa using h i

@[simp] theorem sigma_rad_embed (i : I) (x) :
    embed i x ∈ (sigma ω).rad ↔ x ∈ (ω i).rad := by
  rw [sigma_rad]
  refine ⟨fun h => by simpa using h i, fun h j => ?_⟩
  obtain rfl | e := eq_or_ne j i <;> simp [*]

end BlockPairing
end sigma

/-! ## Multiplier algebra and ties -/

namespace Blocks

/-- The scalar tuples preserving a subspace. -/
def multipliers (S : Blocks ι I) (V : Submodule ℂ (ι → ℂ)) :
    Subalgebra ℂ (I → ℂ) where
  carrier := {c | ∀ ⦃x⦄, x ∈ V → S.scale c x ∈ V}
  mul_mem' ha hb x hx := by rw [← scale_scale]; exact ha (hb hx)
  add_mem' ha hb x hx := by
    rw [map_add, LinearMap.add_apply]; exact V.add_mem (ha hx) (hb hx)
  algebraMap_mem' c x hx := by rw [S.scale.commutes]; exact V.smul_mem c hx

theorem mem_multipliers {S : Blocks ι I} {c : I → ℂ} :
    c ∈ S.multipliers V ↔ ∀ ⦃x⦄, x ∈ V → S.scale c x ∈ V := Iff.rfl

/-- Elementary interpolation on a finite type. -/
theorem mem_pi_subalgebra {K : Type*} [Field K] [Finite I] (A : Subalgebra K (I → K))
    (c : I → K) (h : ∀ i j, (∀ a ∈ A, a i = a j) → c i = c j) : c ∈ A := by
  classical
  cases nonempty_fintype I
  have aux (s : Finset I) : ∃ a ∈ A, ∀ j ∈ s, a j = c j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, A.zero_mem, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨a, ha, ea⟩ := ih
      by_cases e : a i = c i
      · exact ⟨a, ha, (Finset.forall_mem_insert ..).mpr ⟨e, ea⟩⟩
      have sep (j : s) : ∃ b ∈ A, b i = 1 ∧ b j = 0 := by
        have n : ¬ ∀ a ∈ A, a i = a j :=
          fun w => e (by rw [w a ha, h i j w, ea _ j.2])
        push Not at n
        obtain ⟨b, hb, ne⟩ := n
        exact ⟨(b i - b j)⁻¹ • (b - algebraMap K _ (b j)),
          A.smul_mem (A.sub_mem hb (A.algebraMap_mem _)) _,
          by simp [sub_ne_zero.mpr ne], by simp⟩
      choose b hb eb zb using sep
      refine ⟨a + (c i - a i) • ∏ j, b j,
        A.add_mem ha (A.smul_mem (prod_mem fun j _ => hb j) _),
        (Finset.forall_mem_insert ..).mpr ⟨by simp [Finset.prod_apply, eb], ?_⟩⟩
      intro j hj
      rw [Pi.add_apply, Pi.smul_apply, Finset.prod_apply,
        Finset.prod_eq_zero (Finset.mem_univ (⟨j,hj⟩ : s)) (zb _), smul_zero, add_zero, ea j hj]
  obtain ⟨a, ha, ea⟩ := aux Finset.univ
  exact (show a = c from funext fun j => ea j (Finset.mem_univ _)) ▸ ha

end Blocks

namespace BlockPairing

variable [Fintype ι] {ω : BlockPairing ι I} {x y : ι → ℂ} {i j : I}

theorem Tied.eq_of_multiplier (h : ω.Tied V i j) (hx : x ∈ V) (hy : y ∈ V)
    (ne : ω.parts x y i ≠ 0) {c : I → ℂ} (hc : c ∈ ω.multipliers V) :
    c i = c j := by
  have e := h (mem_multipliers.mp hc hx) hy
  rw [parts_scale_left, Pi.mul_apply, Pi.mul_apply, ← h hx hy] at e
  exact mul_right_cancel₀ ne e

namespace Triple

theorem parts_mem (h : ω.Triple V) (hx : x ∈ V) (hy : y ∈ V) :
    ω.parts x y ∈ ω.multipliers V :=
  mem_multipliers.mpr fun _ => h hx hy

variable [Finite I]

theorem multiplier_mem (h : ω.Triple V) (c : I → ℂ)
    (hc : ∀ i j, ω.Tied V i j → c i = c j) : c ∈ ω.multipliers V :=
  mem_pi_subalgebra _ _ fun i j e => hc i j fun _ _ hx hy => e _ (h.parts_mem hx hy)

theorem scale_mem (h : ω.Triple V) (c : I → ℂ)
    (hc : ∀ i j, ω.Tied V i j → c i = c j)
    (hx : x ∈ V) : ω.scale c x ∈ V :=
  mem_multipliers.mp (h.multiplier_mem c hc) hx

theorem splits (h : ω.Triple V) (e : ∀ i j, ω.Tied V i j → i = j) :
    ω.Splits V :=
  fun c _ => h.scale_mem c fun i j hij => congrArg c (e i j hij)

theorem splits_iff (h : ω.Triple V) (hx : x ∈ V) (hy : y ∈ V)
    (ne : ∀ i, ω.parts x y i ≠ 0) :
    ω.Splits V ↔ ∀ i j, ω.Tied V i j → i = j :=
  ⟨fun s i _ hij => hij.eq_of_splits s hx hy (ne i), h.splits⟩

theorem cut_mem (h : ω.Triple V) (b : Set I)
    (hb : ∀ i j, ω.Tied V i j → (i ∈ b ↔ j ∈ b))
    (hx : x ∈ V) : ω.cut b x ∈ V := by
  refine h.scale_mem _ (fun i j hij => ?_) hx
  by_cases hi : i ∈ b
  · simp [hi, (hb i j hij).mp hi]
  · simp [hi, (hb i j hij).not.mp hi]

theorem cut_tied_mem (h : ω.Triple V) (i : I) (hx : x ∈ V) :
    ω.cut {j | ω.Tied V i j} x ∈ V :=
  h.cut_mem _ (fun _ _ e => ⟨(·.trans e), (·.trans e.symm)⟩) hx

end Triple
end BlockPairing
end OAI.NumberTheory.Transcendence.Arcs
