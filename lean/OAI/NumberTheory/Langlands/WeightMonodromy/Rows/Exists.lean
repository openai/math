module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Realization
public import Mathlib.Topology.Algebra.Monoid.Defs
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.LinearAlgebra.Langlands.MaxBasis
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Rows for weighted traces

Construct normalized integral rows for a weighted sum of traces of distinct absolutely
simple representations of a compact group. We use the determinant-maximizing basis in the
product of matrix algebras, instead of first embedding the lattice into a function module.
-/

open Module Set Function Submodule

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rows

open LinearAlgebra.Langlands

variable {K A G : Type} [NormedField K] [Ring A] [Algebra K A] [FiniteDimensional K A]
  [Group G] [TopologicalSpace G] [ContinuousMul G] [CompactSpace G]

private theorem perfect_pairing (t : A →ₗ[K] K)
    (h : ∀ y, (∀ x, t (x * y) = 0) → y = 0) :
    ∃ e : A ≃ₗ[K] Dual K A, ∀ x y, e y x = t (x * y) := by
  let f : A →ₗ[K] Dual K A := ((LinearMap.mul K A).compr₂ t).flip
  have hf : Injective f := (injective_iff_map_eq_zero f).mpr fun y hy ↦ h y fun x ↦
    LinearMap.congr_fun hy x
  exact ⟨f.linearEquivOfInjective hf (by simp), fun _ _ ↦ rfl⟩

/-- Normalized rows for a nondegenerate symmetric trace pairing. -/
public theorem exists_of_algebra (σ : G →* A) (hs : span K (range σ) = ⊤) (t : A →ₗ[K] K)
    (hc : Continuous (fun g ↦ t (σ g))) (hm : ∀ x y, t (x * y) = t (y * x))
    (h : ∀ y, (∀ x, t (x * y) = 0) → y = 0)
    (hn : ∀ g, ‖t (σ g)‖ ≤ 1) (hu : ∃ g, ‖t (σ g)‖ = 1) :
    ∃ (R : Rows G K) (e : (R.ι → K) ≃ₗ[K] A),
      (∀ g, e (R.row g) = σ g) ∧ (∀ g, R.coeff g = t (σ g)) := by
  obtain ⟨p, hp⟩ := perfect_pairing t h
  have c (l : Dual K A) : Continuous (l ∘ σ) := by
    obtain ⟨y, rfl⟩ := p.surjective l
    simp_rw [comp_def, hp]
    have hy : y ∈ span K (range σ) := hs.ge (mem_top)
    induction hy using span_induction with
    | mem _ hx =>
        obtain ⟨g, rfl⟩ := hx
        simp_rw [← map_mul]
        exact hc.comp (continuous_id.mul continuous_const)
    | zero => simp only [mul_zero]; exact continuous_const
    | add _ _ _ _ hx hy =>
        simp_rw [mul_add, map_add]
        exact hx.add hy
    | smul a _ _ hx =>
        simp_rw [mul_smul_comm, map_smul]
        exact hx.const_smul a
  obtain ⟨b, frame, hf, hb⟩ := exists_basis_coord_norm_le_one (finBasis K A) σ hs c
  let e := b.equivFun
  refine ⟨{
    ι := _
    row := fun g ↦ e (σ g)
    frame := frame
    row_frame := fun i ↦ by ext j; simp [e, hf, eq_comm, Pi.single_apply]
    continuous_row := continuous_pi (fun i ↦ c (b.coord i))
    norm_row_le := fun g ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hb g)
    act := ((e.conjAlgEquiv K).toAlgHom.comp (Algebra.lmul K A)).toMonoidHom.comp σ
    act_row := fun g k ↦ by
      change e (σ g * e.symm (e (σ k))) = _
      rw [map_mul σ, e.symm_apply_apply]
    right := fun g ↦ e.conj (LinearMap.mulRight K (σ g))
    right_row := fun g k ↦ by
      change e (e.symm (e (σ g)) * σ k) = _
      rw [map_mul σ, e.symm_apply_apply]
    gram := e.symm.trans (p.trans b.dualBasis.equivFun)
    coeff := fun g ↦ t (σ g)
    coeff_comm := fun g k ↦ by rw [map_mul σ, map_mul σ, hm]
    norm_coeff_le := hn
    exists_norm_coeff := hu
    dot_gram := ?_
  }, e.symm, fun _ ↦ e.symm_apply_apply _, fun _ ↦ rfl⟩
  intro g k
  rw [LinearEquiv.trans_apply, e.symm_apply_apply, map_mul σ, ← hp]
  simpa only [LinearEquiv.trans_apply, dotProduct, Basis.dualBasis_equivFun, map_sum,
    map_smul, smul_eq_mul] using congrArg (p (σ k)) (b.sum_equivFun (σ g))

private theorem trace_nondegenerate {V : Type} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (y : End K V)
    (h : ∀ x, LinearMap.trace K V (x * y) = 0) : y = 0 := by
  ext v
  let b := finBasis K V
  apply b.equivFun.injective
  rw [LinearMap.zero_apply, map_zero]
  funext i
  let l := (b.coord i).comp y
  change l v = 0
  rw [← LinearMap.trace_smulRight]
  exact h ((b.coord i).smulRight v)

public theorem exists_single (X : FRep K G) (hc : X.IsContinuous)
    (hs : span K (range X.ρ) = ⊤) {a : K} (ha : a ≠ 0)
    (hn : ∀ g, ‖a * X.char g‖ ≤ 1) (hu : ∃ g, ‖a * X.char g‖ = 1) :
    ∃ (R : Rows G K) (e : (R.ι → K) ≃ₗ[K] End K X),
      (∀ g, e (R.row g) = X.ρ g) ∧ (∀ g, R.coeff g = a * X.char g) := by
  refine exists_of_algebra X.ρ hs (a • LinearMap.trace K X)
    (hc.continuous_char.const_mul a) (fun x y ↦ ?_) (fun y h ↦ ?_) hn hu
  · exact congrArg (a * ·) (LinearMap.trace_comp_comm' y x)
  · exact trace_nondegenerate y fun x ↦ (mul_eq_zero.mp (h x)).resolve_left ha

/-- Rows and realization for a normalized weighted sum of traces. -/
public theorem exists_realization {I : Type} [Fintype I]
    (X : I → FRep K G) (hc : ∀ i, (X i).IsContinuous)
    (hs : span K (range fun g i ↦ (X i).ρ g) = ⊤) {a : I → K} (ha : ∀ i, a i ≠ 0)
    (hn : ∀ g, ‖∑ i, a i * (X i).char g‖ ≤ 1)
    (hu : ∃ g, ‖∑ i, a i * (X i).char g‖ = 1) :
    ∃ R : Rows G K, Nonempty (R.Realization X) ∧ ∀ g, R.coeff g = ∑ i, a i * (X i).char g := by
  classical
  let σ : G →* ∀ i, End K (X i) := MonoidHom.pi (fun i ↦ (X i).ρ)
  let t : (∀ i, End K (X i)) →ₗ[K] K :=
    ∑ i, a i • ((LinearMap.trace K (X i)).comp (LinearMap.proj i))
  have ht x : t x = ∑ i, a i * LinearMap.trace K (X i) (x i) := LinearMap.sum_apply ..
  have htσ g : t (σ g) = ∑ i, a i * (X i).char g := ht _
  refine (exists_of_algebra σ hs t ?c ?m ?h
    (by simpa only [htσ] using hn) (by simpa only [htσ] using hu)).elim ?done
  case done =>
    rintro R ⟨e, he, he'⟩
    exact ⟨R, ⟨⟨e, fun g ↦ congrFun (he g)⟩⟩, fun g ↦ (he' g).trans (htσ g)⟩
  case c =>
    simp_rw [htσ]
    exact continuous_finsetSum _ (fun i _ ↦ (hc i).continuous_char.const_mul _)
  case m =>
    intro x y
    rw [ht, ht]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (a i * ·) (LinearMap.trace_comp_comm' (y i) (x i))
  case h =>
    intro y h
    funext i
    refine trace_nondegenerate (y i) fun x ↦ ?_
    specialize h (Pi.single i x)
    rw [ht, Finset.sum_eq_single i] at h
    · simpa only [Pi.mul_apply, Pi.single_eq_same] using (mul_eq_zero.mp h).resolve_left (ha i)
    · intro j _ hj
      rw [Pi.mul_apply, Pi.single_eq_of_ne hj, zero_mul, map_zero, mul_zero]
    · simp

end OAI.NumberTheory.Langlands.WeightMonodromy.Rows
