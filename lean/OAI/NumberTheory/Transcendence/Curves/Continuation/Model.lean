module

public import OAI.NumberTheory.Transcendence.Curves.Continuation.Spec
public import OAI.NumberTheory.Transcendence.Shared.ProdSwap

/-!
# Transport model lemmas

In particular for changing endpoint frames.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Matrix MatrixApprox
open Real (log)
open scoped Kronecker

variable {X Y X' Y' : Type*} {m n : ℕ}
  {S : Set (Matrix X Y ℂ)} {F M : Matrix (X × Fin m) (Y × Fin n) ℂ}
  {h p r j : ℝ} {d : ℂ} {g : Matrix X Y ℂ}

theorem kron_mem_allowed {a : Matrix X Y ℂ} (ha : a ∈ S)
    (c : Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S :=
  Submodule.subset_span ⟨a, ha, c, rfl⟩

theorem kron_mem_allowed_of_mem_span {a : Matrix X Y ℂ}
    (ha : a ∈ Submodule.span ℂ S) (c : Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S := by
  induction ha using Submodule.span_induction with
  | mem _ ha => exact kron_mem_allowed ha _
  | zero => rw [zero_kronecker]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [add_kronecker]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [smul_kronecker]; exact Submodule.smul_mem _ _ hx

theorem mem_allowed_iff :
    F ∈ allowed m n S ↔ ∀ i k, F.prodSwap.prodBlock i k ∈ Submodule.span ℂ S := by
  constructor
  · intro hf i k
    unfold allowed at hf
    induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨a, ha, c, rfl⟩ := hx
      rw [prodSwap_kron, prodBlock_kronecker]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ha)
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => exact Submodule.smul_mem _ _ hx
  · intro hf
    rw [← prodSwap_prodSwap F, ← sum_kron_prodBlock F.prodSwap]
    simp only [prodSwap_sum, prodSwap_kron]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
      kron_mem_allowed_of_mem_span (hf i k) _

theorem allowed_mono {S' : Set (Matrix X Y ℂ)} (h : S ⊆ S') :
    allowed m n S ≤ allowed m n S' :=
  fun _ hf => mem_allowed_iff.mpr fun i k =>
    Submodule.span_mono h (mem_allowed_iff.mp hf i k)

theorem HasModel.mono [Fintype Y] [DecidableEq Y] (hf : HasModel h p r j S d g F)
    {h' p' r' j' : ℝ} (hh : h ≤ h') (hp : p ≤ p') (hr : r ≤ r') (hj : j ≤ j') :
    HasModel h' p' r' j' S d g F := by
  obtain ⟨h1, h2, M, h3, h4, h5, h6⟩ := hf
  exact ⟨h1.mono hh, h2.mono hj, M, h3, h4.mono hh, h5.mono hj, h6.mono hr hp⟩

theorem HasModel.widen [Fintype Y] [DecidableEq Y] (hf : HasModel h p r j S d g F)
    {S' : Set (Matrix X Y ℂ)} (hs : S ⊆ S') :
    HasModel h p r j S' d g F := by
  obtain ⟨h1, h2, M, h3, h4⟩ := hf
  exact ⟨h1, h2, M, allowed_mono hs h3, h4⟩

variable [Fintype X] [Fintype Y] (a : Matrix Y Y' ℂ) (b : Matrix X' X ℂ)
  {S' : Set (Matrix X' Y' ℂ)} {u v c : ℝ}

def gauge :
    Matrix (X × Fin m) (Y × Fin n) ℂ →ₗ[ℂ] Matrix (X' × Fin m) (Y' × Fin n) ℂ where
  toFun F :=
    (b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * F *
      (a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
  map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem gauge_kron (g : Matrix X Y ℂ) (D : Matrix (Fin m) (Fin n) ℂ) :
    gauge a b (g ⊗ₖ D) = (b * g * a) ⊗ₖ D := by
  simp only [gauge, LinearMap.coe_mk, AddHom.coe_mk,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem gauge_allowed (hf : F ∈ allowed m n S) (hs : ∀ g ∈ S, b * g * a ∈ S') :
    gauge a b F ∈ allowed m n S' := by
  suffices allowed m n S ≤ (allowed m n S').comap (gauge a b) from this hf
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, D, rfl⟩
  change gauge a b _ ∈ allowed m n S'
  rw [gauge_kron]
  exact kron_mem_allowed (hs x hx) D

theorem cut_gauge [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (d : ℂ)
    (F : Matrix (X × Fin m) (Y × Fin n) ℂ) :
    cut d (gauge a b F) = gauge a b (cut d F) := by
  simp only [gauge, LinearMap.coe_mk, AddHom.coe_mk, cut, Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

variable {a b}

theorem small_gauge (hf : MatSmall h F) (ha : MatSmall u a) (hb : MatSmall v b)
    (hc : u + v + log (Fintype.card X) + log (Fintype.card Y) ≤ c) :
    MatSmall (h+c) (gauge a b F) :=
  ((hb.kron_one_mul hf).mul_kron_one ha).mono (by linarith only [hc])

variable [Fintype Y'] [DecidableEq Y] [DecidableEq Y']

theorem HasModel.transform (hf : HasModel h p r j S d g F)
    (ha : MatSmall u a) (hb : MatSmall v b)
    (hc : u + v + log (Fintype.card X) + log (Fintype.card Y) ≤ c)
    (hs : ∀ x ∈ S, b * x * a ∈ S') :
    HasModel (h+c) (p+c) r (j+c) S' d (b * g * a) (gauge a b F) := by
  obtain ⟨h1, h2, M, h3, h4, h5, L, hl, he⟩ := hf
  refine ⟨small_gauge h1 ha hb hc, ?_, _, gauge_allowed a b h3 hs,
    small_gauge h4 ha hb hc, ?_, gauge a b L, ?_, ?_⟩
  · rw [cut_gauge, ← gauge_kron, ← map_sub]
    exact small_gauge h2 ha hb hc
  · rw [cut_gauge, ← gauge_kron, ← map_sub]
    exact small_gauge h5 ha hb hc
  · exact (hl.mul_left _).mul_right _
  · rw [← map_sub, ← map_sub]
    exact small_gauge he ha hb hc

end OAI.NumberTheory.Transcendence.Curves.Continuation
