module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.TwoTier
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Compression

/-!
# Mixed formulas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
variable {n : ℕ} {A : StarSubalgebra ℝ (Mat n)} {a : ℝ} {V : Volume n}

lemma Laws.volume_twin (l : Laws A a V) {D : Sq n Unit} (h : Herm A D) :
    V.v D = max (width a D ()) 0 := by
  set t := width a D ()
  by_cases ht : 0 ≤ t
  · let f := Equiv.emptySum Empty Unit
    let Z : Sq n Empty := 0
    have hz : Herm A Z := .zero
    have hx : Column A (0 : Empty → Mat n) := fun i => i.elim
    rw [← l.perm f h, max_eq_left ht,
      l.congr (h.submatrix _) (hz.augment hx a t), l.split hz ht, l.empty, mul_one]
    constructor
    · rintro (i|i)
      · exact i.elim
      · change theta (D () ()) = theta (diagVal a t)
        apply mul_left_cancel₀ l.pos.ne'
        exact (width_diag l.n_pos l.pos.ne' t).symm
    · exact fun i j hij => (hij (f.injective (Subsingleton.elim ..))).elim
  · have ht' : t ≤ 0 := (not_le.mp ht).le
    rw [max_eq_right ht']
    apply le_antisymm _ (l.range h).1
    simpa [← show t = width a D () from rfl, ht'] using (l.range h).2

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

def cull [Fintype τ] (D : M.Sq ι) (u : κ → ι) (v : τ → ι) : M.Sq κ :=
  M.schur (D.submatrix u u) (D.submatrix u v) (D.submatrix v v)

lemma strip_cull [Fintype τ] (D : M.Sq ι) (u : κ → ι) (v : τ → ι) :
    M.strip (M.cull D u v) = MatrixVolume.residual (M.strip D) u v :=
  M.strip_schur

lemma det_empty_idx [Fintype ι] [IsEmpty ι] (D : M.Sq ι) :
    M.det D = 1 := by
  rw [Subsingleton.elim D (M.eye ι), M.det_eye]

abbrev pollen (V : MatrixVolume.Volume M.n) (p : ι → Bool) (D : M.Sq ι) : ℝ :=
  V.mix M.a p (M.strip D)

variable {V : MatrixVolume.Volume M.n}

lemma locComp {E F G : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    [PseudoEMetricSpace G] {s : Set E} {t : Set F} {f : E → F} {g : F → G}
    (hg : LocallyLipschitzOn t g) (hf : LocallyLipschitzOn s f) (hst : Set.MapsTo f s t) :
    LocallyLipschitzOn s (g ∘ f) := by
  intro x hx
  obtain ⟨c, u, hu, hlu⟩ := hf hx
  obtain ⟨d, v, hv, hlv⟩ := hg (hst hx)
  refine ⟨d*c, u ∩ f ⁻¹' v, Filter.inter_mem hu ?_, hlv.comp
    (hlu.mono Set.inter_subset_left) (fun _ h => h.2)⟩
  exact (hf.continuousOn x hx).tendsto_nhdsWithin hst hv

variable [MatrixVolume.MixedTheorem]

lemma pollen_lipschitz [Fintype ι] (l : MatrixVolume.Laws M.A M.a V) (p : ι → Bool) :
    LocallyLipschitzOn {D : M.Sq ι | D.IsHermitian} (M.pollen V p) := by
  let f : M.Sq ι →L[ℝ] MatrixVolume.Sq M.n ι := M.stripLinear.toContinuousLinearMap
  exact locComp (f := f) (g := V.mix M.a p) ((MatrixVolume.MixedTheorem.result l).lipschitz p)
    f.lipschitzWith.locallyLipschitz.locallyLipschitzOn
    (fun D h => (M.herm_strip D).mpr h)

lemma pollen_remove [Fintype ι] [Fintype κ] [Fintype τ]
    (l : MatrixVolume.Laws M.A M.a V)
    {p : ι → Bool} {D : M.Sq ι} (u : κ → ι) (v : τ → ι) (h : D.IsHermitian)
    (huv : Function.Bijective (Sum.elim u v)) (hp : ∀ i, p (v i) = true)
    (hv : M.PD (D.submatrix v v)) :
    M.pollen V p D =
      M.det (D.submatrix v v) * M.pollen V (p ∘ u) (M.cull D u v) := by
  unfold pollen
  rw [M.strip_cull, ← M.factor_strip]
  exact (MatrixVolume.MixedTheorem.result l).remove u v ((M.herm_strip D).mpr h) huv hp
    ((M.pos_strip _).mpr hv)

lemma pollen_reindex [Fintype ι] [Fintype κ] (l : MatrixVolume.Laws M.A M.a V)
    (e : κ ≃ ι) {D : M.Sq ι} (h : D.IsHermitian) (p : ι → Bool) :
    M.pollen V (p ∘ e) (D.submatrix e e) = M.pollen V p D := by
  have he : Function.Bijective (Sum.elim e (Empty.elim : Empty → ι)) := by
    constructor
    · rintro (i|i) (j|j) <;> try exact j.elim
      · exact fun h => congrArg Sum.inl (e.injective h)
      · exact i.elim
    · exact fun i => ⟨.inl (e.symm i), e.apply_symm_apply i⟩
  rw [M.pollen_remove l e Empty.elim h he (fun i => i.elim) (M.pd_of_isEmpty _),
    M.det_empty_idx, cull, Subsingleton.elim (D.submatrix e Empty.elim) 0, M.schur_zero, one_mul]

lemma pollen_single [Fintype ι] (l : MatrixVolume.Laws M.A M.a V)
    {D : M.Sq ι} (h : D.IsHermitian) :
    M.pollen V (fun _ => false) D =
      V.v (MatrixVolume.actual M.a (M.strip D)) :=
  (MatrixVolume.MixedTheorem.result l).single ((M.herm_strip D).mpr h)

lemma pollen_empty [Fintype ι] [IsEmpty ι] (l : MatrixVolume.Laws M.A M.a V)
    (p : ι → Bool) (D : M.Sq ι) : M.pollen V p D = 1 := by
  rw [Subsingleton.elim p (fun _ => false),
    M.pollen_single l (M.pd_of_isEmpty D).hermitian, l.empty]

lemma pollen_det [Fintype ι] (l : MatrixVolume.Laws M.A M.a V)
    {p : ι → Bool} {D : M.Sq ι} (h : M.PD D) (hp : ∀ i, p i = true) :
    M.pollen V p D = M.det D := by
  have hu : Function.Bijective (Sum.elim Empty.elim (@id ι)) := by
    constructor
    · rintro (i|i)
      · exact i.elim
      rintro (j|j)
      · exact j.elim
      exact fun h => congrArg Sum.inr h
    · exact fun i => ⟨.inr i, rfl⟩
  rw [M.pollen_remove l _ _ h.hermitian hu hp h, M.pollen_empty l, mul_one]
  rfl

lemma pollen_twin (l : MatrixVolume.Laws M.A M.a V)
    {D : M.Sq Unit} (h : D.IsHermitian) :
    M.pollen V (fun _ => false) D = max (1 + M.a * (M.tr D - 1)) 0 := by
  rw [M.pollen_single l h]
  let : DecidableEq Unit := fun _ _ => Classical.propDecidable _
  have hbase : MatrixVolume.Herm M.A (MatrixVolume.base M.a Unit) := by
    convert (MatrixVolume.Herm.one (A := M.A) (ι := Unit)).smul (1 / M.a)
    exact Matrix.ext fun i j => by
      cases i; cases j; simp [MatrixVolume.base, MatrixVolume.diagVal]
  rw [MatrixVolume.actual, l.volume_twin (hbase.add (((M.herm_strip D).mpr h).sub .one))]
  congr 1
  rw [MatrixVolume.width, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq,
    MatrixVolume.theta_add, MatrixVolume.theta_sub, MatrixVolume.theta_one M.n_pos,
    MatrixVolume.base, diagonal_apply_eq, mul_add, MatrixVolume.width_diag M.n_pos M.a_pos.ne',
    M.tr_apply, trace, Fintype.sum_unique]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
