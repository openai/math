module

public import OAI.Yamabe.Manifolds.Density.FrameEvaluation

namespace OAI

/-! Frames for density evaluation. -/

@[expose] public section
noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Yamabe.Manifolds

namespace Density

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n m : ℕ}
  (e : (Fin n → ℝ) →L[ℝ] E) (f : (Fin m → ℝ) →L[ℝ] F)

lemma col_comp (p : E →L[ℝ] F) : col (p.comp e) = p ∘ col e := rfl

lemma piRing_apply : ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := E) (Fin n) e = col e := rfl

lemma col_injective : Injective (col (n := n) (E := E)) :=
  (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := E) (Fin n)).injective

def ofCol (v : Fin n → E) : (Fin n → ℝ) →L[ℝ] E :=
    (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := E) (Fin n)).symm v

@[simp] lemma col_ofCol (v : Fin n → E) : col (ofCol v) = v :=
  (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := E) (Fin n)).apply_symm_apply v

@[simp] lemma ofCol_col : ofCol (col e) = e :=
  (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := E) (Fin n)).symm_apply_apply e

lemma apply_eq_sum (x : Fin n → ℝ) : e x = ∑ i, x i • col e i := by
  conv_lhs => rw [←(Pi.basisFun ℝ (Fin n)).sum_equivFun x]
  simp [col]

def frameEquiv (he : Bijective e) : (Fin n → ℝ) ≃L[ℝ] E :=
  (LinearEquiv.ofBijective e.toLinearMap he).toContinuousLinearEquiv

@[simp] lemma frameEquiv_toCLM (he : Bijective e) :
    (frameEquiv e he).toContinuousLinearMap = e := rfl

def frameBasis (he : Bijective e) : Module.Basis (Fin n) ℝ E :=
  (Pi.basisFun ℝ _).map (frameEquiv e he).toLinearEquiv

lemma frameBasis_coe (he : Bijective e) : (frameBasis e he : Fin n → E) = col e := by
  funext i
  rw [frameBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  rfl

lemma ofCol_basis_eq (b : Module.Basis (Fin n) ℝ E) :
    ofCol b = b.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  apply col_injective
  rw [col_ofCol]
  funext i
  change b i = b.equivFun.symm (Pi.single i 1)
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  ext j
  rw [Module.Basis.equivFun_self, Pi.single_apply]
  simp only [eq_comm]

lemma ofCol_basis_bijective (b : Module.Basis (Fin n) ℝ E) : Bijective (ofCol b) := by
  rw [ofCol_basis_eq]; exact b.equivFun.symm.bijective

lemma factor (he : Bijective e) (e' : (Fin n → ℝ) →L[ℝ] E) :
    ∃ A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), e' = e.comp A := by
  refine ⟨(frameEquiv e he).symm.toContinuousLinearMap.comp e', ?_⟩
  exact ContinuousLinearMap.ext fun x => ((frameEquiv e he).apply_symm_apply _).symm

lemma det_ne_zero_iff [FiniteDimensional ℝ E] (A : E →L[ℝ] E) :
    A.det ≠ 0 ↔ Bijective A := by
  change A.toLinearMap.det ≠ 0 ↔ Bijective A.toLinearMap
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot,
    Bijective, ←LinearMap.injective_iff_surjective, and_self]

lemma factor_det (he : Bijective e) {e' : (Fin n → ℝ) →L[ℝ] E} (he' : Bijective e') :
    ∃ A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), A.det ≠ 0 ∧ e' = e.comp A := by
  obtain ⟨A, rfl⟩ := factor e he e'
  exact ⟨A, (det_ne_zero_iff A).mpr (Bijective.of_comp_left he' he.injective), rfl⟩

/-- Split coordinates at `n`. -/
def splitAppend (n m : ℕ) : (Fin (n + m) → ℝ) ≃L[ℝ] (Fin n → ℝ) × (Fin m → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toEquiv := (Fin.appendEquiv n m).symm
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

lemma splitAppend_apply (x) :
    splitAppend n m x = (fun i => x (Fin.castAdd m i), fun i => x (Fin.natAdd n i)) := rfl

lemma splitAppend_symm_apply (x) :
    (splitAppend n m).symm x = Fin.append x.1 x.2 := rfl

/-- Head and tail. -/
def splitCons (n : ℕ) : (Fin (n + 1) → ℝ) ≃L[ℝ] ℝ × (Fin n → ℝ) :=
  (Fin.consEquivL ℝ (fun _ => ℝ)).symm

lemma splitCons_apply (x) : splitCons n x = (x 0, fun i => x i.succ) := rfl

lemma splitCons_symm_apply (x) :
    (splitCons n).symm x = Fin.cons x.1 x.2 := rfl

/-- In dimension 1. -/
def realEquiv : (Fin 1 → ℝ) ≃L[ℝ] ℝ := .funUnique _ _ _

lemma realEquiv_apply (x) : realEquiv x = x 0 := rfl
def realFrame := realEquiv.toContinuousLinearMap

lemma realFrame_bijective : Bijective realFrame := realEquiv.bijective

lemma col_realFrame (i) : col realFrame i = 1 := by
  rw [Subsingleton.elim i 0]
  change (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0 = 1
  rw [Pi.single_eq_same]

/-- Appending frames. -/
def append : (Fin (n + m) → ℝ) →L[ℝ] E × F :=
  (e.prodMap f).comp (splitAppend n m).toContinuousLinearMap

lemma append_apply (x) :
    append e f x = (e (fun i => x (Fin.castAdd m i)), f (fun i => x (Fin.natAdd n i))) := rfl

lemma append_bijective (he : Bijective e) (hf : Bijective f) : Bijective (append e f) :=
  (he.prodMap hf).comp (splitAppend n m).bijective

lemma col_append_castAdd (i : Fin n) :
    col (append e f) (i.castAdd m) = (col e i, 0) := by
  rw [col, append_apply, col]
  rw [←map_zero f]
  refine Prod.ext (congrArg e ?_) (congrArg f ?_)
  · ext; simp [Pi.single_apply]
  · ext; simp [Pi.single_apply, Fin.ext_iff]; omega

lemma col_append_natAdd (i : Fin m) :
    col (append e f) (i.natAdd n) = (0, col f i) := by
  rw [col, append_apply, col]
  rw [←map_zero e]
  refine Prod.ext (congrArg e ?_) (congrArg f ?_)
  · ext; simp [Pi.single_apply, Fin.ext_iff]; omega
  · ext; simp [Pi.single_apply]

lemma col_append :
    col (append e f) = Fin.append (fun i => (col e i, 0)) (fun i => (0, col f i)) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro; rw [col_append_castAdd, Fin.append_left]
  · intro; rw [col_append_natAdd, Fin.append_right]

/-- Cons 1. -/
def cons : (Fin (n + 1) → ℝ) →L[ℝ] ℝ × E :=
  ((ContinuousLinearMap.id ℝ ℝ).prodMap e).comp (splitCons n).toContinuousLinearMap

lemma cons_apply (x) : cons e x = (x 0, e (fun i => x i.succ)) := rfl

lemma cons_bijective (he : Bijective e) : Bijective (cons e) :=
  (bijective_id.prodMap he).comp (splitCons n).bijective

lemma col_cons_zero : col (cons e) 0 = (1, 0) := by
  rw [col, cons_apply, Pi.single_eq_same, ←map_zero e]
  refine Prod.ext rfl (congrArg e ?_); ext; simp

lemma col_cons_succ (i : Fin n) : col (cons e) i.succ = (0, col e i) := by
  rw [col, cons_apply, col]
  refine Prod.ext ?_ (congrArg e ?_)
  · simp
  · ext; simp [Pi.single_apply]

lemma col_cons : col (cons e) = Fin.cons (1, 0) (fun i => (0, col e i)) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rw [col_cons_zero, Fin.cons_zero]
  · intro; rw [col_cons_succ, Fin.cons_succ]

def castFrame (h : n = m) (e : (Fin n → ℝ) →L[ℝ] E) : (Fin m → ℝ) →L[ℝ] E := h ▸ e

lemma castFrame_apply (h : n = m) (x) :
    castFrame h e x = e (x ∘ Fin.cast h) := by cases h; rfl

lemma col_castFrame (h : n = m) :
    col (castFrame h e) = col e ∘ Fin.cast h.symm := by cases h; rfl

lemma cons_eq_append :
    cons e = castFrame (Nat.add_comm 1 n) (append realFrame e) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [cons_apply, castFrame_apply, append_apply]
  refine Prod.ext rfl (congrArg e ?_)
  funext i
  refine congrArg x (Fin.ext ?_)
  exact Nat.add_comm _ _

end Density

end Yamabe.Manifolds

end

end

end OAI
