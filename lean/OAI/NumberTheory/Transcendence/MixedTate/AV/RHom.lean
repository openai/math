module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.RDR
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-! Morphisms and realizations. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.OneMotive

open CategoryTheory Matrix Groups AGp
open scoped TensorProduct

/-- Morphism of 1-motives. -/
structure Hom {k : Type} [Field k] (M N : OneMotive k) where
  y : M.Y →+ N.Y
  g : M.G ⟶ N.G
  comm (x : M.Y) : g.pt _ (M.u x) = N.u (y x)

variable {M N : OneMotive qbar}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

namespace Hom

def id (M : OneMotive qbar) : M.Hom M where
  y := .id _
  g := 𝟙 _
  comm _ := rfl

variable (a : M.Hom N)

def Compatible : Prop :=
  M.semi.i ≫ a.g ≫ N.semi.p = 0

lemma compatible_id : (id M).Compatible := by
  simp [Compatible, id, M.semi.seq.zero]

lemma Compatible.p {a : M.Hom N} (h : a.Compatible) {v : M.G.Lie qbarPt}
    (hv : M.semi.p.d qbarPt v = 0) :
    N.semi.p.d qbarPt (a.g.d qbarPt v) = 0 := by
  obtain ⟨t,rfl⟩ := (M.semi.seq.exact_d _ _).mp hv
  simpa using congrArg (fun f => (AGp.Hom.d f qbarPt) t) h

variable [ExpTheory]

def lattice : M.Lattice →ₗ[ℤ] N.Lattice where
  toFun x := ⟨a.g.d qbarPt x.log, a.y x.u, by rw [← pt_exp, x.exp_log, pt_ratMap, comm]⟩
  map_add' _ _ := Lambda.ext (by simp) (by simp)
  map_smul' n x := Lambda.ext (by simp) (map_zsmul a.y n x.u)

@[simp] lemma log_lattice (x : M.Lattice) : (a.lattice x).log = a.g.d qbarPt x.log := rfl

@[simp] lemma u_lattice (x : M.Lattice) : (a.lattice x).u = a.y x.u := rfl

@[simp] lemma lattice_id (x : M.Lattice) : (id M).lattice x = x :=
  Lambda.ext (by simp [id]) rfl

def betti : M.Betti →ₗ[ℚ] N.Betti := a.lattice.baseChange ℚ

@[simp] lemma betti_tmul (q : ℚ) (x : M.Lattice) : a.betti (q ⊗ₜ x) = q ⊗ₜ a.lattice x := by
  rw [betti, LinearMap.baseChange_tmul]

lemma betti_id : (id M).betti = LinearMap.id := by
  ext x
  simp

variable (f : M.Frame n) (e : N.Frame m)

def matrix : Matrix m n ℂ :=
  (LinearMap.toMatrix' (e.B.toLinearMap ∘ₗ a.betti ∘ₗ f.B.symm.toLinearMap)).map Rat.cast

omit [DecidableEq m] [Fintype m] in
lemma rat_matrix : IsRationalPoint ℚ (a.matrix f e) := by
  intro σ _
  ext i j
  change σ (a.matrix f e i j) = _
  simp [matrix]

omit [DecidableEq m] [Fintype m] in
@[simp] lemma matrix_id (e : M.Frame m) :
    (id M).matrix f e = f.change e := by
  rw [matrix, betti_id, LinearMap.id_comp]
  rfl

omit [DecidableEq m] [Fintype m] in
@[simp] lemma matrix_vec (x : M.Lattice) :
    a.matrix f e *ᵥ f.vec x = e.vec (a.lattice x) := by
  ext i
  let p := LinearMap.toMatrix' (e.B.toLinearMap ∘ₗ a.betti ∘ₗ f.B.symm.toLinearMap)
  apply ((Rat.castHom ℂ).map_mulVec p (f.B (1 ⊗ₜ x)) i).symm.trans
  simp [p, Frame.vec_apply]

lemma period_matrix (v : n → ℂ) :
    e.period (a.matrix f e *ᵥ v) = a.g.d qbarPt (f.period v) := by
  induction v using f.vec_isBaseChange.inductionOn with
  | tmul => simp
  | smul => simp only [mulVec_smul, map_smul, *]
  | add => simp only [mulVec_add, map_add, *]

lemma mhs_matrix (ha : a.Compatible) : f.mhs.IsHom e.mhs (a.matrix f e) where
  rat := a.rat_matrix f e
  map_W w := by
    change (f.W w).map _ ≤ e.W w
    unfold Frame.W
    split_ifs
    · exact le_top
    · rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_,⟨x,(hx : x.u = 0),rfl⟩,rfl⟩
      exact ⟨a.lattice x, by simp [hx], (matrix_vec ..).symm⟩
    · rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_,⟨x,⟨hx,hv⟩,rfl⟩,rfl⟩
      exact ⟨a.lattice x, ⟨by simp [hx], ha.p hv⟩, (matrix_vec ..).symm⟩
    · rw [Submodule.map_bot]
  map_F p := by
    change (f.F p).map _ ≤ e.F p
    unfold Frame.F
    split_ifs
    · exact le_top
    · rintro _ ⟨x,hx,rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, period_matrix, LinearMap.mem_ker.mp hx, map_zero]
    · rw [Submodule.map_bot]

variable {f e} {X : HSys n} {Y : HSys m}

lemma dR_matrix (hf : f.Model X) (he : e.Model Y) {d : f.E.total ⟶ e.E.total}
    (hp : d ≫ e.E.p = f.E.p ≫ a.g)
    (hu : ∀ y : M.Y, d.pt _ (f.E.u y) = e.E.u (a.y y)) (v : n → ℂ) :
    e.dr (X.dR Y (a.matrix f e) *ᵥ v) = d.d qbarPt (f.dr v) := by
  obtain ⟨w,rfl⟩ := msurj_gl X.P v
  rw [mulVec_mulVec, X.dR_comm, ← mulVec_mulVec]
  induction w using f.vec_isBaseChange.inductionOn with
  | tmul x =>
    rw [matrix_vec, hf.lift, he.lift]
    symm
    apply VecExt.eq_lift
    · simpa using congrArg (fun p => (AGp.Hom.d p qbarPt) (f.E.lift qbarPt x)) hp
    · rw [← pt_exp, VecExt.exp_lift, pt_ratMap, hu, u_lattice]
  | smul => simp only [mulVec_smul, map_smul, *]
  | add => simp only [mulVec_add, map_add, *]

lemma isHom_of_lift [DeligneForOne] (ha : a.Compatible)
    (hf : f.Model X) (he : e.Model Y) {d : f.E.total ⟶ e.E.total}
    (hp : d ≫ e.E.p = f.E.p ≫ a.g)
    (hu : ∀ y : M.Y, d.pt _ (f.E.u y) = e.E.u (a.y y)) :
    X.IsHom Y (a.matrix f e) where
  rat := rat_matrix _ _ _
  rat_dR := Frame.rat_of_dr _ (a.dR_matrix hf he hp hu)
  comm t := by
    rw [hf.action, he.action]
    exact DeligneForOne.comm (a.mhs_matrix _ _ ha) t

end Hom

variable [DeligneForOne] [ExpTheory]

lemma Frame.Model.isHom_change_direct {f : M.Frame n} {X : HSys n} (h : f.Model X)
    {e : M.Frame m} {Y : HSys m} (h' : e.Model Y) :
    X.IsHom Y (f.change e) := by
  rw [← Hom.matrix_id]
  obtain ⟨d,hp,hu⟩ := (f.univ e.E).exists
  exact Hom.isHom_of_lift _ Hom.compatible_id h h'
    (by simpa [Hom.id] using hp) hu

lemma realizationGood_direct [UVETheory] (M : OneMotive qbar) : M.RealizationGood where
  exists_frame _ _ hn := frame_nonempty hn
  complete b _ h := h.exists_basis b
  model f := f.existsUnique_model
  mhs := Frame.Model.mhs_spec
  iso := Frame.Model.isHom_change_direct

end OAI.NumberTheory.Transcendence.OneMotive
