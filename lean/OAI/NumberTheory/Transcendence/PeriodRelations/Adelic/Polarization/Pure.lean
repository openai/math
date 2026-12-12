module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.ArchTate

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Graphs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Graph
public import OAI.NumberTheory.Transcendence.Groups.RSys.PureMHS
public import OAI.NumberTheory.Transcendence.Groups.RSys.Mixed
public import OAI.NumberTheory.Transcendence.Groups.RSys.Weights
public import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization
public import OAI.NumberTheory.Transcendence.Groups.RSys.Tate

/-!
# Pure polarizations to Lag
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization

open Groups Matrix
open scoped ComplexOrder

open RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*} {h : HT → I}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n} {Y : RSys K I m} {t : RSys K I Unit}
variable {w : ℤ}

lemma symmetry (hx : X.IsMHS h) (hp : X.PureWeight h w) (ht : t.TateAction h)
    {B} (hB : X.IsPolarization (h weilParam) (t.linePow (-w)) B) :
    Bᵀ = (-1 : ℂ)^w • B := by
  let C := X.T (h weilParam)
  have sq : C.val * C.val = (-1 : ℂ)^w • 1 := by
    have e : X.T (h (weilParam * weilParam)) = C * C :=
      map_mul (Groups.Exhausts.hom hx.exhausts) weilParam weilParam
    have wm : weilParam * weilParam = (-1,-1) := by ext <;> simp [weilParam]
    rw [← Units.val_mul, ← e, wm, hp, gl_smul_val, Units.val_zpow_eq_zpow_val]
    rfl
  have comm := hB.isHom.comm (h weilParam)
  rw [lineTwist_T, dual_T, linePow_T, ht.weil, _root_.one_zpow, map_one, one_smul,
    glDual_val] at comm
  have herm : (B * C.val)ᴴ = B * C.val := hB.posDef.isHermitian
  have real : C.valᴴ = C.valᵀ :=
    congrArg (fun c : GL n ℂ => c.valᵀ) (hp.twist_weil hx)
  rw [conjTranspose_mul, real, hB.isHom.rat.conjTranspose_eq] at herm
  have e : (-1 : ℂ)^w • Bᵀ = B := by
    rw [← Matrix.one_mul (Bᵀ), ← Matrix.smul_mul, ← transpose_one (n := n),
      ← transpose_smul, ← sq, transpose_mul, Matrix.mul_assoc, herm,
      comm, ← Matrix.mul_assoc, ← transpose_mul, Units.inv_mul, transpose_one, Matrix.one_mul]
  simpa only [transpose_smul, transpose_transpose] using congrArg transpose e.symm

structure Dyed (X : RSys K I n) (h : HT → I) (t : RSys K I Unit) (w : ℤ) (L : Lag n)
    : Prop extends Paint w (X.W h (w - 1)) (X.W h w) (X.T ∘ h) L where
  fixed (i) : glSub (dup (X.T i) ((gl1 (t.T i)) ^ (-w))) L = L

lemma dyed_quot {f} (hf : X.IsHom Y f) (hs : Function.Surjective f.mulVec)
    (hk : f.mulVecLin.ker = X.W h (w - 1)) (hw : X.W h w = ⊤)
    (hy : Y.IsMHS h) (hp : Y.PureWeight h w) (ht : t.TateAction h)
    (pol : Y.Polarizable (h weilParam) (t.linePow (-w))) :
    ∃ L, Dyed X h t w L := by
  obtain ⟨B,hB⟩ := pol
  let D := fᵀ * B * f
  have hd : X.IsHom (X.dual.tateTwist t (-w)) D :=
    ((hf.dual.lineTwist _).comp hB.isHom).comp hf
  have fix (i) : glSub (dup (X.T i) ((gl1 (t.T i)) ^ (-w))) (matGraph D) = matGraph D := by
    apply glSub_matGraph_iff.mpr
    have := hd.comm i
    rwa [tateTwist_T, dual_T] at this
  have ds : Dᵀ = (-1 : ℂ)^w • D := by
    unfold D
    rw [transpose_mul, transpose_mul, transpose_transpose, symmetry hy hp ht hB,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have sym (x y) : D *ᵥ x ⬝ᵥ y = (-1 : ℂ)^w * (D *ᵥ y ⬝ᵥ x) := by
    rw [dotProduct_comm, ← transpose_mulVec_dotProduct, ds,
      smul_mulVec, smul_dotProduct, smul_eq_mul]
  have rad (x) (hx : f *ᵥ x = 0) : D *ᵥ x = 0 := by
    rw [show D = _ from rfl, ← mulVec_mulVec, hx, mulVec_zero]
  have cnj {u v : Type} [Fintype u] {M : Matrix v u ℂ}
      (hr : IsRationalPoint ℚ M) (x) : star (M *ᵥ x) = M *ᵥ star x := by
    have e := twist_matrix_mulVec Complex.conjAe.toRingEquiv M x
    rw [hr _ (Fixes.rat _)] at e
    exact e
  refine ⟨matGraph D, {
    defined := definedOver_matGraph_iff.mpr hd.rat
    fixed := fix
    stable := ?_
    sym := ?_
    bound := ?_
    back := ?_
    lift := ?_
    pos := ?_
  }⟩
  · intro _ _ _ _ hx hy
    rw [← elim_mem_matGraph.mp hx, ← elim_mem_matGraph.mp hy]
    exact sym ..
  · rw [hw]
    exact fun _ ↦ trivial
  · rw [← hk]
    intro x hx
    exact elim_mem_matGraph.mpr (rad x hx)
  · rw [← hk, dotPerp_ker]
    rintro _ ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := mulVec_surjective_iff_isUnit.mpr hB.isUnit y
    obtain ⟨x,rfl⟩ := hs z
    exact ⟨x, elim_mem_matGraph.mpr (by rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec])⟩
  · intro z
    have := fix (h z)
    rw [ht, _root_.zpow_neg, _root_.inv_zpow, inv_inv] at this
    exact this
  · intro x ξ hx nne
    obtain rfl := elim_mem_matGraph.mp hx
    have nx : f *ᵥ x ≠ 0 := by
      intro no
      apply nne
      rw [rad x no]
      exact Submodule.zero_mem _
    rw [Function.comp_apply, cnj hd.rat, ← sym]
    unfold D
    rw [← mulVec_mulVec, mulVec_mulVec (M := f), hf.comm, ← mulVec_mulVec (N := B),
      transpose_mulVec_dotProduct, ← cnj hf.rat, dotProduct_comm,
      ← mulVec_mulVec (N := f)]
    exact hB.pos nx

lemma exists_dyed (hX : X.GoodWeights h) (ht : t.TateAction h) (w : ℤ)
    (pol : ∀ (u : FI) (Y : RSys K I u), Y.Subquotient X → Y.PureWeight h w →
      Y.Polarizable (h weilParam) (t.linePow (-w))) :
    ∃ L, Dyed X h t w L := by
  obtain ⟨u,U,i,hi,hii,hr,hU,hw⟩ := hX.weights.exists_sub w
  obtain ⟨a,Y,f,hf,hs,hk,_,hp⟩ := hU.exists_pure_quot hw
  have sy : Y.Subquotient X := ⟨u,U,i,f,hi,hii,hf,hs⟩
  obtain ⟨L,lag⟩ := dyed_quot hf hs hk hw (hX.subquotient sy).mhs hp ht (pol _ Y sy hp)
  have E (v : ℤ) (hv : v ≤ w) : (U.W h v).map i.mulVecLin = X.W h v := by
    rw [← hi.comap_W_of_mono hU.exhausts hii]
    exact Submodule.map_comap_eq_self (hr.symm ▸ X.mono_W h hv)
  exact ⟨push i L, {
    toPaint := lag.toPaint.send hi.rat (E _ (by omega)) (E _ le_rfl) (fun _ ↦ hi.comm _)
    fixed j := by rw [dup_push (hi.comm j), lag.fixed]
  }⟩

lemma Dyed.descend {E : IntermediateField ℚ ℂ} {J : Type*} {r : Gen E J → I}
    {A : RSys E J n} {s : RSys E J Unit}
    {L : Lag n} (d : Dyed X h t w L)
    (hx : Reads r X A) (ht : Reads r t s) :
    DefinedOver E (SetLike.coe (glSub (dup A.P (gl1 s.P ^ (-w))) L)) := by
  have hs : (A.sum (A.dual.tateTwist s (-w))).IsSub L := by
    refine isSub_iff_gen.mpr ⟨d.defined, fun i ↦ ?_⟩
    rw [matStable_iff_glSub, ← (hx.sum (hx.dual.tateTwist ht _)).read, sum_T,
      tateTwist_T, dual_T]
    exact d.fixed _
  have := hs.defined_dR
  rw [dRSub, sum_P, tateTwist_P, dual_P] at this
  exact this

/-! ### Validity at Archimedean realizations -/

abbrev Sky (n : Type) [DecidableEq n] [Fintype n] := RSys ⊤ HT n

def lamp (w : ℤ) : ℂˣ := tatePeriodUnit ^ (-w)

def prism (w : ℤ) (A : Sky n) : Lag n ≃o Lag n :=
  glSub (dup A.P (lamp w))

/-- Lag in de Rham valid at an archimedean system. -/
def Valid (w : ℤ) (A : Sky n) (D : Lag n) : Prop :=
  Paint w (A.W id (w - 1)) (A.W id w) A.T ((prism w A).symm D)

variable {A : Sky n} {B : Sky m} {D : Lag n}

lemma valid_prism {L : Lag n} :
    Valid w A (prism w A L) ↔ Paint w (A.W id (w - 1)) (A.W id w) A.T L := by
  rw [Valid, OrderIso.symm_apply_apply]

lemma Valid.paint (v : Valid w A D) :
    Paint w (A.W id (w - 1)) (A.W id w) A.T ((prism w A).symm D) := v

lemma Valid.view_eq (v : Valid w A D) :
    view D = glSub A.P (A.W id w) := by
  rw [← v.paint.full, ← view_dup (a := lamp w)]
  exact congrArg view ((prism w A).apply_symm_apply D).symm

lemma Valid.send {f} (v : Valid w A D)
    (hf : A.IsHom B f) (epi : Function.Surjective f.mulVec) (hx : A.Exhausts id) :
    Valid w B (push (A.dR B f) D) := by
  obtain ⟨L,rfl⟩ := (prism w A).surjective D
  have paint := valid_prism.mp v
  have e : prism w B (push f L) = push (A.dR B f) (prism w A L) :=
    dup_push (dR_comm ..) _ L
  rw [← e, valid_prism]
  exact paint.send hf.rat (hf.map_W_of_epi hx epi _) (hf.map_W_of_epi hx epi _) hf.comm

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization
