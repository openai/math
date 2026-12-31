module

public import OAI.NumberTheory.Langlands.HasRank.Spanning
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Ink
public import OAI.NumberTheory.Langlands.AG.EQC.Exterior
public import OAI.NumberTheory.Langlands.ExteriorBasis
public import OAI.NumberTheory.Langlands.LatticeModifications.RelPic

/-!
# Charge comparator ink
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse
open AG _root_.CategoryTheory Module
open scoped TensorProduct

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
    {A : CommAlgCat.{0} k}

namespace Stamp

def coeval (L M : ELine G) (f : L.sheaf ⟶ M.sheaf) :
    EQC.unit G ⟶ (L.dual.mul M).sheaf :=
  L.evalIso.inv ≫ EQC.tensorHom (𝟙 _) f

def ofHom (L M : ELine G) (f : L.sheaf ⟶ M.sheaf) : Ink G where
  line := L.dual.mul M
  sec := QC.Sec.ofHom (coeval L M f).hom
  inv := fun A _ _ _ h => ((coeval L M f).app_act h (1:A)).symm

def homFrame (L M : ELine G) (f : L.sheaf ⟶ M.sheaf) (x : X A)
    (e : L.val.Frame x) (d : M.val.Frame x) :
    (ofHom L M f).line.val.Frame x := e.dual.mul d

lemma coeff_hom (L M : ELine G) (f : L.sheaf ⟶ M.sheaf) (x : X A)
    (e : L.val.Frame x) (d : M.val.Frame x) :
    (homFrame L M f x e d).coeff ((ofHom L M f).sec.eval x) =
      d.coeff (f.hom.app x e.vec) := by
  change (e.dual.mul d).coeff
      ((QC.tensorHom (𝟙 _) f.hom).app x (L.val.evalIso.inv.app x (1 : A))) = _
  have h : L.val.evalIso.inv.app x (1 : A) = (e.dual.mul e).vec := by
    rw [← QC.Line.eval_vec e]; exact QC.inv_hom_app L.val.evalIso ..
  rw [h,QC.Line.Frame.vec_mul]
  exact (e.dual.coeff_mul d e.dual.vec (f.hom.app x e.vec)).trans (by rw [e.dual.coeff_vec,one_mul])

variable {E F : EQC G} (f : E ⟶ F) {r : ℕ}
    (hE : E.val.HasRank r) (hF : F.val.HasRank r)

def det : Ink G := ofHom (E.det hE) (F.det hF) (f.exterior r)

def detFrame (x : X A)
    (b : Basis (Fin r) A (E.val.obj x)) (d : Basis (Fin r) A (F.val.obj x)) :
    (det f hE hF).line.val.Frame x :=
  homFrame _ _ _ _ ⟨Exterior.volume b⟩ ⟨Exterior.volume d⟩

lemma coeff_det (x : X A)
    (b : Basis (Fin r) A (E.val.obj x)) (d : Basis (Fin r) A (F.val.obj x)) :
    (detFrame f hE hF x b d).coeff ((det f hE hF).sec.eval x) =
      (LinearMap.toMatrix b d (f.hom.appL x)).det := by
  refine (coeff_hom ..).trans ?_
  change Exterior.volume d (exteriorPower.map r (f.hom.appL x)
    ((Exterior.volume b).symm 1)) = _
  rw [Exterior.volume_symm,one_smul,exteriorPower.map_apply_ιMulti,Exterior.volume_ιMulti]
  rw [d.det_apply]
  congr 1; ext; rw [LinearMap.toMatrix_apply]; rfl

lemma live_det (x : X A) (ha : IsField A) :
    (det f hE hF).live x ↔ Function.Surjective (f.hom.app x) := by
  let := ha.toField
  obtain ⟨b⟩ : Nonempty (Basis (Fin r) A (E.val.obj x)) :=
    HasRank.local_basis (by simpa using hE x)
  obtain ⟨d⟩ : Nonempty (Basis (Fin r) A (F.val.obj x)) :=
    HasRank.local_basis (by simpa using hF x)
  rw [Ink.live_iff _ _ (detFrame f hE hF x b d),coeff_det,← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  have e (v) : (LinearMap.toMatrix b d (f.hom.appL x)).mulVec (b.equivFun v) =
      d.equivFun (f.hom.app x v) := LinearMap.toMatrix_mulVec_repr ..
  constructor
  · intro h v
    obtain ⟨u,hu⟩ := h (d.equivFun v)
    obtain ⟨w,rfl⟩ := b.equivFun.surjective u
    exact ⟨w,d.equivFun.injective ((e _).symm.trans hu)⟩
  · intro h u
    obtain ⟨v,rfl⟩ := d.equivFun.surjective u
    obtain ⟨w,rfl⟩ := h v
    exact ⟨_,e w⟩

end Stamp

namespace Comparator
open GhostSystem.Lat

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [PerfectLocal p X] [PerfectLocal p G.arr]
    {n : ℕ} {s : GhostSystem p G n}
    {L L' M M' : s.Lat} {r : ℕ}
    (src : L.Down r L') (tgt : M.Down r M')
    (h : L ≤ M) (h' : L' ≤ M')

def stamp : Ink G :=
  Stamp.det (cmp src.le tgt.le h h') src.hasRank tgt.hasRank

lemma class_stamp [RelPicAPI p k] :
    (1 : ℚ) ⊗ₜ[ℤ] (stamp src tgt h h').line.cls = M.relPic M' - L.relPic L' := by
  rw [sub_eq_neg_add,src.relPic,tgt.relPic,← TensorProduct.tmul_neg,← TensorProduct.tmul_add]
  rfl

variable [PerfectRing A p] (x : X A)

lemma surj_iff :
    Function.Surjective ((cmp src.le tgt.le h h').hom.app x) ↔
    (M.atPt x).sub = (L.atPt x).sub ⊔ (M'.atPt x).sub := by
  constructor
  · intro sur
    refine le_antisymm ?_ (sup_le (h _) (tgt.le _))
    intro v hv
    let w : (M.atPt x).sub := ⟨v,hv⟩
    obtain ⟨u,hu⟩ := sur (M.proj M' tgt.le x w)
    obtain ⟨t,rfl⟩ := L.surj_proj L' src.le x u
    rw [cmp_proj,← sub_eq_zero,← map_sub,tgt.proj_eq_zero] at hu
    exact Submodule.mem_sup.mpr
      ⟨_,t.2,_ , Submodule.neg_mem _ hu, by simp [w]⟩
  · intro he u
    obtain ⟨w,rfl⟩ := M.surj_proj M' tgt.le x u
    obtain ⟨t,ht,v,hv,e⟩ := Submodule.mem_sup.mp (he.le w.property)
    refine ⟨L.proj L' src.le x ⟨t,ht⟩,?_⟩
    rw [cmp_proj,eq_comm,← sub_eq_zero,← map_sub,tgt.proj_eq_zero]
    change w.val - t ∈ _
    simpa only [← e,add_sub_cancel_left]

lemma live_iff (ha : IsField A) :
    (stamp src tgt h h').live x ↔
    (M.atPt x).sub = (L.atPt x).sub ⊔ (M'.atPt x).sub :=
  (Stamp.live_det _ _ _ x ha).trans (surj_iff src tgt h h' x)

def coords (b : Basis (Fin r) A ((L.quot L' src.le).val.obj x)) :
    StepCoords r (L.atPt x) (L'.atPt x) where
  map := b.equivFun.toLinearMap.comp (L.proj L' src.le x)
  surj := b.equivFun.surjective.comp (L.surj_proj _ _ _)
  ker _ := by simp [src.proj_eq_zero]

lemma bill [IsLocalRing A] {v : A → ℝ} (hv : Cost v)
    (hl : (stamp src tgt h h').live x) :
    Nonempty (Bill r (h x) (L'.atPt x) (M'.atPt x) v ((stamp src tgt h h').fee x v)) := by
  let u := cmp src.le tgt.le h h'
  obtain ⟨b⟩ : Nonempty (Basis (Fin r) A ((L.quot L' src.le).val.obj x)) :=
    HasRank.local_basis (by simpa using src.hasRank x)
  obtain ⟨d⟩ : Nonempty (Basis (Fin r) A ((M.quot M' tgt.le).val.obj x)) :=
    HasRank.local_basis (by simpa using tgt.hasRank x)
  let z := Stamp.det u src.hasRank tgt.hasRank
  let e := Stamp.detFrame u src.hasRank tgt.hasRank x b d
  refine ⟨⟨coords src x b,coords tgt x d,LinearMap.toMatrix b d (u.hom.appL x),
    fun a => ?_,?_,?_⟩⟩
  · refine Eq.trans (congrArg d.equivFun (cmp_proj src.le tgt.le h h' x a).symm) ?_
    exact (LinearMap.toMatrix_mulVec_repr b d (u.hom.appL x) _).symm
  · rw [← Stamp.coeff_det u src.hasRank tgt.hasRank]
    exact (z.live_iff x e).mp hl
  · rw [← Stamp.coeff_det u src.hasRank tgt.hasRank]
    exact (z.fee_eq x hv e).symm

end Comparator
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse
