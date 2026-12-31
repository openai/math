module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.LocalSystem
public import OAI.NumberTheory.Langlands.AG.EQC

/-!
# Equivariant quotient QC cells L/M (reduced modulo p)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt LatticeModifications.Lat

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p] {X Y : Space k}
    {G : GD X} {H : GD Y} {s : GhostSystem p G n}
    {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (L M : s.Lat)

lemma base_at {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) :
    (Move.base p n φ.hom.toRingHom).act (L.atPt x) = L.atPt y := by
  rw [Move.base_act, L.map,h]

lemma gauge_at {a : G.arr A} {x y : X A} (h : G.Edge a x y) :
    (Move.ofAut (MatUnit.aut (s.mat a))).act (L.atPt x) = L.atPt y := by
  rcases h with ⟨rfl,rfl⟩
  rw [Move.ofAut_act]
  exact L.act _

/-- Ambient transport. -/
def base {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) :
    (L.atPt x).sub →ₛₗ[WittVector.map (p := p) φ.hom.toRingHom] (L.atPt y).sub :=
  (Move.base ..).restrict (L.base_at φ h).le

lemma base_val {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) (v) (i) :
    (L.base φ h v).val i = Ghost.map φ.hom.toRingHom (v.val i) := rfl

/-- Ambient gauge. -/
def changeBasis {a : G.arr A} {x y : X A} (h : G.Edge a x y) (v : (L.atPt x).sub) :
    (L.atPt y).sub :=
  (Move.ofAut _).restrict (L.gauge_at h).le v

lemma changeBasis_val {a : G.arr A} {x y : X A} (h : G.Edge a x y) (v) :
    (L.changeBasis h v).val = MatUnit.aut (s.mat a) v.val :=
  Move.ofAut_vec (MatUnit.aut (s.mat a)) v.val

lemma changeBasis_comp {a b : G.arr A} {x y z : X A}
    (h : G.Edge a x y) (i : G.Edge b y z) (v) :
    L.changeBasis (h.comp i) v = L.changeBasis i (L.changeBasis h v) := by
  apply Subtype.ext
  rw [changeBasis_val,changeBasis_val,changeBasis_val,s.comp,map_mul]
  rfl

lemma base_changeBasis {x y : X A} {x' y' : X B} {a a'} (φ : A ⟶ B)
    (h : G.Edge a x y) (h' : G.Edge a' x' y')
    (hx : X.map φ x = x') (hy : X.map φ y = y') (e : G.arr.map φ a = a') (v) :
    L.base φ hy (L.changeBasis h v) = L.changeBasis h' (L.base φ hx v) := by
  apply Subtype.ext
  funext j
  rw [base_val,changeBasis_val,changeBasis_val,← e,s.map]
  exact congrFun (MatUnit.aut_map _ _ v.val).symm j

variable (h : M ≤ L)

def rawQuot (h : M ≤ L) : QC.OnPerfect p X where
  obj x := ModuleCat.of _ ((L.atPt x).Quot (M.atPt x))
  map φ e := (Move.base ..).quotMap (L.base_at φ e).le (M.base_at φ e).le
  isBC φ e := (Move.base ..).isBC_quotMap (h _) (L.base_at φ e) (M.base_at φ e)
  map_id {A} _ x m := by
    obtain ⟨m,rfl⟩ := (L.atPt x).surjective_quot (M.atPt x) m
    rw [Move.quotMap_quot]
    apply congrArg
    apply Subtype.ext
    funext i
    exact DFunLike.congr_fun (Ghost.map_id (p := p) (A := A)) (m.val i)
  map_map {A B C} _ _ _ {x y z} φ ψ _ _ m := by
    obtain ⟨m,rfl⟩ := (L.atPt x).surjective_quot (M.atPt x) m
    rw [Move.quotMap_quot,Move.quotMap_quot,Move.quotMap_quot]
    apply congrArg
    apply Subtype.ext
    funext i
    exact DFunLike.congr_fun
      (Ghost.map_comp (p := p) ψ.hom.toRingHom φ.hom.toRingHom).symm (m.val i)

variable [PerfectRing k p] [PerfectLocal p X]

/-- Nonequivariant quotient. -/
def cell : QC X :=
  (L.rawQuot M h).model.sheaf

def quotEquiv (x : X A) :
    (L.atPt x).Quot (M.atPt x) ≃ₗ[A] (L.cell M h).obj x :=
  (L.rawQuot M h).model.equiv _

/-- Projection, surjective. -/
def proj (x : X A) :
    (L.atPt x).sub →ₛₗ[WittVector.constantCoeff (p := p) (R := A)] (L.cell M h).obj x :=
  (L.quotEquiv M h x).toLinearMap.comp ((L.atPt x).quot (M.atPt x))

lemma proj_apply (x : X A) (v) :
    L.proj M h x v = L.quotEquiv M h x ((L.atPt x).quot (M.atPt x) v) := rfl

lemma surj_proj (x : X A) : Function.Surjective (L.proj M h x) :=
  (L.quotEquiv M h x).surjective.comp ((L.atPt x).surjective_quot (M.atPt x))

lemma map_proj {x : X A} {y : X B} (φ : A ⟶ B) (e : X.map φ x = y) (v : (L.atPt x).sub) :
    (L.cell M h).map φ e (L.proj M h x v) = L.proj M h y (L.base φ e v) :=
  ((L.rawQuot M h).model.naturality φ e ((L.atPt x).quot _ v)).symm.trans
    (congrArg (L.quotEquiv M h y) (Move.quotMap_quot _ (L.base_at φ e).le (M.base_at φ e).le _))

def gaugeQuot {x y : X A} {a} (e : G.Edge a x y) :
    (L.cell M h).obj x →ₗ[A] (L.cell M h).obj y :=
  (L.quotEquiv M h y).toLinearMap.comp
    (((Move.ofAut _).quotMap (L.gauge_at e).le (M.gauge_at e).le).comp
      (L.quotEquiv M h x).symm.toLinearMap)

lemma gaugeQuot_proj {x y : X A} {a} (e : G.Edge a x y) (v : (L.atPt x).sub) :
    L.gaugeQuot M h e (L.proj M h x v) = L.proj M h y (L.changeBasis e v) := by
  simp [proj_apply,gaugeQuot, Move.quotMap_quot, changeBasis]

def gaugeAction : EQC.OnPerfect p G (L.cell M h) where
  act := L.gaugeQuot M h
  bij {A _ x y a} e := (L.quotEquiv M h y).bijective.comp <|
    (IsBC.bijective_iff.mp ((Move.ofAut _).isBC_quotMap (h _) (L.gauge_at e)
      (M.gauge_at e))).comp (L.quotEquiv M h x).symm.bijective
  comp e i m := by
    obtain ⟨_,rfl⟩ := L.surj_proj M h _ m
    rw [gaugeQuot_proj,gaugeQuot_proj,gaugeQuot_proj,changeBasis_comp]
  map_act φ e e' hx hy ha m := by
    obtain ⟨_,rfl⟩ := L.surj_proj M h _ m
    rw [gaugeQuot_proj,map_proj,map_proj,gaugeQuot_proj,
      L.base_changeBasis φ e e' hx hy ha]

section
variable [PerfectLocal p G.arr]

/-- Quotient QC cell with equivariance. -/
@[instance_reducible] def quot : EQC G := (L.gaugeAction M h).extend

lemma quot_val : (L.quot M h).val = L.cell M h := rfl

lemma act_proj {x y : X A} {a} (e : G.Edge a x y) (v : (L.atPt x).sub) :
    (L.quot M h).act e (L.proj M h x v) = L.proj M h y (L.changeBasis e v) := by
  exact (DFunLike.congr_fun ((L.gaugeAction M h).extend_act e) _).trans
    (L.gaugeQuot_proj M h e v)
end

lemma proj_zero {x : X A} (v : (L.atPt x).sub) (hv : v.val ∈ (M.atPt x).sub) :
    L.proj M h x v = 0 := by
  have hx : (L.atPt x).quot (M.atPt x) v = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (change_mem_stepKernel hv)
  rw [proj_apply,hx,map_zero]

lemma exists_desc_point (x : X A) {P : Type} [AddCommGroup P] [Module A P]
    (f : (L.atPt x).sub →ₛₗ[WittVector.constantCoeff (p := p) (R := A)] P)
    (hf : ∀ v : (L.atPt x).sub, v.val ∈ (M.atPt x).sub → f v = 0) :
    ∃ g : (L.cell M h).obj x →ₗ[A] P, ∀ v, g (L.proj M h x v) = f v := by
  let K := stepKernel WittVector.constantCoeff (L.atPt x).sub (M.atPt x).sub
  let l := (L.atPt x).isBC_red.lift f
  have hk : K ≤ l.ker := spanMap_le.mpr fun v hv =>
    ((L.atPt x).isBC_red.lift_apply ..).trans (hf v hv)
  refine ⟨(K.liftQ l hk).comp (L.quotEquiv M h x).symm.toLinearMap, fun v => ?_⟩
  rw [proj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact (L.atPt x).isBC_red.lift_apply f v

section
variable [PerfectLocal p G.arr]

/-- Rules sending lattice vectors into an equivariant QC module. -/
structure Rule (L : s.Lat) (E : EQC G) where
  app {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    (L.atPt x).sub →ₛₗ[WittVector.constantCoeff (p := p) (R := A)] E.val.obj x
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] {x : X A} {y : X B}
    (φ : A ⟶ B) (e : X.map φ x = y) (v : (L.atPt x).sub) :
    E.val.map φ e (app x v) = app y (L.base φ e v)
  act {A : CommAlgCat.{0} k} [PerfectRing A p] {x y : X A} {a} (e : G.Edge a x y)
    (v : (L.atPt x).sub) :
    E.act e (app x v) = app y (L.changeBasis e v)

def projRule : L.Rule (L.quot M h) where
  app := L.proj M h
  map := L.map_proj M h
  act := L.act_proj M h

variable {E : EQC G} (f : L.Rule E)
    (hf : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A) (v : (L.atPt x).sub),
      v.val ∈ (M.atPt x).sub → f.app x v = 0)

include hf in
lemma exists_desc :
    ∃ g : L.quot M h ⟶ E, ∀ (A : CommAlgCat.{0} k) [PerfectRing A p]
      (x : X A) (v : (L.atPt x).sub), g.hom.app x (L.proj M h x v) = f.app x v := by
  let d {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :=
    L.exists_desc_point M h x (f.app x) (hf A x)
  let l {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) := (d x).choose
  have hl {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (v) :
      l x (L.proj M h x v) = f.app x v := (d x).choose_spec _
  obtain ⟨g,hg⟩ := EQC.exists_perfectHom p (E := L.quot M h) (F := E) l (by
      intro A B _ _ x y φ e w
      obtain ⟨v,rfl⟩ := L.surj_proj M h _ w
      change l y ((L.cell M h).map φ e _) = _
      rw [map_proj,hl,hl,f.map]
    ) (by
      intro A _ x y a e w
      obtain ⟨v,rfl⟩ := L.surj_proj M h _ w
      rw [act_proj,hl,hl,f.act])
  exact ⟨g,fun _ _ x v => (hg _ _ _).trans (hl x v)⟩

def desc : L.quot M h ⟶ E :=
  (L.exists_desc M h f hf).choose

lemma desc_proj (x : X A) (v : (L.atPt x).sub) :
    (L.desc M h f hf).hom.app x (L.proj M h x v) = f.app x v :=
  (L.exists_desc M h f hf).choose_spec A x v

lemma quot_ext {f g : L.quot M h ⟶ E}
    (he : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A) (v),
      f.hom.app x (L.proj M h x v) = g.hom.app x (L.proj M h x v)) :
    f = g := by
  refine EQC.perfect_ext p (fun A _ x w => ?_)
  obtain ⟨v,rfl⟩ := L.surj_proj M h _ w
  exact he A x v

end
end OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
