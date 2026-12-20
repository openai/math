/- Changed for OAI.NumberTheory.EllipticRank: wire signature; sparse legality (Rich). -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Move
public import OAI.NumberTheory.RankCircuits.Flags.Descend
public import OAI.NumberTheory.RankCircuits.Flags.ViewLeak

/-!
# Moving views by isomorphisms
-/

public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena.Obj
open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

variable {V W U : (C.views g).Obj} (u : V.carrier ≃ₕ W.carrier) (e : V.unit = W.unit)
variable {P : V.carrier.Flag} {p : V.Pt}
include e in

theorem move_isometry : V.CutIsometry W u.cutMap := by
  intro x y
  change W.read ((u.image x).leak (u.image y)) = _
  rw [u.leak_image, Chart.read,Chart.read,Chart.rel,Chart.rel,e]

private theorem move_rep (hp : V.Projects P p) :
    W.Projects (u.move P) ((move_isometry u e).descends.map p) := hp.map _

private theorem inverse_move (p : V.Pt) :
    (move_isometry u.symm e.symm).descends.map ((move_isometry u e).descends.map p) = p := by
  obtain ⟨P,hp⟩ := p.lift_raw
  apply (move_rep u.symm e.symm (move_rep u e hp)).uniq
  rwa [u.symm_move_move]

@[rich] theorem rich_desc_move {I : NSA.Obj.{3}} {v w : I → (C.views g).Obj}
    {u : ∀ i, (v i).carrier ≃ₕ (w i).carrier}
    {d : ∀ i, (v i).Descends (w i) (u i).cutMap} {x : ∀ i, (v i).Pt}
    (hw : Petit w) (hu : Petit u) (hx : Richly x) :
    Richly (fun i => (d i).map (x i)) := by
  have := (C.views g).petit_ambient hx
  by_cases c : C.Wealth
  · obtain ⟨a,ha,_,rfl⟩ := rich_projects hx
    simp only [Descends.map_project]
    apply rich_project hw
    change Richly (fun i => (u i).move (a i)); rich
  · have := petit_of_not hx c
    rich

def move (V W : (C.views g).Obj) (u : V.carrier ≃ₕ W.carrier)
    (e : V.unit = W.unit) : V.Iso W where
  toFun := (move_isometry u e).descends.map
  invFun := (move_isometry u.symm e.symm).descends.map
  left_inv := inverse_move u e
  right_inv q := by
    obtain ⟨_,hq⟩ := q.lift_raw
    apply (move_rep u e (move_rep u.symm e.symm hq)).uniq
    rwa [u.move_symm_move]
  embeds := (move_isometry u e).embeds _
  legal_to := by legal
  legal_inv := by legal
  rich_to := by rich
  rich_inv := by rich

@[legal] theorem legal_move : Legal (@move G g κ C) := by
  legal_intro I v hv w hw u hu e he
  apply Iso.plot <;> dsimp only [move] <;> rich

theorem Projects.move (hp : V.Projects P p) :
    W.Projects (u.move P) (V.move W u e p) := move_rep u e hp

theorem move_project (hp : P.Fits g) :
    V.move W u e (V.project P hp) = W.project (u.move P) (hp.map u.cutMap) :=
  ((V.projects_project P hp).move u e).eq.symm

@[simp] theorem move_refl (V : (C.views g).Obj) :
    V.move V (.refl _) rfl = Iso.refl V := by
  ext p
  obtain ⟨P,hp⟩ := p.lift_raw
  apply (hp.move _ _).uniq
  simpa

theorem move_symm : W.move V u.symm e.symm = (V.move W u e).symm := by ext; rfl

theorem move_trans (v : W.carrier ≃ₕ U.carrier) (k : W.unit = U.unit) :
    V.move U (u.trans v) (e.trans k) = (V.move W u e).trans (W.move U v k) := by
  ext p
  obtain ⟨P,hp⟩ := p.lift_raw
  apply (hp.move _ _).uniq
  rw [u.move_trans]; exact (hp.move u e).move v k

theorem leak_move (p : V.Pt) (f : W.carrier ⟶ₕ U.carrier) (q : U.Pt) :
    (V.move W u e p).leak f q = p.leak (f.comp u.hom) q := by
  obtain ⟨P,hp⟩ := p.lift_raw
  obtain ⟨Q,hq⟩ := q.lift_raw
  exact ((hp.move u e).leak f hq).eq
    ((hp.leak _ hq).move _ (congrArg₂ max e.symm rfl)) (u.leak_move ..)

theorem leak_move_right (q : U.Pt) (f : U.carrier ⟶ₕ W.carrier) (p : V.Pt) :
    q.leak f (V.move W u e p) = q.leak (u.symm.hom.comp f) p := by
  obtain ⟨P,hp⟩ := p.lift_raw
  obtain ⟨Q,hq⟩ := q.lift_raw
  exact (hq.leak f (hp.move u e)).eq
    ((hq.leak _ hp).move _ (congrArg₂ max rfl e.symm)) (u.leak_move_right ..)

theorem leak_eq_owe (p : V.Pt) (q : W.Pt) :
    p.leak u.hom q = (V.move W u e p).owe q 0 := by
  rw [← Pt.leak_id, leak_move,Hom.id_comp]

@[expose] def act (V : (C.views g).Obj) (a : V.carrier.Aut) : V.Aut :=
  V.move V a rfl

@[legal] theorem legal_act : Legal (@act G g κ C) := by unfold act; legal

variable (a b : V.carrier.Aut)

theorem act_eq : V.act a = V.move V a rfl := rfl

@[simp] theorem act_one (V : (C.views g).Obj) : V.act 1 = 1 := V.move_refl
@[simp] theorem act_mul : V.act (a*b) = V.act a * V.act b := move_trans b rfl a rfl

@[simp] theorem act_inv : V.act (a⁻¹) = (V.act a)⁻¹ := move_symm a rfl

theorem Projects.act (hp : V.Projects P p) : V.Projects (a.move P) (V.act a p) :=
  hp.move a rfl

instance : MulAction V.carrier.Aut V.Pt where
  smul a := V.act a
  one_smul p := by
    change V.act 1 p = p
    simp
  mul_smul a b p := by
    change V.act (a*b) p = V.act a (V.act b p)
    rw [act_mul,Iso.mul_apply]

theorem smul_act (p : V.Pt) : a • p = V.act a p := rfl

@[legal] theorem legal_smul_act :
    Legal (fun (V : (C.views g).Obj) (a : V.carrier.Aut) (p : V.Pt) => a • p) := by
  simp only [smul_act]; legal


@[rich] theorem rich_smul_act {I : NSA.Obj.{3}} {v : I → (C.views g).Obj}
    {a : ∀ i, (v i).carrier.Aut} {x : ∀ i, (v i).Pt} (ha : Petit a) (hx : Richly x) :
    Richly (fun i => a i • x i) := by
  have := (C.views g).petit_ambient hx
  simp only [smul_act]
  rich

end OAI.NumberTheory.RankCircuits.Arena.Obj
