module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.ClearDay

/-!
# Equivariant structure on a vertical line
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O P : Layer S}

namespace Crewed

section Uni

variable {k : Type} [CommRing k] {X : Space k} {L N : QC.Line X}

def paintHom (f : L.sheaf ⟶ N.sheaf) : (QC.homObj L.bund N.sheaf).Sec :=
  .ofHom (QC.homObjLift (fun {A} x => LinearMap.toSpanSingleton A _ (f.appL x)) (by
    intro A B x y φ h m v
    change φ.hom m • f.app y (L.sheaf.map φ h v) = N.sheaf.map φ h ((m : A) • f.app x v)
    rw [f.naturality,N.sheaf.map_smul']))

lemma paintHom_eval (f : L.sheaf ⟶ N.sheaf) {A} (x : X A) (v : L.sheaf.obj x) :
    QC.happ ((paintHom f).eval x) v = f.app x v :=
  one_smul A (f.app x v)

lemma hom_ext_dense (t : (QC.unit X).Sec)
    (r : Reduced X) (d : Dense t.zeroSetᶜ)
    {f g : L.sheaf ⟶ N.sheaf}
    (h : ∀ ⦃A⦄ (x : X A), IsUnit (t.eval x : A) → ∀ v, f.app x v = g.app x v) :
    f = g := by
  have e : paintHom f = paintHom g := by
    apply QC.Sec.ext_open (N.isLine.isBundle.homObj _) r t d
    intro A x hx
    refine QC.happ_ext fun v => ?_
    rw [paintHom_eval,paintHom_eval,h x hx]
  refine QC.hom_ext fun A x v => ?_
  rw [← paintHom_eval, ← paintHom_eval,e]

end Uni

variable {M : Farm O}

structure Breeze (L : VLine M.job.param) where
  iso : (L.line.val.pull M.gd.src).sheaf ≅ (L.line.val.pull M.gd.tgt).sheaf
  frame {A} (a : M.gd.arr A) (h h') :
    iso.hom.app a (L.frame (M.gd.src.app a) h).vec = (L.frame (M.gd.tgt.app a) h').vec

namespace Breeze
variable {L : VLine M.job.param} (w : Breeze L)

def act {A} {x y : M.space A} {a} (e : M.gd.Edge a x y) :
    L.line.val.sheaf.obj x →ₗ[A] L.line.val.sheaf.obj y :=
  e.src ▸ e.tgt ▸ w.iso.hom.appL a

lemma act_frame {A} {x y : M.space A} {a} (e : M.gd.Edge a x y) (hx hy) :
    w.act e (L.frame x hx).vec = (L.frame y hy).vec := by
  obtain ⟨rfl,rfl⟩ := e
  exact w.frame a hx hy

lemma bij {A} {x y : M.space A} {a} (e : M.gd.Edge a x y) :
    Function.Bijective (w.act e) := by
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨Function.LeftInverse.injective (QC.inv_hom_app w.iso a),
    Function.RightInverse.surjective (QC.hom_inv_app w.iso a)⟩

lemma natural {A B} {x y : M.space A} {x' y' : M.space B} {a a'} (φ : A ⟶ B)
    (h : M.gd.Edge a x y) (h' : M.gd.Edge a' x' y')
    (hx : M.space.map φ x = x') (hy : M.space.map φ y = y') (e : M.gd.arr.map φ a = a')
    (v : L.line.val.sheaf.obj x) :
    L.line.val.sheaf.map φ hy (w.act h v) =
      w.act h' (L.line.val.sheaf.map φ hx v) := by
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨rfl,rfl⟩ := h'
  exact (w.iso.hom.naturality φ e v).symm

section Along
variable {W : Space R.k} {x y z : W ⟶ M.space} {a b c : W ⟶ M.gd.arr}

def Fits (a : W ⟶ M.gd.arr) (x y : W ⟶ M.space) : Prop :=
  ∀ ⦃A⦄ (p : W A), M.gd.Edge (a.app p) (x.app p) (y.app p)

def along (h : Fits a x y) :
    (L.line.val.pull x).sheaf ⟶ (L.line.val.pull y).sheaf :=
  QC.Hom.mk' (fun p => w.act (h p)) <| by
    intro _ _ p q φ e v
    exact (w.natural φ (h p) (h q)
      (by rw [← x.naturality, e]) (by rw [← y.naturality, e])
      (by rw [← a.naturality,e]) v).symm

lemma cocycle_along (r : Reduced W)
    (d : Dense (M.param.sec.pull x).zeroSetᶜ)
    (h : Fits a x y) (i : Fits b y z) (j : Fits c x z)
    {A} (p : W A) (v) :
    w.act (i p) (w.act (h p) v) = w.act (j p) v := by
  suffices w.along h ≫ w.along i = w.along j from congrArg (·.app p v) this
  apply hom_ext_dense _ r d
  intro B q hx u
  change IsUnit (M.param.val (x.app q)) at hx
  have hy : IsUnit (M.param.val (y.app q)) := M.param.inv (h q) ▸ hx
  have hz : IsUnit (M.param.val (z.app q)) := M.param.inv (j q) ▸ hx
  change w.act (i q) (w.act (h q) u) = w.act (j q) u
  rw [← (L.frame (x.app q) hx).coeff_smul_vec u, map_smul, map_smul, map_smul,
    w.act_frame (h q) hx hy, w.act_frame (i q) hy hz, w.act_frame (j q) hx hz]

end Along

variable [ChartDimAPI R.k] (m : M.Climate)

include m in
lemma cocycle {A} {x y z : M.space A} {a b c}
    (h : M.gd.Edge a x y) (i : M.gd.Edge b y z) (j : M.gd.Edge c x z)
    (e : M.gd.comp a b (h.link i) = c) (v) :
    w.act i (w.act h v) = w.act j v := by
  let f := pb.fst M.gd.tgt M.gd.src
  let g := pb.snd M.gd.tgt M.gd.src
  obtain ⟨ar,op⟩ := m.fresh.toAiry.arr m.charted
  obtain ⟨ch,of'⟩ := m.fresh.base (pb.isPullback M.gd.tgt M.gd.src).flip ar
  let c' : pb M.gd.tgt M.gd.src ⟶ M.gd.arr := {
    app p := M.gd.comp p.1.1 p.1.2 p.2
    naturality φ p := (M.gd.map_comp ..).symm }
  have h' : Fits f (f ≫ M.gd.src) (f ≫ M.gd.tgt) := fun _ _ => ⟨rfl,rfl⟩
  have i' : Fits g (f ≫ M.gd.tgt) (g ≫ M.gd.tgt) := fun _ p => ⟨p.2.symm,rfl⟩
  have j' : Fits c' (f ≫ M.gd.src) (g ≫ M.gd.tgt) :=
    fun _ _ => ⟨M.gd.src_comp ..,M.gd.tgt_comp ..⟩
  subst c
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨l,rfl⟩ := i
  refine w.cocycle_along ch.reduced ?_ h' i' j' ⟨(a,b),l.symm⟩ v
  rw [QC.Sec.zeroSet_pull,ptMap_comp']
  exact m.dense.preimage (op.comp of')

def vertical : VLine M.param where
  line := {
    sheaf := {
      val := L.line.val.sheaf
      act := w.act
      act_bij := w.bij
      act_act := w.cocycle m
      map_act := w.natural }
    isLine := L.line.isLine }
  frame := L.frame
  map := L.map
  act := w.act_frame

end Breeze

def discIso {k : Type} [CommRing k] {X : Space k}
    {F N : EQC (GD.discrete X)} (e : F.val ≅ N.val) : F ≅ N :=
  EQC.mkIso e (by
    rintro _ _ _ _ ⟨rfl,rfl⟩ v
    exact (congrArg _ (F.act_id v)).trans (N.act_id _).symm)

variable [ChartDimAPI R.k]

lemma Breeze.bare {L : VLine M.job.param} (w : Breeze L) (m : M.Climate) :
    VDiv.bare (w.vertical m).div = L.div := by
  erw [VDiv.bare, VDiv.barePull, VDiv.pull_div]
  refine (VLine.div_eq_iff _ _).mpr ?_
  exact ⟨discIso (Iso.refl _), fun _ _ _ => rfl⟩

variable [LinkAPI R.toGround]

lemma breezy (m : M.Climate) (L : VLine M.job.param) : Nonempty (Breeze L) := by
  have j := climate_joint m (arrow_test m)
  have e := j.agree m.toClean L.div
  erw [VDiv.barePull,VDiv.barePull,VDiv.pull_div,VDiv.pull_div,VLine.div_eq_iff] at e
  obtain ⟨i,hi⟩ := e
  exact ⟨⟨(EQC.forget _).mapIso i, fun a h _ => hi a h⟩⟩

lemma climate_vertical (m : M.Climate) (L : VLine M.job.param) :
    ∃ V : VLine M.param, V.line.val = L.line.val ∧ VDiv.bare V.div = L.div := by
  obtain ⟨w⟩ := breezy m L
  exact ⟨_, rfl, w.bare m⟩

lemma climate_bare (m : M.Climate) :
    Function.Bijective (VDiv.bare (t := M.param)) := by
  refine ⟨VDiv.bare_injective (climate_good m), ?_⟩
  intro d
  induction d using VDiv.inductionOn with
  | div L =>
    obtain ⟨V,-,h⟩ := climate_vertical m L
    exact ⟨_,h⟩

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
