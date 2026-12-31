module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Rail.RailGel
public import OAI.NumberTheory.Langlands.LatticeModifications.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness
import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Charter

/-! # Aligning evaluations coherently over an overlap of testers -/

@[expose] public section

noncomputable section


-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence.Rail

open _root_.CategoryTheory Functor DG Pair.Illum Gear

variable {ι : Type}
variable {S T P : Test ι} (l : Rail S T) (r : Rail S P)

section

variable {C D : DGCat.{0}}
  (F : C ⟶ T.Rep D) (G : C ⟶ P.Rep D)

abbrev restrict := F ≫ DMap.mk (l.pull D).enh

abbrev surface : C.Obj ⥤ S.Packet ⥤ D.Obj :=
  (F.h ⋙ T.observe D) ⋙ (whiskeringLeft ..).obj l.f

abbrev gear (x : S.Packet) : Gear C D :=
  (ofMap F).seq (ofStrict (T.atPacket D (l.f.obj x)))

def fieldIso : (l.restrict F).h ⋙ S.observe D ≅ l.surface F :=
  isoWhiskerRight (F.hComp _ ≪≫ isoWhiskerLeft _ (DMap.hMk _ ≪≫ eqToIso (Strict.enh_h _))) _ ≪≫
    isoWhiskerLeft _ (eqToIso (l.pane D))

/-- Enhanced isomorphism of restrictions, exhibited on underlying functors. -/
structure Link where
  iso : (l.restrict F).h ≅ (r.restrict G).h
  gel : (ofMap (l.restrict F)).Gel (ofMap (r.restrict G)) iso

namespace Link
variable {l r F G}

/-- The resulting packet alignment (natural in packets and sections). -/
def fieldIso (w : Link l r F G) : l.surface F ≅ r.surface G :=
  (l.fieldIso F).symm ≪≫ isoWhiskerRight w.iso _ ≪≫ r.fieldIso G


def slice (w : Link l r F G) (x : S.Packet) :
    (l.gear F x).h ≅ (r.gear G x).h :=
  isoWhiskerRight (l.fieldIso F).symm ((evaluation ..).obj x) ≪≫
    isoWhiskerRight w.iso (S.atPacket D x).h ≪≫
      isoWhiskerRight (r.fieldIso G) ((evaluation ..).obj x)

theorem slice_field (w : Link l r F G) (x : S.Packet) :
    w.slice x = isoWhiskerRight w.fieldIso ((evaluation ..).obj x) :=
  rfl

/-- Certification also at the slices. -/
def Firm (w : Link l r F G) :=
  ∀ x, (l.gear F x).Gel (r.gear G x) (w.slice x)

end Link
end

variable [Fintype ι] {d : ι → ℕ}
variable [CanvasLaw] {M : Metal}

private theorem lights (f : Fuel d S) (m : M.Good) :
    ∃ Q, Charter d S M Q := by
  obtain ⟨⟨_,v⟩,a,c⟩ := f
  obtain ⟨Q,b,_⟩ := tariff v a c m (h := (v.priced m.complete).feasible)
  exact ⟨Q,b⟩

open Lab Probe

variable {A : Scene (orthant ι)} {m : Seal.Mode}
    {G : Graph} {f : G.Map A.seed}

private theorem attune {X Y : Roll G S.Packet M.C.Obj}
    (x : Watch d M X (A.sec m).P.price ((A.gen m).pre f))
    (y : Watch d M Y (A.sec m).P.price ((A.gen m).pre f))
    (mch : X.Match Y)
    (pos : (S.portrait M).Positive Y)
    (a : A.Ready) (c : M.Good) (cover : (A.gen m).Resolves f)
    (s : Fuel d S) :
    ∃ i : x.view.h ≅ y.view.h, (ofMap x.view).Gel (ofMap y.view) i ∧
      ∀ j t w,
        (isoWhiskerRight i (S.atPacket M.C t).h).hom.app _ ≫ (y.iso j t w).hom =
          (x.iso j t (mch.live w)).hom ≫ (mch.iso j t w).hom := by
  obtain ⟨_,h⟩ := lights s c
  obtain ⟨e,q⟩ := (Test.clean h.tester.resolves).agree pos (x.frame.restrict mch) y.frame
  obtain ⟨u,b⟩ := cover.post_extend_iso e
  obtain ⟨k,t⟩ := a.iso (fun _ _ => m.complete (h.complete _))
    (fun _ w => DMap.shows_one.mpr (x.display h w))
    (fun _ w => DMap.shows_one.mpr (y.display h w)) u
  let i := DG.isoH k
  have g : (ofMap x.view).Gel (ofMap y.view) i := by
    refine ⟨k,?_⟩
    change Iso.refl _ ≪≫ _ ≪≫ Iso.refl _ = _
    erw [Iso.refl_trans,Iso.trans_refl]
  have v j : i.hom.app ((A.gen m).obj j) = u.hom.app j := t j
  refine ⟨i,g,?_⟩
  intro j t w
  change (S.atPacket M.C t).h.map (i.hom.app ((A.gen m).obj (f.obj j))) ≫ _ = _
  rw [v,b]
  exact q j t w

open Filter

omit [Fintype ι] [CanvasLaw] in
private theorem high (e : S.cone = T.cone) :
    Tendsto l.f.obj S.high T.high := by
  intro p hp
  obtain ⟨x,v⟩ := hp
  refine ⟨x,fun y h => v _ ?_⟩
  rw [l.label,← e]
  exact h

omit [CanvasLaw] in
private theorem square {C : Type} [SmallCategory C] {a b c d e f : C}
    (x : a ≅ b) (y : a ⟶ c) (z : c ⟶ d)
    (g : b ⟶ e) (h : e ⟶ f) (t : d ⟶ f)
    (p : y ≫ z ≫ t = (x.hom ≫ g) ≫ h) :
    (x.inv ≫ y ≫ z) ≫ t = g ≫ h := by
  rw [Category.assoc,Category.assoc y,p,Category.assoc,x.inv_hom_id_assoc]

/-- Align by the Rail zigzag. -/
theorem link [Gels]
    {X : Roll G T.Packet M.C.Obj} {Y : Roll G P.Packet M.C.Obj}
    (x : Watch d M X (A.sec m).P.price ((A.gen m).pre f))
    (y : Watch d M Y (A.sec m).P.price ((A.gen m).pre f))
    (mch : (X.via l.f).Match (Y.via r.f))
    (pos : (P.portrait M).Positive Y)
    (a : A.Ready) (c : M.Good) (cover : (A.gen m).Resolves f)
    (s : Fuel d S) (sl : Fuel d T) (sr : Fuel d P) :
    ∃ b : Link l r x.view y.view, b.Firm ∧ ∀ j t w,
      (b.slice t).hom.app _ ≫ (y.iso j _ w).hom =
        (x.iso j _ (mch.live w)).hom ≫ (mch.iso j t w).hom := by
  obtain ⟨_,u⟩ := lights sl c
  obtain ⟨_,v⟩ := lights sr c
  obtain ⟨i,g,p⟩ := attune (l.back x u) (r.back y v) mch
    ⟨fun j => r.high (by rw [s.cone,sr.cone]) (pos.live j),pos.ok⟩ a c cover s
  let b : Link l r x.view y.view := ⟨i,g⟩
  have e t : b.slice t =
      (l.vista x u t).symm ≪≫ isoWhiskerRight i (S.atPacket M.C t).h ≪≫ r.vista y v t :=
    rfl
  refine ⟨b,fun t => ?_,fun j t w => ?_⟩
  · rw [e]
    exact (l.vistaGel x u t).symm.trans ((g.post _).trans (r.vistaGel y v t))
  · rw [e]
    specialize p j t w
    erw [vista_iso,vista_iso] at p
    simp only [Iso.trans_hom,Iso.app_hom] at p
    simp only [Iso.trans_hom,NatTrans.comp_app]
    exact square ((l.vista x u t).app ((A.gen m).obj (f.obj j))) _ _ _ _ _ p

end OAI.NumberTheory.Langlands.LatticeModifications.Licence.Rail
