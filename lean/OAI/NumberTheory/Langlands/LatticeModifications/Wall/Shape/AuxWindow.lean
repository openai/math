module

public import OAI.NumberTheory.Langlands.AG.EQC.BShort
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Buzzer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cotangent
public import OAI.NumberTheory.Langlands.AG.PaneSES
public import OAI.NumberTheory.Langlands.AG.GD.Discrete
public import OAI.NumberTheory.Langlands.AG.Grass.Kernel

/-! # Equivariance of an auxiliary panel -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open _root_.CategoryTheory AG Space

namespace AuxWindow

variable {k : Type} [CommRing k] {X Y : Space k}

lemma eq_of_edge {A} {x y : X A} {a} (h : (GD.discrete X).Edge a x y) :
    x = y := h.1.symm.trans h.2

def stay (M : QC X) {A} {x y : X A} (e : x = y) :
    M.obj x →ₗ[A] M.obj y := e ▸ LinearMap.id

def fixed : QC X ⥤ EQC (GD.discrete X) where
  obj M :=
    { val := M
      act h := stay M (eq_of_edge h)
      act_bij h := by cases eq_of_edge h; exact Function.bijective_id
      act_act h i _ _ _ := by cases eq_of_edge h; cases eq_of_edge i; rfl
      map_act _ h h' _ _ _ _ := by cases eq_of_edge h; cases eq_of_edge h'; rfl }
  map f :=
    { hom := f
      app_act h _ := by cases eq_of_edge h; rfl }

variable {G : GD X} {L M N L' M' N' : EQC G}

lemma iso_pairs {i : L ⟶ M} {p : M ⟶ N} {i' : L' ⟶ M'} {p' : M' ⟶ N'}
    (h : EQC.BShort i p) (h' : EQC.BShort i' p') (e : M ≅ M')
    (k : ∀ {A} (x : X A) v, p.hom.app x v = 0 ↔ p'.hom.app x (e.hom.hom.app x v) = 0) :
    Nonempty (N ≅ N') ∧ Nonempty (L ≅ L') := by
  have z : i ≫ e.hom ≫ p' = 0 := by
    refine EQC.hom_ext (QC.hom_ext fun A x v => (k _ _).mp ?_)
    exact (h.exact x _).mpr ⟨v, rfl⟩
  have z' : i' ≫ e.inv ≫ p = 0 := by
    refine EQC.hom_ext (QC.hom_ext fun A x v => (k _ _).mpr ?_)
    rw [← QC.comp_app e.inv.hom, ← EQC.comp_hom, Iso.inv_hom_id]
    exact (h'.exact x _).mpr ⟨v, rfl⟩
  constructor
  · obtain ⟨a, ha⟩ := h.exists_desc _ z
    obtain ⟨b, hb⟩ := h'.exists_desc _ z'
    have := h.epi
    have := h'.epi
    refine ⟨⟨a,b,(cancel_epi p).1 ?_,(cancel_epi p').1 ?_⟩⟩
    · rw [← Category.assoc,ha,Category.assoc,hb]; simp
    · rw [← Category.assoc,hb,Category.assoc,ha]; simp
  · rw [← Category.assoc] at z z'
    obtain ⟨a,ha⟩ := h'.exists_lift _ z
    obtain ⟨b,hb⟩ := h.exists_lift _ z'
    have := h.mono
    have := h'.mono
    refine ⟨⟨a,b,(cancel_mono i).1 ?_,(cancel_mono i').1 ?_⟩⟩
    · rw [Category.assoc,hb,← Category.assoc,ha]; simp
    · rw [Category.assoc,ha,← Category.assoc,hb]; simp

section
variable {ι : Type} [Fintype ι]

def col : QC.column X ι ⟶ QC.free X ι :=
  QC.Hom.mk' (fun _ => (Finsupp.linearEquivFunOnFinite ..).symm.toLinearMap)
    (fun _ _ _ => Finsupp.ext fun _ => rfl)

instance : IsIso (col (X := X) (ι := ι)) :=
  QC.isIso_of_app_bijective _ (fun A _ => (Finsupp.linearEquivFunOnFinite A A ι).symm.bijective)

omit [Fintype ι] in
lemma stay_free {A} {x y : X A} (e : x = y) (v : ι →₀ A) :
    stay (QC.free X ι) e v = v := by cases e; rfl

def mid [DecidableEq ι] {f : X ⟶ Y} (u : GD.Map G (GD.discrete Y) f) (C : G.Coin ι)
    (h : ∀ {A} (a : G.arr A), C.mat a = 1) :
    C.eqc ≅ (EQC.pull u).obj (fixed.obj (QC.free Y ι)) :=
  EQC.mkIso (show QC.column X ι ≅ QC.free X ι from asIso col) <| by
    intro A x y a ha v
    change col.app _ ((C.mat a).mulVec v) =
      stay (QC.free Y ι) (eq_of_edge (ha.push u)) _
    rw [h,Matrix.one_mulVec]
    exact (stay_free ..).symm

end

variable {R : Roster} (S : Shape R) (i : R.I) (j : (S.profile i).Aux)

abbrev Idx := S.auxIndex ⟨i,j⟩
abbrev P := ProjSpace (pt R.k) (Idx S i j)
abbrev W := QC.free (pt R.k) (Idx S i j)

def select : S.uTrim 1 ⟶ P S i j :=
  prod.snd ≫ pi.π _ ⟨i,j⟩ ≫ perfection.proj ..

def selectMap : (S.traffic 1).Map (GD.discrete _) (select S i j) where
  arr := (S.traffic 1).src ≫ select S i j
  src _ := rfl
  tgt _ := rfl
  comp a b h := by
    change (select S i j).app ((S.traffic 1).src.app _) = _
    rw [GD.src_comp]
    rfl

variable {l : ℕ∞} (h : S.Fits 1 l)

def through : (S.gd l).Map (GD.discrete _) (S.run h ≫ select S i j) :=
  (S.runMap h).trans (selectMap S i j)

lemma fixed_short :
    EQC.BShort (fixed.map (Grass.ι (W S i j) 1)) (fixed.map (Grass.q ..)) := by
  have hw : (W S i j).IsBundle := (QC.free_hasRank ..).isBundle
  exact .of_app (Grass.isBundle_K _ hw) (hw.pull _) (Grass.hasRank_Q ..).isBundle
    Grass.injective_ι Grass.exact_ι_q (fun _ => Grass.surjective_q_app)

abbrev prev := (S.prevLead i (.inr j)).coin ()

def srcIso (j : (S.profile i).Panel) (e : (S.profile i).Factors j) :=
  asIso (S.srcLift i j e).hom

def pass :
    (EQC.pull (S.forgetMap h.le)).obj (S.activePane ⟨i,.inr j⟩).src.eqc ≅
    (EQC.pull (through S i j h)).obj (fixed.obj (QC.free (P S i j) (Idx S i j))) :=
  let e := srcIso S i (.inr j) ()
  (EQC.pull (S.forgetMap h.le)).mapIso e ≪≫
    mid _ ((prev S i j).pull (S.forgetMap h.le)) (by
      intro A a
      change R.redMat () 1 = _
      rw [map_one])

variable {A : R.Alg}

def matrix (x : S.atlas 1 A) : MatUnit ((S.profile i).dim j + 1) A :=
  MatUnit.map (R.res₁ A) ((x i).before (.inr j) ())

lemma slot (x : S.atlas l A) :
    (S.run h ≫ select S i j).app x =
      Far.dimmer (matrix S i j ((S.forget h.le).app x)) := by
  let p := core.proj R.p A
  let y := S.carrier h.right_pos x
  change (perfection.proj ..).app ((S.auxSlot ⟨i,j⟩).map p (S.lamp _ y)) = _
  rw [Space.Hom.naturality,proj_lamp,backLamp,Far.map_dimmer]
  congr 1
  have e :
      p.hom.toRingHom.comp WittVector.constantCoeff =
      (R.res₁ A).comp ((JetRing.lower h.le).comp JetRing.of) := by
    ext z
    simp [Ground.res₁,p,JetRing.residue_of]
  conv_rhs => rw [← S.of_carrier h.right_pos x]
  exact congrArg (fun z => MatUnit.map z ((y i).before (.inr j) ())) e

lemma spot (x : S.atlas l A) (v : Idx S i j → A) :
    (Grass.q (W S i j) 1).app ((S.run h ≫ select S i j).app x)
      ((pass S i j h).hom.hom.app x v) = 0 ↔ v 0 = 0 := by
  let g := matrix S i j ((S.forget h.le).app x)
  change (Finsupp.linearEquivFunOnFinite A A _).symm ((g.val).mulVec v) ∈
    LinearMap.ker ((Grass.q (W S i j) 1).appL _) ↔ _
  rw [Grass.ker_q, slot]
  change MatUnit.aut (g⁻¹) (g.val.mulVec v) 0 = 0 ↔ _
  rw [← MatUnit.aut_apply,map_inv]
  rw [show (MatUnit.aut g)⁻¹ ((MatUnit.aut g) v) = v from (MatUnit.aut g).symm_apply_apply v]

lemma panes :
    Nonempty ((EQC.pull (S.forgetMap h.le)).obj (S.activePane ⟨i,.inr j⟩).high.eqc ≅
      (EQC.pull (through S i j h)).obj (fixed.obj (Grass.Q (W S i j) 1))) ∧
    Nonempty ((EQC.pull (S.forgetMap h.le)).obj (S.activePane ⟨i,.inr j⟩).low.eqc ≅
      (EQC.pull (through S i j h)).obj (fixed.obj (Grass.K (W S i j) 1))) := by
  let T := S.activePane ⟨i,.inr j⟩
  have st : EQC.BShort T.lowSrc T.srcHigh := T.src_bshort
  refine iso_pairs (st.pull _) ((fixed_short S i j).pull _) (pass S i j h) ?_
  intro A x v
  let J := (S.profile i).step (.inr j)
  refine Iff.trans ?_ (spot S i j h x v).symm
  change (fun r : {r // J.High () r} => v r.val) = 0 ↔ _
  have hz : J.High () 0 := by simp [Step.High,J,Profile.step]
  refine ⟨fun e => congrFun e ⟨0,hz⟩, fun e => ?_⟩
  funext r
  have hr : r.val.val < 1 := r.property.2
  have : r.val = 0 := Fin.ext (Nat.lt_one_iff.mp hr)
  exact this ▸ e

end AuxWindow
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
