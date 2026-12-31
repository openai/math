module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.VCharge.LyricSymbol
import OAI.AlgebraicGeometry.Langlands.Ban.LyricNorm
import OAI.NumberTheory.Langlands.AG.VLine.LyricRatio

/-! # The meromorphic coefficient -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.VCharge.Symbol

open AlgebraicGeometry.Langlands

open scoped Ultra
open Chart Shape
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {ct : Y.Activation r C} {P : Y.Spar}
  {K : CFF.FunctionField R.k} {T : Finset K.Places} {b : BG Y.special K T}
  {j : Y.Chart b} {U : Finset K.Places} {δ : ℝ}
  {I : Type} {Δ : UFrame I}
  {m : VCharge P} (q : Symbol m j) (s : j.Slide ct Δ U δ) (N : TwoStage F Δ)

structure Label {A} (f : j.algebra ⟶ A) (a : A) : Prop where
  unit : IsUnit (f (Y.bareParam.val j.render))
  eq {y} (hy : Y.space.map f j.render = y) (ht) :
    m.totalSheaf.map _ hy q.v = a • (m.total.frame y ht).vec

lemma label {A} (f : j.algebra ⟶ A) (h : IsUnit (f (Y.bareParam.val j.render))) :
    ∃ a, q.Label f a := by
  have ht := h
  rw [Y.bareParam.map] at ht
  refine ⟨(m.total.frame _ ht).coeff (m.totalSheaf.map f rfl q.v),h,?_⟩
  rintro _ rfl _
  exact ((m.total.frame _ ht).coeff_smul_vec _).symm

lemma label_dvd {A} {f : j.algebra ⟶ A} {a} (h : q.Label f a) : a ∣ f q.p := by
  have ht := h.unit
  rw [Y.bareParam.map] at ht
  have hb := m.totalSheaf.isBC f rfl (x := j.render)
  let g := (f.hom : j.algebra →+* A).toSemilinearMap.comp q.d
  let e := m.total.frame _ ht
  refine ⟨hb.lift g e.vec, ?_⟩
  exact (hb.lift_apply g q.v).symm.trans
    ((congrArg (hb.lift g) (h.eq rfl ht)).trans ((hb.lift g).map_smul ..))

lemma label_unique {A} {f : j.algebra ⟶ A} {a b} (h : q.Label f a) (k : q.Label f b) : a = b := by
  have ht := h.unit
  rw [Y.bareParam.map] at ht
  have eq := congrArg (m.total.frame _ ht).coeff ((h.eq rfl ht).symm.trans (k.eq rfl ht))
  rw [QC.Line.Frame.coeff_smul,QC.Line.Frame.coeff_smul,QC.Line.Frame.coeff_vec,mul_one,mul_one] at eq
  exact eq

lemma label_map {A B} {f : j.algebra ⟶ A} {a} (h : q.Label f a) (g : A ⟶ B) :
    q.Label (f ≫ g) (g a) := by
  refine ⟨h.unit.map g.hom,fun {y} hy ht => ?_⟩
  have t := h.unit
  rw [Y.bareParam.map] at t
  rw [← m.totalSheaf.map_map f g rfl ((Y.space.map_comp ..).symm.trans hy),
    h.eq rfl t,QC.map_smul']
  exact congrArg (g a • ·) ((QC.Line.Frame.vec_map ..).symm.trans
    (congrArg QC.Line.Frame.vec (m.total.lyric_frame_map _ _ t ht)))

lemma label_arc_exists (x : j.Arc ct U δ) : ∃ a, q.Label x.y a := by
  have ne : ct.t ≠ 0 := fun e => by have h := ct.pos; simp [e] at h
  have unit : IsUnit (ct.t : F.K) := isUnit_iff_ne_zero.mpr (fun h => ne (Subtype.ext h))
  apply q.label
  rw [Y.bareParam.map]
  exact (congrArg IsUnit x.param).mpr (unit.map _)

def ink (x : j.Arc ct U δ) (z : x.Spot) : F.K :=
  Ban.eval z (q.label_arc_exists x).choose

def hint (x : j.Arc ct U δ) (z : x.Spot) : ℝ := Real.log ‖q.ink x z‖

def Clear (x : j.Arc ct U δ) (z : x.Spot) : Prop :=
  1/2 ≤ ‖(x.sample z q.p : F.K)‖

open Berk Filter

lemma harmonic (x : j.Arc ct U δ) (h : ∀ z, q.Clear x z) :
    HarmOn Set.univ (q.hint x) := by
  intro w _
  let f : Ban F.K x.A := x.y q.p
  have := Ban.lyric_cn F.K w
  have ne : f ∉ Ban.lyricIdeal F.K w := by
    rw [Ban.mem_lyricIdeal]
    exact fun hx => not_le_of_gt (show (0 : ℝ) < 1/2 by norm_num)
      (ge_of_tendsto hx (Eventually.of_forall h))
  apply (Ban.lyric_nonzero w _ _).2
  erw [← Ban.mem_lyricIdeal]
  exact fun he => ne (Ideal.mem_of_dvd _ (q.label_dvd (q.label_arc_exists x).choose_spec) he)

include N in
lemma slide_clear (hq : q.Good U) : ∀ᶠ i in Δ.f, q.Clear (s.x i) (s.z i) := by
  let z := s.coord N q.p
  have unit : IsUnit (s.reg N (j.bg q.p)) := by
    obtain ⟨h,hu⟩ := hq
    have e : s.reg N (j.bg q.p) = s.mistU.reg N (K.regReg h (j.bg q.p)) :=
      N.gen_inj ((s.mist.generic_reg N (j.bg q.p)).trans
        (s.mistU.generic_reg N (K.regReg h (j.bg q.p))).symm)
    rw [e]
    exact hu.map _
  have ne : ¬ F.faint Δ (N.generic z) := fun h =>
    (unit.map N.spec).ne_zero
      ((ConcreteCategory.congr_hom (s.spec_coord N) q.p).symm.trans ((N.spec_zero z).mpr h))
  rw [show z = _ from rfl,s.generic_coord N,F.faint_cls] at ne
  by_contra no
  have hn := Ultrafilter.eventually_not.mpr no
  exact ne ⟨1/2,by norm_num,hn.mono fun _ h => (not_le.mp h).le⟩

lemma slide_ink : q.Label (s.coord N ≫ N.wH) (Δ.cls fun i => q.ink (s.x i) (s.z i)) := by
  have l (i) : q.Label ((s.x i).sample (s.z i)) (q.ink (s.x i) (s.z i)) :=
    q.label_map (q.label_arc_exists (s.x i)).choose_spec (F.eval (s.z i)).bar
  let f := UFrame.family (fun i => (s.x i).sample (s.z i))
  obtain ⟨a,h⟩ := q.label f (Pi.isUnit_iff.mpr (fun i => (l i).unit))
  have e : Δ.ult _ a = Δ.cls fun i => q.ink (s.x i) (s.z i) :=
    Δ.cls_eq.mpr (Eventually.of_forall fun i =>
      q.label_unique (q.label_map h (UFrame.proj _ i)) (l i))
  have he : s.coord N ≫ N.wH = f ≫ Δ.ult _ := by ext; exact s.generic_coord ..
  rw [he,← e]
  exact q.label_map h _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.VCharge.Symbol
