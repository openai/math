module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Scans
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.ReadAll
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Rebracket
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Reading.ReadsCube
import OAI.NumberTheory.Langlands.DG.EffTri
import OAI.NumberTheory.Langlands.DG.Full
import OAI.NumberTheory.Langlands.TriCat.StableOrth

/-!
# Advancement of nonvanishing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open Cube DG cpx

section Reading
variable {D : Type*} [Category.{0} D] [Preadditive D] [Linear ℚ D]
  (R : S.test.Reading D)

lemma bad_of_iso {X Y} (h : R.Bad X) (i : Y ≅ X) (d : Cover Y R.dom) : R.Bad Y := by
  obtain ⟨e,z⟩ := h
  have := (qff_map_inc R.dom).full
  have := (qff_map_inc R.dom).faithful
  let j : scope R.dom Y d ≅ scope R.dom X e :=
    (map (FullDom.inc R.dom)).h.preimageIso i
  exact ⟨d, fun a => z (thick_acyclic.toStable.via_iso ((map R.eval).h.mapIso j) a)⟩

variable {n : ℕ} {C : Type} [SmallCategory C]

@[implicit_reducible]
private def lift₂ (W : Vtx n ⥤ (C ⥤ S.Packet)) (d : ∀ v i, R.dom ((W.obj v).obj i)) :
    Vtx n ⥤ (C ⥤ FullDom R.dom) where
  obj v := FullDom.lift _ (d v)
  map f := {
    app := (W.map f).app
    naturality := fun _ _ g => (W.map f).naturality g }
  map_id v := by ext; exact NatTrans.congr_app (W.map_id v) _
  map_comp f g := by ext; exact NatTrans.congr_app (W.map_comp f g) _

variable {X : Board M Idle n} (b : S.Booster X) (a : S.Ideal)
  (F : C ⥤ S.Packet) (d : ∀ v i, Compatible (b.L.obj v) (F.obj i))
  (e : ∀ v i, R.dom (pair (d v i)))
  (t : ∀ v i, R.dom (pair (swap a (d v i))))

include t

private lemma wave_clear (k : R.Basic) (i) :
    Acyclic (tot (R.diagram (b.point F d i) (fun v => e v i))) := by
  have h := k _ (b.rel a F d i) (fun v => t v i)
  erw [Test.Reading.apply_tot] at h
  let u := b.iso a F d i
  let w : FullDom.lift (b.act a F d i) (fun v => t v i) ≅ FullDom.lift (b.point F d i) (fun v => e v i) :=
    NatIso.ofComponents
      (fun v => ⟨(u.app v).inv,(u.app v).hom,(u.app v).inv_hom_id,(u.app v).hom_inv_id⟩)
      (fun f => u.inv.naturality f)
  exact Test.Reading.acyclic_tot_iso (Functor.isoWhiskerRight w R.eval) h

lemma wave_raise [Preadditive C] [Linear ℚ C] [F.Additive] [MoritaLaw] (Y : (cpx C).Obj)
    (k : R.Basic) (h : R.Bad ((map F).obj Y)) :
    ∃ v ≠ ⊥, ∀ R' : S.test.Reading D,
      R'.Matches F (FullDom.lift ((b.wave F d).obj v) (e v) ⋙ R.eval) →
      R'.Bad ((map F).obj Y) := by
  let W : Vtx n ⥤ (C ⥤ S.test.Packet) := b.wave F d
  let K := lift₂ R W e ⋙ (Functor.whiskeringRight ..).obj R.eval
  have wi (v) : (W.obj v).Additive := inferInstanceAs ((b.wave F d).obj v).Additive
  have inst (v) : (K.obj v).Additive :=
    inferInstanceAs (FullDom.lift (W.obj v) (e v) ⋙ R.eval).Additive
  have m : R.Matches (W.obj ⊥) (K.obj ⊥) := ⟨_,⟨Iso.refl _⟩⟩
  have z := (m.bad_iff Y).mp (bad_of_iso _ h (b.base a F d Y).some (fun i => e ⊥ (Y.cell i)))
  by_contra g
  apply z
  refine Cube.of_others Y K thick_acyclic.toStable (fun i =>
    wave_clear R b a F d e t k (Y.cell i)) (fun v hv => ?_)
  by_contra w
  refine g ⟨v,hv,fun R' i => ?_⟩
  exact ((show R'.Matches F (K.obj v) from i).bad_iff Y).mpr w

end Reading

variable {p : S.Packet} {x : Context M Idle} {A : Addr I}

abbrev advance (x : Context M Idle) (p : S.Packet) : Context M Idle :=
  { x with pre := x.pre * p.val }

lemma advance_ok (h : x.OK S.s) (u : x.Use S.s (tokens p))
    (g : Parcel M S.s S.w.roles p.val) : (advance x p).OK S.s where
  stamp := h.stamp
  parcel := h.parcel.mul g.free u.1
  before := (h.before.union u.2).mono (h.parcel.clean.use_mul (clean p))

lemma advance_cheap (a : S.Ideal) (h : S.Cheap x) (u : x.Use S.s (tokens p))
    (g : Parcel M S.s S.w.roles p.val) : S.Cheap (advance x p) :=
  ⟨advance_ok h.toOK u g, h.preOK.mul (ok p) a u.1, h.stampUses,h.policy⟩

lemma advance_use (h : x.OK S.s) (u : x.Use S.s A) (d : Away S.s (tokens p) A) :
    (advance x p).Use S.s A :=
  ⟨(((Away.symm u.1).join d.symm).of (h.parcel.clean.use_mul (clean p))).symm,u.2⟩

lemma advance_w (p q : S.Packet) :
    ((advance x p).sheet * q.val).tag.width =
      (x.sheet * q.val).tag.width + p.val.tag.width := by
  change _ + (_ + _) + _ = (_ + _ + _) + _
  rw [← add_assoc, add_right_comm _ p.val.tag.width]

private lemma high {q : S.Packet} (w : S.spot x q) (h : 0 ≤ p.val.tag.width) :
    S.F.White ((x.sheet * q.val).tag.width + p.val.tag.width) := by
  refine ⟨w.white.supports.add (broad p).approaches.supports, add_nonneg w.white.nonneg h, ?_⟩
  intro r hr
  obtain ⟨k,g⟩ := w.white.positive r hr
  exact ⟨k, add_pos_of_pos_of_nonneg g (h _)⟩

variable [Serre.Available.{0}] {C : Type} [SmallCategory C]

open Upper.Rebracket in
private lemma matches_advance (c : S.Scans) (h : x.OK S.s) (h' : (advance x p).OK S.s)
    (F : C ⥤ S.Packet) (d : ∀ i, Compatible p (F.obj i))
    (w : ∀ i, S.spot x (F.obj i)) (n : 0 ≤ p.val.tag.width)
    (v : ∀ i, (c.read h).dom (pair (d i))) :
    (c.read h').Matches F (FullDom.lift (acted F d) v ⋙ (c.read h).eval) := by
  have t (i) : (c.read h').dom (F.obj i) :=
    ⟨advance_use h (w i).use (apart (d i)), by rw [advance_w]; exact high (w i) n⟩
  refine ⟨t,⟨NatIso.ofComponents (fun i =>
    seeIso (c.fit h' (t i)) (c.fit h (v i))
      (hom_inv x.stamp.batch x.pre.box p.val.box _) (inv_hom ..)) (fun {i j} f => ?_)⟩⟩
  change S.arrow _ (F.map f) ≫ _ = _ ≫ S.arrow _ (whisk _ _ (F.map f))
  have g := S.book.go_rep (F.map f)
  rw [← S.book.arrow_rep (F.map f), whisk_arrow _ _ g, arrow_of g, arrow_of (go_wl g _)]
  exact see_square (c.fit h' (t i)) (c.fit h' (t j))
    (c.fit h (v i)) (c.fit h (v j)) (natural ..).symm

namespace Lift

variable {n : ℕ} {X : Board M Idle n} (l : S.Lift X A)

abbrev obj (v) := l.toBooster.L.obj v

lemma advance (c : S.Scans) (a : S.Ideal) [MoritaLaw]
    {Y : S.test.Tw.Obj} (h : x.OK S.s)
    (bad : ¬ S.Reads Y x)
    (u : x.Use S.s A)
    (fresh : ∀ i, Away S.s A (tokens (Y.cell i))) :
    ∃ v ≠ ⊥, ¬ S.Reads Y (Stock.advance x (l.obj v)) := by
  let F := FullDom.inc (· ∈ Set.range Y.cell)
  have d (v i) : Compatible (l.obj v) (F.obj i) := by
    have t : Away S.s A (tokens (F.obj i)) := by
      obtain ⟨j,e⟩ : F.obj i ∈ Set.range Y.cell := i.ok
      rw [← e]; exact fresh j
    exact compat a (t.symm.of (l.inside v)).symm
  rw [c.reads h, not_not] at bad
  have w (i) : S.spot x (F.obj i) := by
    obtain ⟨j,e⟩ : F.obj i ∈ Set.range Y.cell := i.ok
    rw [← e]; exact bad.choose j
  have use (v) : x.Use S.s (tokens (l.obj v)) := u.mono (l.inside v)
  have e (v i) : S.spot x (pair (d v i)) := by
    refine ⟨((use v).union (w i).use).mono (pair_in _), ?_⟩
    change S.F.White (_ + (_ + _))
    rw [←add_assoc, add_right_comm]
    exact high (w i) (p := l.obj v) (l.width v)
  have t (v i) : S.spot x (pair (swap a (d v i))) := by
    refine ⟨((w i).use.union (use v)).mono (pair_in _), ?_⟩
    change S.F.White (_ + (_ + _))
    rw [← add_assoc]
    exact high (w i) (p := l.obj v) (l.width v)
  obtain ⟨v,hv,b⟩ := wave_raise (c.read h) l.toBooster a F d e t
    (scope _ Y (fun i => ⟨i,rfl⟩)) (c.basic h) bad
  refine ⟨v,hv,?_⟩
  have ok := advance_ok h (use v) (l.parcel v)
  rw [c.reads ok, not_not]
  exact b _ (matches_advance c h ok F (d v) w (l.width v) (e v))

end Lift

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

/-!
# Positive resolution by a single giant booster
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG cpx Lab

lemma wide_white {x y : Col → ℚ} {F : Face} (h : F.White x) (s : F.supports y)
    (d : ∀ i : F, x i ≤ y i) : F.White y := by
  have t (i) : x i ≤ y i := by
    by_cases e : i ∈ F
    · exact d ⟨i,e⟩
    rw [h.supports i e, s i e]
  refine ⟨s,h.nonneg.trans t,?_⟩
  intro r hr
  obtain ⟨k,g⟩ := h.positive r hr
  exact ⟨k,g.trans_le (t _)⟩

abbrev label (p : S.Packet) : S.F → ℝ := qr (S.test.label p)

private lemma wide {x : Context M Idle} (h : x.OK S.s) {p q r : S.Packet} (w : S.spot x p)
    (d : S.test.cone.Pos (label q - label p + label r)) :
    S.F.White ((advance x r).sheet * q.val).tag.width := by
  rw [advance_w]
  refine wide_white w.white
    ((h.marked.approaches.supports.add (broad q).approaches.supports).add
      (broad r).approaches.supports) (fun i => ?_)
  have e : (0:ℚ) ≤ q.val.tag.width i - p.val.tag.width i + r.val.tag.width i := by
    exact_mod_cast (show (0:ℝ) ≤ (q.val.tag.width i:ℝ) - (p.val.tag.width i:ℝ) +
      (r.val.tag.width i:ℝ) from (d i).le)
  change _ + p.val.tag.width i ≤ _ + q.val.tag.width i + _
  rw [add_assoc]
  apply add_le_add le_rfl
  linarith only [e]

variable [Serre.Available.{0}]

structure Safe (S : Stock M) : Prop where
  basic : S.E.Basic
  ideal : S.Ideal
  spire : S.Spire
  scan : S.Scans

namespace Safe

variable (h : S.Safe)

include h

lemma resolves [RoofLaw] : S.test.Resolves := Stock.resolves h.basic h.ideal h.spire

/-- Pre-reserve to permit advancement of a bad context until its domain covers L.
Can retain cheapness and compatibility with any other desired reserve. -/
lemma reserve [MoritaLaw] (Y : S.test.Tw.Obj)
    (L : Set S.Packet) (k : L.Finite) {W} (u : S.Used W) :
    ∃ R, S.Holds R ∧
      ∀ x : Context M Idle, x.OK S.s → x.Use S.s R → x.Use S.s W → ¬ S.Reads Y x →
        ∃ (y : Context M Idle) (b : y.OK S.s), (h.scan.read b).Bad Y ∧
          (∀ p ∈ L, S.spot y p) ∧ y.Use S.s W ∧ (S.Cheap x → S.Cheap y) := by
  obtain ⟨B,b,i⟩ := hold_set h.ideal (L ∪ Set.range Y.cell)
    (k.union (Set.finite_range _))
  obtain ⟨_,X,A,l,g,d⟩ := lift h.basic h.ideal h.spire (b.used.union u)
    ((k.prod (Set.finite_range Y.cell)).image (fun qr => label qr.1 - label qr.2))
  refine ⟨_, l.holds.join h.ideal b, ?_⟩
  intro x t f w z
  have fa : x.Use S.s A := f.mono (In.left _ _ (s := S.s))
  have gb : Away S.s A B := g.of (.left ..)
  obtain ⟨v,hv,no⟩ := l.advance h.scan h.ideal t z fa
    (fun j => gb.of (i _ (.inr ⟨j,rfl⟩)))
  have inside : In S.s (tokens (l.obj v)) A := l.inside v
  have use : x.Use S.s (tokens (l.obj v)) := fa.mono inside
  have ok := advance_ok t use (l.parcel v)
  rw [h.scan.reads ok,not_not] at no
  refine ⟨_,ok,no,?_,advance_use (p := l.obj v) t w ((g.of (.right ..)).symm.of inside).symm,
    fun c => advance_cheap h.ideal c use (l.parcel v)⟩
  rw [h.scan.reads t,not_not] at z
  obtain ⟨cover,fail⟩ := z
  have idx : Nonempty Y.idx := by
    by_contra ne
    exact fail (fun _ => ((h.scan.read t).reads_iff cover).mp
      ((h.scan.read t).reads_of_gap cover (fun j => (ne ⟨j⟩).elim)))
  obtain ⟨j⟩ := idx
  intro q hq
  refine ⟨?_, wide (r := l.obj v) t (cover j)
    (d _ ⟨(q,Y.cell j), ⟨hq, ⟨j,rfl⟩⟩,rfl⟩ v hv)⟩
  exact (advance_use (p := l.obj v) t (f.mono (In.right A B (s := S.s))) (gb.symm.of inside).symm).mono
    (i q (.inl hq))

lemma resolution [MoritaLaw] (Y : S.test.Tw.Obj) (z : S.test.null Y) :
    ∃ R, S.Used R ∧ S.policy R ∧
      ∀ x : Context M Idle, x.OK S.s → x.Use S.s R → S.Reads Y x := by
  obtain ⟨L,k,u⟩ := S.test.finite_for_reading (D := S.reader.heart.C) Y z
  obtain ⟨R,r,v⟩ := h.reserve Y L k Usage.empty
  refine ⟨R,r.used,r.policy,fun x t f => ?_⟩
  by_contra no
  obtain ⟨y,b,⟨_,fail⟩,cover,_⟩ := v x t f x.use_empty no
  obtain ⟨_,g⟩ := u (h.scan.read b) (h.scan.basic b) cover
  exact fail g

lemma floats [MoritaLaw] {Y : S.test.Tw.Obj} (z : S.test.null Y) : S.Floats Y := by
  obtain ⟨_,u,_,g⟩ := h.resolution Y z
  exact ⟨_,u,fun x c => g x c.toOK⟩

lemma move [RoofLaw] {X Y} (f : X ⟶ Y) (i : IsIso (S.test.q.h.map f))
    (fl : S.Floats X) : S.Floats Y := by
  obtain ⟨Z,z,g,u⟩ := S.test.witness_unit f i
  obtain ⟨A,a,v⟩ := fl
  obtain ⟨B,b,w⟩ := h.floats z
  obtain ⟨R,r,t⟩ := h.reserve Y (Set.range X.cell) (Set.finite_range _)
    (W := together A B) (a.union b)
  refine ⟨together R (together A B),r.used.union (a.union b),fun x c d => ?_⟩
  by_contra no
  obtain ⟨y,e,⟨dy,fail⟩,cover,f,q⟩ := t x c.toOK
    (d.mono (In.left (s := S.s) _ _)) (d.mono (In.right (s := S.s) _ _)) no
  have dx : Cover X (h.scan.read e).dom := fun j => cover _ ⟨j,rfl⟩
  have dz := (g _).mpr ⟨dx,dy⟩
  have vx := (h.scan.reads e X).mp (v y (q c) (f.mono (In.left (s := S.s) _ _)))
  have vz := (h.scan.reads e Z).mp (w y (q c) (f.mono (In.right (s := S.s) _ _)))
  have ac : Acyclic ((h.scan.read e).apply X dx) := by_contra fun o => vx ⟨dx,o⟩
  exact fail fun k => ((h.scan.read e).reads_iff dy).mp
    ((u (h.scan.read e) dz (by_contra fun o => vz ⟨dz,o⟩) k).mp ⟨dx,ac k⟩)

end Safe

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
