module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Finale.Gig.Response
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpSat
import OAI.NumberTheory.Langlands.SatMonoReduce
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic

/-!
# Pitch readings through the scalar slot evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Finale.Gig
open ArithmeticIntersections Fwd Pose _root_.MeasureTheory Set
open scoped Ac InnerProductSpace Topology
open Arith

variable (g : Gig)

abbrev Frame := g.t.Frame g.L

def spot (B : g.Frame) (w : ℝ) :
    BoundedLatticeHom g.D.S.Single (g.T.S B w).Cut :=
  cellHom ((g.s.generic B w).comp g.D.sf.toHom) Packet.Mat.one

def glyph (x : g.D.S.Single) : Glyph g.t g.T := fun B w => g.spot B w x

lemma pure (x : g.D.S.Single) : (g.glyph x).Pure .full :=
  g.laws.warm.pure (a := Packet.Mat.one) (g.D.sf x)

lemma cheap (x : g.D.S.Single) : (g.glyph x).Cheap .full g.T.mult :=
  g.laws.warm.cheap (a := Packet.Mat.one) (g.D.sf x)

lemma spot_rk (B w x) : rk (g.spot B w x) = rk x * B.val.mass := by
  have h := g.laws.rank (g.D.sf x) B w
  have e : rk (g.D.sf x) = rk x := g.D.sf.len_app x
  rw [g.one, one_mul, e] at h
  exact h

def dry (B : g.Frame) (w : ℝ) (x : g.D.S.Single) : (g.T.T w).Cut :=
  (g.T.evG B w).push (g.spot B w x)

variable {B C : g.Frame} {w u : ℝ}

lemma dry_rk (hw : B.val.mass < w) (x) :
    rk (g.dry B w x) = rk x * B.val.mass :=
  ((Langlands.len g.B.R.G).sb_push_monic (g.tv.evG_monic hw) _).trans (g.spot_rk ..)

lemma dry_mono (hw : 0 ≤ w) (h : B ≤ C) (x) :
    g.dry B w x ≤ g.dry C w x := by
  have m := (g.pure x).restrict (w := w) trivial trivial h
  unfold dry
  rw [← g.tv.res_evG (show B.val ≤ C.val from h) hw, Mor.seq_push]
  apply Mor.push_mono
  exact (Mor.gc _ _ _).mpr m.ge

lemma dry_rad (p : Nat.Primes) (hu : 0 ≤ u) (hw : u ≤ w) (x) :
    (g.T.radTG p u w).push (g.dry B w x) = g.dry B u x := by
  have m := (g.pure x).stable p (B := B) trivial trivial hw
  unfold dry
  rw [← Mor.seq_push, g.tv.ev_radTG _ _ hu hw, Mor.seq_push]
  exact congrArg _ m

lemma dry_top : g.dry B w ⊤ = (g.T.evG B w).range := by
  rw [dry, map_top, Mor.push_top]

lemma dry_image (hw : B.val.mass < w) : g.voice.Image (g.dry B w) := by
  apply finite_image g.ms
  · rw [dry, map_bot, Mor.push_bot]
  · intro x y
    unfold dry
    rw [map_inf, (g.tv.evG_monic hw).push_inf]
  · intro x y
    unfold dry
    rw [map_sup, Mor.push_sup]

variable (p : g.t.good)

def ink (x : g.D.S.Single) : Ink g.t g.T p := fun i B w a b =>
  g.s.joint p (g.D.read p i x) B w a b

lemma ink_for (x) : (g.ink p x).For .full (g.glyph x) :=
  g.laws.warm.for_ink p (a := Packet.Mat.one) x

def wet (B : g.Frame) (w r : ℝ) (x : (g.D.wheel p).Single) :
    Sb (g.B.P.reduce p 0 r (g.T.T w).obj) :=
  ((g.B.P.reduce p 0 r).map (g.T.ev B w)).push (g.wheel p B w r x)

variable {r : ℝ}

lemma wet_bot : g.wet p B w r ⊥ = ⊥ := by
  rw [wet, map_bot, Mor.push_bot]

lemma wet_image {A : Type} [Finite A] [MeasurableSpace A]
    (hw : B.val.mass < w) (ms : ∀ s : Set A, MeasurableSet s)
    (m : PMeter (g.D.wheel p).Single A) : m.Image (g.wet p B w r) := by
  apply finite_image ms _ _ (g.wet_bot p)
  · intro x y
    have h : ((g.B.P.reduce p 0 r).map (g.T.ev B w)).Monic :=
      (g.tv.ev_sat hw).reduce_monic _ _ _
    unfold wet
    rw [map_inf, h.push_inf]
  · intro x y
    unfold wet
    rw [map_sup, Mor.push_sup]

lemma sp_dry (hw : B.val.mass < w) (hr : 0 ≤ r) (x) :
    g.B.P.sp p 0 r (g.T.T w) (g.dry B w x) = g.wet p B w r (g.D.read p 0 x) := by
  have := g.tv.places.spec (mem_univ p.val)
  refine ((g.B.P.spec p).push_sp_sat 0 r (g.T.S B w) _ (g.tv.ev_sat hw) (g.glyph x B w)).symm.trans ?_
  exact congrArg _ ((g.ink_for p x).zero trivial hr).symm

lemma wet_mono (hw : 0 ≤ w) (hr : 0 ≤ r) (h : B ≤ C) (i : ℤ) (x) :
    g.wet p B w r (g.D.read p i x) ≤ g.wet p C w r (g.D.read p i x) := by
  have e := (g.ink_for p x).restrict i (w := w) trivial trivial h hr
  unfold wet
  rw [← g.tv.res_ev (show B.val ≤ C.val from h) hw, AF.map_seq, Mor.seq_push]
  exact Mor.push_mono _ ((Mor.gc _ _ _).mpr e.ge)

lemma wet_cross (hw : 0 ≤ w) {j : ℤ} (h : Cross p j C.val B.val 0 r) (i : ℤ) (x) :
    g.wet p B w r (g.D.read p i x) ≤ g.wet p C w r (g.D.read p (i+j) x) := by
  have e := (g.ink_for p x).cross i (w := w) (B := C) (C := B) trivial trivial h
  unfold wet
  rw [← g.tv.cross_ev h hw, Mor.seq_push]
  exact Mor.push_mono _ ((Mor.gc _ _ _).mpr e.ge)

lemma wet_lens (hw : 0 ≤ w) {j : ℤ} (h : Lens p j B.val C.val r) (i : ℤ) (x) :
    g.wet p B w r (g.D.read p i x) ≤ g.wet p C w r (g.D.read p (i-j) x) := by
  let J := shifted p j B.val.band
  have jl : J.len = B.val.band.len := B.val.band.shift_len _
  let D : g.Frame := ⟨⟨J, C.val.age, C.val.pos⟩, jl.trans_lt B.2⟩
  have dc : D ≤ C := ⟨h.band, le_rfl⟩
  have hd : Cross p (-j) D.val B.val 0 r :=
    ⟨by
      change _ = (B.val.band.shift _).shift _
      rw [← FBand.shift_add, Int.cast_neg, neg_mul, add_neg_cancel, FBand.shift_zero],
    h.age, h.pos.le, by
      rw [sub_zero]
      refine h.le.trans (le_of_eq ?_)
      unfold aperture crossDepth
      change _ = (C.val.age - _) * _ * min (shifted p j B.val.band).lower _
      rw [min_comm, mul_right_comm]⟩
  exact (g.wet_cross p hw hd i x).trans (g.wet_mono p hw h.pos.le dc _ _)

lemma wet_zero (e : g.Eval p) (hr : 0 ≤ r) {U}
    (h : U ≤ g.wet p B w r ((g.chord p 1).cell {z | g.K z.1 z.2 ≠ g.response p e})) :
    e.len U.obj = 0 := by
  let f := (g.B.P.reduce p 0 r).map (g.T.ev B w)
  let y := g.wheel p B w r ((g.chord p 1).cell {z | g.K z.1 z.2 ≠ g.response p e})
  have s := (g.B.P.place p).isLocal_reduce 0 r (g.T.S B w).obj
  have t := (g.B.P.place p).isLocal_reduce 0 r (g.T.T w).obj
  have eq := e.subrank_exchange s t f y ⊥
  have ey : e.subrank s y = 0 := g.wheel_zero p e B w hr
  rw [sup_bot_eq, e.subrank_bot, add_zero, ey] at eq
  apply le_antisymm _ (e.len_nonneg _)
  exact ((e.subrank t).mono h).trans
    ((le_add_of_nonneg_right (e.len_nonneg _)).trans_eq eq)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Finale.Gig
