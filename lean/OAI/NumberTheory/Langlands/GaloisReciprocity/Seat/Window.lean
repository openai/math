module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
public import OAI.NumberTheory.Langlands.SpCylAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Width
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Peel calculus in a specialized aperture
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} {S : Seat R K}

namespace PeelFiber
open Arith

variable {p : Nat.Primes}

/-! ## Window fiber -/

section Spec
variable {v : R.Place} (s : Specialization v) [s.Good]

theorem localRect [RedSpTensor] (a b : ℝ) (A B : R.Bundle)
    (p : A.Cut) (q : B.Cut) :
    s.sp a b (A.tensor B) (p.tensor q) =
      (v.redTensor a b).rect (X := A) (Y := B) (s.sp a b A p) (s.sp a b B q) := by
  have hl : s.sp a b (A.tensor B) (p.tensor ⊤) =
      (v.redTensor a b).cyl (X := A) B (s.sp a b A p) := by
    have h := s.ppSp_cyl a b B (A := A) p
    erw [R.genTensor_cyl] at h
    rw [Sb.tensor_top]
    exact h
  erw [s.sp_rect, hl, s.sp_top_tensor, TensorPP.rect, v.redTensor_lcyl]
  rfl

end Spec

section
variable [SpCylAPI] [EvalRank] [RedSpTensor]

theorem window_valid (S : Seat R K) [(S.P.spec p).Good]
    (z : (S.P.place p).Eval) (a b : ℝ) :
    (window S z a b).Valid (width a b) where
  nonneg := le_max_right ..
  mono := z.redLen_mono a b
  top A := (S.P.spec p).sp_top a b A
  sp_mono A := (S.P.spec p).sp_mono a b A
  len_sp A p := z.len_sp _ a b A p
  sp_map e p := ((S.P.spec _).spMap a b).sp_map_iso e p
  sp_rect A B x y := localRect (S.P.spec p) a b A B x y
  len_rect A B x y := by
    change z.len (Sb.obj (((S.P.place p).redTensor a b).rect (X := A) (Y := B) _ _)) = _
    erw [TensorPP.rect, Place.redTensor_lcyl]
    exact (SpCylAPI.family (S.P.spec p) a b A B).left.len_inf z x y

theorem window_series {P : S.Peeler} (hs : S.Fitted) (h : P.Valid)
    (hp : p ∈ S.m.retained) (z : (S.P.place p).Eval) (a b : ℝ) :
    (window S z a b).Series P (width a b) := by
  let := hs.phase.tape.places.spec (hs.phase.subset hp)
  intro d e he hd
  exact ⟨hs, h he hd, he, hd, window_valid S z a b,
    fun n => ((h he hd).seam n).window_cross hs hp z a b⟩

end

/-! ## Markers -/

open OrderDual

theorem lcyl_prefix (v : R.Place) (a b u : ℝ) (A C : R.Bundle) :
    (v.redTensor a b).lcyl (Y := C) A ((v.slide a b u b C.obj).pull ⊥) =
      (v.slide a b u b (A.tensor C).obj).pull ⊥ := by
  have he : (tLeft A.obj).Exact := R.exact_left' _ A.isBundle.detectInto
  erw [Place.redTensor_lcyl, Mor.pull_bot, he.sub_ker, ← IsoA.pull_eq_push]
  change (tAssoc A.obj C.obj _).hom.pull (A.obj ◁ₐ C.obj ◁ₐ _).ker = _
  rw [← Mor.ker_seq, ← tAssoc_nat, tMap_aid, Mor.ker_seq, IsoA.hom_monic _ |>.ker]
  rfl

theorem mark_static (S : Seat R K) (p : Nat.Primes) (C : R.Bundle) (w a b u : ℝ) :
    (S.mark C w p a b u).ofDual =
      ((S.P.place p).redTensor a b).lcyl (Y := C) (S.t.T w)
        (((S.P.place p).slide a b (max a (b - u)) b C.obj).pull ⊥) :=
  (lcyl_prefix ..).symm

/-! ## Bridge to API -/

open Peeler

variable {P : S.Peeler} {F : Profile K.G} {C : R.Bundle}
variable {z : (S.P.place p).Eval} {a b : ℝ}

theorem loc_rel {x y : ∀ u, S.Acut C u p a b} :
    P.LRel F z x y ↔
      (window S z a b).Rel P F C (fun u => (x u).ofDual) (fun u => (y u).ofDual) :=
  Iff.rfl

section
variable (z)

set_option backward.isDefEq.respectTransparency.types false in
theorem loc_len {u} (x : S.Acut C u p a b) :
    elen z x =
      (window S z a b).len (X := S.ET C u) ⊤ -
      (window S z a b).len (X := S.ET C u) x.ofDual :=
  congrArg (· - _) (z.len_top_aux ((S.P.place p).isLocal_red a b (S.ET C u))).symm

set_option backward.isDefEq.respectTransparency.types false in
theorem loc_gap {u} (x y : S.Acut C u p a b) :
    elen z x - elen z (x ⊓ y) =
      (window S z a b).len.gap (X := S.ET C u) y.ofDual x.ofDual := by
  rw [loc_len, loc_len, sub_sub_sub_cancel_left, RawPP.Length.gap_eq, sup_comm]
  rfl

theorem lcalculus
    (s : ∀ a b, (window S z a b).Series P (width a b)) : P.LCalculus z where
  rank h _ hε := by
    filter_upwards [(s _ _).rank (loc_rel.mp h) hε] with e he
    rw [loc_gap, loc_len]
    exact he
  sup h h' := loc_rel.mpr ((s _ _).inf (loc_rel.mp h) (loc_rel.mp h'))
  inf h h' := loc_rel.mpr ((s _ _).sup (loc_rel.mp h) (loc_rel.mp h'))
  mono := by
    intro F C a b x y x' y' h hx hy
    rw [loc_rel] at h ⊢
    apply (s _ _).mono h
    · filter_upwards [hx] with u hu
      exact (loc_gap z (x' u) (x u)).symm.le.trans (sub_nonpos.mpr hu)
    · filter_upwards [hy] with u hu
      exact (loc_gap z (y u) (y' u)).symm.le.trans (sub_nonpos.mpr hu)
  sp h a b := loc_rel.mpr ((s a b).sp (gen_rel.mp h))
  static F C a b U := loc_rel.mpr ((s a b).static F C U)
  mark F C a b u := by
    simp only [loc_rel, mark_static]
    exact (s a b).static F C _

end

end PeelFiber
open Arith PeelFiber

public theorem provePeel [SpCylAPI] [EvalRank] [RedSpTensor] [HaveTapeRank] : PeelAPI where
  rules hs hp he hd := (generic_test hs.fitted hp he hd).rules
  calculus hs hp := (generic_series hs.fitted hp).calculus
  lcalculus hs hp _ ok z := lcalculus z (window_series hs.fitted hp ok z)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
