module

public import OAI.NumberTheory.Transcendence.Deep.Hurwitz.Frame
public import OAI.NumberTheory.Transcendence.Deep.CDGA.Eps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# The PD cylinder

Adjoin one divided power variable X and its differential, both in
filtration 1. We will use the resulting cylinder to connect 0 to any
specified element of J.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Hurwitz

open Tray GA.Eps

namespace Cylinder

/-- Adjoin ε of degree one corresponding to dX. -/
abbrev raw (T : Frame) := (frame T).toGA.Eps odd_one

variable {T : Frame}

def diff (T : Frame) : raw T →+ raw T where
  toFun x := pair (frame T) odd_one
    ((frame T).d (re x))
    (@HSub.hSub (Hurwitz T) (Hurwitz T) (Hurwitz T) inferInstance (D (re x)) ((frame T).d (im x)))
  map_zero' := GA.Eps.ext (map_zero _) (by rw [im_pair, re_zero, im_zero, map_zero, map_zero,
    sub_self])
  map_add' x y := by
    apply GA.Eps.ext (map_add _ _ _)
    rw [im_add, im_add, im_pair, im_pair, im_pair, re_add, map_add, map_add]
    exact add_sub_add_comm ..

lemma re_diff (x : raw T) : re (diff T x) = (frame T).d (re x) := rfl

lemma im_diff (x : raw T) :
    im (diff T x) =
      @HSub.hSub (Hurwitz T) (Hurwitz T) (Hurwitz T) inferInstance (D (re x)) ((frame T).d (im x)) := rfl

abbrev dg (T : Frame) : CDGA where
  toGA := raw T
  d := diff T
  d_mem {i x} hx := by
    rw [GA.Eps.mem_deg] at hx ⊢
    refine ⟨(frame T).d_mem hx.1, ?_⟩
    rw [im_diff, add_sub_cancel_right]
    refine sub_mem (D_mem_deg hx.1) ?_
    have h := (frame T).d_mem hx.2
    rwa [sub_add_cancel] at h
  d_mul x y := by
    refine GA.Eps.ext ((frame T).d_mul _ _) ?_
    simp -proj -index only [im_add, im_mul, im_diff, re_diff, re_mul, im_sign, re_sign, GA.sign_sign,
      D_mul, map_add, CDGA.d_mul, CDGA.d_sign, sub_mul, mul_sub, neg_mul]
    noncomm_ring
  d_sign x := by
    refine GA.Eps.ext ((frame T).d_sign _) ?_
    rw [im_diff, im_neg, im_sign, im_sign, re_sign, im_diff, D_sign, map_neg, CDGA.d_sign,
      neg_neg, neg_neg, map_sub]
  d_d x := by
    refine GA.Eps.ext ((frame T).d_d _) ?_
    rw [im_diff, im_diff, re_diff, map_sub, CDGA.d_d, sub_zero, D_d, sub_self, im_zero]

def InFil (i : ℕ) (x : raw T) : Prop :=
  re x ∈ (frame T).F i ∧ im x ∈ (frame T).F (i-1)

lemma inFil_zero (x : raw T) : InFil 0 x := ⟨subgroup_zero _, subgroup_zero _⟩

lemma inFil_mul {i j} {x y : raw T} (hx : InFil i x) (hy : InFil j y) :
    InFil (i+j) (x * y) :=
  ⟨(frame T).F_mul hx.1 hy.1,
   add_mem
     ((frame T).F_anti (by omega : i+j-1 ≤ i+(j-1))
       ((frame T).F_mul (((frame T).F i).sign_mem hx.1) hy.2))
     ((frame T).F_anti (by omega : i+j-1 ≤ i-1+j) ((frame T).F_mul hx.2 hy.1))⟩

def fil (T : Frame) (i : ℕ) : (dg T).DGIdeal where
  carrier := {x | InFil i x}
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  neg_mem' hx := ⟨neg_mem hx.1, neg_mem hx.2⟩
  sign_mem' hx := ⟨((frame T).F _).sign_mem hx.1, neg_mem (((frame T).F _).sign_mem hx.2)⟩
  mul_mem_left' a _ hx := by
    simpa only [zero_add, Set.mem_ofPred_eq] using inFil_mul (inFil_zero a) hx
  mul_mem_right' a _ hx := by
    simpa only [add_zero, Set.mem_ofPred_eq] using inFil_mul hx (inFil_zero a)
  d_mem' hx := ⟨((frame T).F _).d_mem hx.1, sub_mem (D_mem_F hx.1) (((frame T).F _).d_mem hx.2)⟩

def eqv (T : Frame) : (dg T).deg0 ≃+* (frame T).deg0 :=
  deg0Equiv odd_one (frame T).nonneg zero_lt_one

lemma re_eqv (x : (dg T).deg0) : re (hk := odd_one) x.val = (eqv T x).val := rfl

lemma im_deg0 (x : (dg T).deg0) : im (hk := odd_one) x.val = 0 :=
  im_eq_zero (frame T).nonneg zero_lt_one x.property

lemma mem_eqv (i : ℕ) (x : (dg T).deg0) :
    x ∈ (fil T i).deg0 ↔ eqv T x ∈ ((frame T).F i).deg0 :=
  and_iff_left (show im (hk := odd_one) x.val ∈ (frame T).F (i-1) by rw [im_deg0]; exact zero_mem _)

lemma eqv_symm_map : (frame T).J.map (eqv T).symm = (fil T 1).deg0 := by
  have : (frame T).J = (fil T 1).deg0.comap (eqv T).symm :=
    Ideal.ext fun a => by rw [Ideal.mem_comap, mem_eqv, RingEquiv.apply_symm_apply]
  rw [this, Ideal.map_comap_of_surjective _ (eqv T).symm.surjective]

def divided (T : Frame) : DividedPowers (fil T 1).deg0 :=
  DividedPowers.ofRingEquiv eqv_symm_map (frame T).pd

lemma eqv_divided (n) (x) :
    eqv T (divided T n x) = (frame T).pd n (eqv T x) :=
  (eqv T).apply_symm_apply _

abbrev obj (T : Frame) : Frame where
  toCDGA := dg T
  nonneg := GA.Eps.nonneg (hk := odd_one) (frame T).nonneg zero_le_one
  F := fil T
  F_zero := top_unique (fun x _ => inFil_zero x)
  F_anti := fun _ _ h _ hx =>
    ⟨(frame T).F_anti h hx.1, (frame T).F_anti (Nat.sub_le_sub_right h 1) hx.2⟩
  F_mul := inFil_mul
  deg_F {i x} hx := by
    cases i with
    | zero => exact inFil_zero x
    | succ i =>
      rw [GA.Eps.mem_deg] at hx
      exact ⟨(frame T).deg_F hx.1, (frame T).deg_F_of_le (by omega) hx.2⟩
  shadow x := by
    obtain ⟨a, ha⟩ := (frame T).shadow (re (hk := odd_one) x)
    exact ⟨(eqv T).symm a, ha, subgroup_zero _⟩
  pd := divided T
  F_dpow n hi h := by
    rw [mem_eqv] at *
    rw [eqv_divided]
    exact (frame T).F_dpow n hi h
  d_dpow n x h := by
    rw [mem_eqv] at h
    change diff T (divided T _ x).val = (divided T _ x).val * diff T x.val
    apply GA.Eps.ext (hk := odd_one)
    · rw [re_diff, re_mul, re_diff, re_eqv, re_eqv, re_eqv, eqv_divided, eqv_divided]
      exact (frame T).d_dpow n h
    · rw [im_diff, im_mul, im_diff, im_deg0, im_deg0, im_deg0, map_zero, sub_zero, sub_zero,
        zero_mul, add_zero, re_eqv, re_eqv, re_eqv, eqv_divided, eqv_divided,
        (frame T).sign_deg0]
      exact D_dpow ..

def base (T : Frame) : T.Hom (obj T) where
  toGA := (inc _ odd_one).comp (cFrame T).toGA
  map_d x := by
    let c := cFrame T
    change (inc _ odd_one).f (c.f _) = diff T ((inc _ odd_one).f (c.f _))
    refine GA.Eps.ext (c.map_d _) ?_
    rw [im_inc, im_diff, im_inc, map_zero, sub_zero]
    exact (D_C x).symm
  map_F h := ⟨(cFrame T).map_F h, zero_mem _⟩
  map_dpow n _ h := by
    apply (eqv T).injective
    refine Eq.trans ?_ (eqv_divided n _).symm
    exact (cFrame T).map_dpow n h

variable (z : T.J)

lemma dz_deg : T.d z.val ∈ T.deg 1 := T.d_mem z.val.property

def pointGA : GA.Hom (obj T) T :=
  lift odd_one (eval z) _ (dz_deg z)

lemma pointGA_f (x : raw T) :
    (pointGA z).f x = (eval z).f (re x) + T.d z.val * (eval z).f (im x) := rfl

lemma pointGA_f0 (x : (obj T).deg0) :
    (pointGA z).f0 x = (eval z).f0 (eqv T x) := by
  apply GA.Piece.ext
  refine (pointGA_f z x.val).trans ?_
  rw [im_deg0, map_zero, mul_zero, add_zero]
  rfl

def point : (obj T).Hom T where
  toGA := pointGA z
  map_d x := by
    change (pointGA z).f (diff T _) = _
    rw [pointGA_f, pointGA_f, re_diff, im_diff,
      map_add, T.d_mul, T.d_d, T.sign_deg_one (dz_deg z), d_eval, d_eval, map_sub,
      neg_mul, mul_add, ← mul_assoc (T.d z.val) (T.d z.val),
      T.mul_self_odd odd_one (dz_deg z), zero_mul, zero_mul, mul_sub]
    abel
  map_F {i x} h := by
    rw [pointGA_f]
    exact add_mem (eval_F z h.1) (T.F_anti (by omega : i ≤ 1+(i-1))
      (T.F_mul (T.d_mem_F_one _) (eval_F z h.2)))
  map_dpow n x h := by
    rw [pointGA_f0, pointGA_f0]
    refine (congrArg _ (eqv_divided ..)).trans ?_
    exact eval_dpow z n ((mem_eqv _ _).mp h)

lemma point_base_f (x : T) : (point z).f ((base T).f x) = x := by
  refine (pointGA_f z _).trans ?_
  change (eval z).f (C x) + _ * (eval z).f 0 = _
  rw [map_zero, mul_zero, add_zero, eval_C]

def var (T : Frame) : (obj T).J :=
  ⟨(eqv T).symm (X T), (mem_eqv ..).mpr (by rw [RingEquiv.apply_symm_apply]; exact X_mem)⟩

lemma point_var : (point z).f0 (var T).val = z.val := by
  refine (pointGA_f0 z _).trans ?_
  change (eval z).f0 (eqv T ((eqv T).symm _)) = _
  rw [RingEquiv.apply_symm_apply, eval_X]

def H (x : raw T) : raw T :=
  pair _ odd_one (prim (im x)) 0

lemma H_deg {i : ℤ} {x : raw T} (h : x ∈ (obj T).deg i) :
    H x ∈ (obj T).deg (i-1) :=
  ⟨prim_mem_deg h.2, zero_mem _⟩

lemma H_F {i : ℕ} {x : raw T} (h : x ∈ (obj T).F i) : H x ∈ (obj T).F i :=
  ⟨prim_mem_F h.2, zero_mem _⟩

def part (x : raw T) : T := aug (re x)

lemma dH (x : raw T) :
    (obj T).d (H x) + H ((obj T).d x) = x - (base T).f (part x) := by
  change diff T _ + H (diff T _) = _
  apply GA.Eps.ext
  · rw [re_add, re_diff, H, H, re_pair, re_pair, im_diff, map_sub, prim_D, re_sub]
    rw [show (frame T).d (prim (im x)) = prim ((frame T).d (im x)) from d_prim _,
      add_sub_cancel]
    rfl
  · rw [im_add, im_diff, H, H, im_pair, im_pair, re_pair, D_prim, map_zero, sub_zero,
      add_zero, im_sub]
    exact (sub_zero _).symm

lemma H_zero : H (0 : raw T) = 0 := GA.Eps.ext (map_zero prim) rfl

end Cylinder

universe u

/-- Data of an unbounded frame cylinder, including an explicit contraction
(the part map and integration operator need not satisfy additivity here). -/
structure PathData (T : Frame.{u}) where
  obj : Frame.{u}
  base : T.Hom obj
  point (z : T.J) : obj.Hom T
  var : obj.J
  point_base (z x) : (point z).f (base.f x) = x
  point_var (z) : (point z).f0 var.val = z.val
  H : obj → obj
  part : obj → T
  H_zero : H 0 = 0
  H_deg {i x} : x ∈ obj.deg i → H x ∈ obj.deg (i-1)
  H_F {i x} : x ∈ obj.F i → H x ∈ obj.F i
  dH (x) : obj.d (H x) + H (obj.d x) = x - base.f (part x)

open Cylinder in
def pathData (T : Frame) : PathData T where
  obj := obj T
  base := base T
  point := point
  var := var T
  point_base := point_base_f
  point_var := point_var
  H := H
  part := part
  H_zero := H_zero
  H_deg := H_deg
  H_F := H_F
  dH := dH

end OAI.NumberTheory.Transcendence.Hurwitz
