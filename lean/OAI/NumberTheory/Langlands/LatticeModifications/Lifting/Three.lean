module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Rotor
public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Transfer
import Mathlib.Tactic.Linarith

/-!
# The third martingale, locally
For a coherent cut in a bundle, four synchronized ordinary runs on

* coherent cuts (no rank needed),
* generic cuts,
* tilted cuts at the bundle (third martingale),
* tilted cuts at the torsion.

Heat of shadow ≤ shadow of heat since shadow preserves inf.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open Walk ArithmeticIntersections Arith

variable {R : Arith} [Compatible R] (t : R.SlopeTilt)
  {T U V : R.C}

abbrev genericRank {C : Ac} [Abel C] [Measured C] (X : C) := sizeFn (len C) X

def spot (q : Mor U T) (P : Sb U) := (t.cut.map q).push (t.cut.sub P)

theorem spot_mono (q : Mor U T) : Monotone (spot t q) :=
  (t.cut.map q).push_mono.comp t.cut.sub_mono

theorem spot_shadow (q : Mor U T) (P) :
    spot t q P = t.shadow (P.incl ≫ₐ q) :=
  (t.shadow_seq ..).symm

theorem weight_sub (u : Sb U) : weight t U (t.cut.sub u) = R.call 0 u.obj :=
  (t.length.iso (t.leftExact.objComp_isIso u).iso.symm).trans (t.length_cut _)

theorem sizeFn_shift {C : Ac} [Abel C] {X : C} (l : Length C ℝ) (s : IsoA X X) (u) :
    sizeFn l X (s.sub u) = sizeFn l X u := l.sb_push_monic s.hom_monic u

open Heat
section ord
variable {X Y : Type*} [Lattice X] [Lattice Y] (s : X ≃o X) (e : Y ≃o Y)

theorem ord_le {f : X → Y} (m : Monotone f)
    (i : ∀ x y, f (x ⊓ y) = f x ⊓ f y) (h : ∀ x, f (s x) = e (f x)) (x) (w) :
    (ord e).run w (f x) ≤ f ((ord s).run w x) := by
  suffices aux : (ord e).Stable (ord s) (fun y z => y ≤ f z) from aux.run w le_rfl
  constructor
  · intro y z l
    rw [ord_up,ord_up]
    exact sup_le (l.trans (m le_sup_left)) (((e.monotone l).trans_eq (h z).symm).trans (m le_sup_right))
  · intro y z l
    rw [ord_down,ord_down,i]
    refine inf_le_inf l ((e.le_iff_le).mp ?_)
    rw [← h,e.apply_symm_apply,s.apply_symm_apply]
    exact l

theorem ord_fix {x} (h : s x = x) (w) : (ord s).run w x = x := by
  have h' : s.symm x = x := s.injective ((s.apply_symm_apply x).trans h.symm)
  suffices aux : (ord s).Stable (ord s) (fun y _ => y = x) from
    aux.run (y := x) w rfl
  constructor <;> rintro _ _ rfl
  · rw [ord_up,h,sup_idem]
  · rw [ord_down,h',inf_idem]

end ord

variable (d : IsoA U U)

theorem sub_shift (u) : t.cut.sub (d.sub u) = shift t d (t.cut.sub u) := by
  change t.cut.sub (d.hom.push u) = (t.cut.iso d).hom.push _
  rw [IsoA.push_eq_pull,IsoA.push_eq_pull,t.leftExact.sub_pull]
  rfl

theorem run_sub (u) (w) :
    (ord (shift t d)).run w (t.cut.sub u) ≤ t.cut.sub ((ord d.sub).run w u) :=
  ord_le _ _ t.cut.sub_mono t.leftExact.sub_inf (sub_shift t d) ..

theorem trunc_shift (k) : d.sub (R.trunc k U) = R.trunc k U := by
  apply le_antisymm
  · exact Mor.sends_iff_push.mp (R.sends_trunc _ _)
  apply d.sub.symm.le_iff_le.mp
  rw [d.sub.symm_apply_apply]
  exact (d.symm.push_eq_pull _).symm.trans_le
    (Mor.sends_iff_push.mp (R.sends_trunc d.inv k))

theorem q_shift {e : IsoA T T} {q : Mor U T} (h : d.hom ≫ₐ q = q ≫ₐ e.hom) (x) :
    (t.cut.map q).push (shift t d x) = shift t e ((t.cut.map q).push x) := by
  change (t.cut.map q).push ((t.cut.map d.hom).push x) = (t.cut.map e.hom).push _
  rw [← Mor.seq_push, ← Mor.seq_push, ← t.cut.map_seq,h,t.cut.map_seq]

theorem spot_trunc_fix {e : IsoA T T} {q : Mor U T} (h : d.hom ≫ₐ q = q ≫ₐ e.hom) (k) (w) :
    (ord (shift t e)).run w (spot t q (R.trunc k U)) = spot t q (R.trunc k U) :=
  ord_fix _ (by rw [spot,← q_shift t d h,← sub_shift,trunc_shift]) w

theorem run_spot {e : IsoA T T} {q : Mor U T} (h : d.hom ≫ₐ q = q ≫ₐ e.hom) (u) (w) :
    (t.cut.map q).push ((ord (shift t d)).run w (t.cut.sub u)) ≤
      (ord (shift t e)).run w (spot t q u) :=
  (ord_stable _ _ (t.cut.map q).push_mono (t.cut.map q).push_sup
    (q_shift t d h)).run w le_rfl

omit [Compatible R] in
theorem fiber_run (A : R.Bundle) (d : IsoA A.obj A.obj) (g : IsoA A.gen A.gen)
    (h : A.map A d.hom = g.hom) (u) (w) :
    A.fiber ((ord d.sub).run w u) = (ord g.sub).run w (A.fiber u) := by
  have v x : A.fiber (d.sub x) = g.sub (A.fiber x) := by
    have z := A.fiber_push A d.hom x
    rw [h] at z
    exact z
  exact le_antisymm ((ord_stable _ _ A.monotone_fiber A.fiber_sup v).run w le_rfl)
    (ord_le _ _ A.monotone_fiber A.fiber_inf v ..)

/-- Ambient window intersection payment. -/
structure Paid (k b : ℝ) (q : Mor U T) : Prop where
  cost : weight t U (t.cut.map q).ker = R.call k U
  overlap :
    R.net k (R.trunc (k+b) U).obj ≤
      weight t U (t.cut.sub (R.trunc (k+b) U) ⊓ (t.cut.map q).ker)

def delta (U : R.C) (k b : ℝ) :=
  R.rk (R.trunc k U).obj - R.rk (R.trunc (k+b) U).obj

namespace Paid

variable {t} {k b : ℝ} {q : Mor U T} (p : Paid t k b q)

theorem spread : R.call k U - b * delta U k b ≤ R.net k (R.trunc (k+b) U).obj := by
  have h := R.net_le_call_of_monic (k+b) (R.trunc k U).incl_monic
  unfold delta call net at *
  linarith only [h]

theorem order (hb : 0 ≤ b) : R.trunc (k+b) U ≤ R.trunc k U :=
  R.trunc_antitone _ (le_add_of_nonneg_right hb)

theorem delta_nonneg (hb : 0 ≤ b) : 0 ≤ delta U k b :=
  sub_nonneg.mpr (R.rk_mono (order hb))

theorem generic_lower (hk : 0 ≤ k) (x : Sb U) :
    weight t U (t.cut.sub x) - R.call k U ≤ k * R.rk x.obj := by
  rw [weight_sub]
  have h := R.call_sub_le x.obj hk
  rw [sub_zero] at h
  exact (sub_le_sub_left (R.call_le_of_monic k x.incl_monic) _).trans h

theorem generic_upper (hk : 0 ≤ k) {x : Sb U}
    (l : R.trunc (k+b) U ≤ x) (h : SlopeGE k x.obj) :
    k * R.rk x.obj ≤ weight t U (t.cut.sub x) - R.call k U + b * delta U k b := by
  rw [weight_sub,(R.call_eq_net_iff ..).mpr (h.anti hk),net]
  have a := spread.trans (h.net_le (Sb.ofLE_monic l))
  unfold net at a
  linarith only [a]

include p

theorem lower (x) :
    weight t U x - R.call k U ≤ weight t T ((t.cut.map q).push x) := by
  rw [sub_le_iff_le_add,← p.cost]
  exact (t.length.sb_push_add _ x).ge.trans
    (add_le_add le_rfl (t.length.sb_mono inf_le_right))

theorem upper {x : Sb U} (l : R.trunc (k+b) U ≤ x) :
    weight t T (spot t q x) ≤
      weight t U (t.cut.sub x) - R.call k U + b * delta U k b := by
  rw [sub_add_eq_add_sub, ← sub_sub_eq_add_sub, le_sub_iff_add_le]
  exact (add_le_add le_rfl
    ((spread.trans p.overlap).trans (t.length.sb_mono
      (inf_le_inf (t.cut.sub_mono l) le_rfl)))).trans
    (t.length.sb_push_add _ _).le

theorem width (hk : 0 ≤ k) (hb : 0 ≤ b)
    {x : Sb U} {y : Sb (t.cut T)}
    (lx : R.trunc (k+b) U ≤ x) (ux : x ≤ R.trunc k U)
    (ly : spot t q (R.trunc (k+b) U) ≤ y) (uy : y ≤ spot t q (R.trunc k U)) :
    |k * R.rk x.obj - weight t T y| ≤ (k+b) * delta U k b := by
  rw [abs_sub_le_iff]
  constructor
  · have h := generic_upper (t := t) hk le_rfl ((R.trunc_ge (k+b) U).anti
      (le_add_of_nonneg_right hb))
    have i := (p.lower _).trans ((weight t T).monotone ly)
    have j := mul_le_mul_of_nonneg_left (R.rk_mono ux) hk
    unfold delta at h ⊢
    linarith only [h,i,j]
  · have h := generic_lower (t := t) hk (R.trunc k U)
    have i := ((weight t T).monotone uy).trans (p.upper (order hb))
    have j := mul_le_mul_of_nonneg_left (R.rk_mono lx) hk
    unfold delta at i ⊢
    linarith only [h,i,j]

theorem coherent (hk : 0 ≤ k) (hb : 0 ≤ b)
    {e : IsoA T T} (h : d.hom ≫ₐ q = q ≫ₐ e.hom)
    {x : Sb U} (l : R.trunc (k+b) U ≤ x) (hi : SlopeGE k x.obj) :
    Window (fun w => k * R.rk ((ord d.sub).run w x).obj)
      (fun w => weight t T ((ord (shift t e)).run w (spot t q x)))
      ((k+b) * delta U k b) (b * delta U k b) where
  abs_le w := by
    have u := R.trunc_max hi
    let i m := ord_fix _ (trunc_shift d m) w
    let j m := spot_trunc_fix t d h m w
    exact p.width hk hb
      ((i _).ge.trans ((ord _).run_mono w l))
      (((ord _).run_mono w u).trans_eq (i _))
      ((j _).ge.trans ((ord _).run_mono w (spot_mono _ _ l)))
      (((ord _).run_mono w (spot_mono _ _ u)).trans_eq (j _))
  contact := by
    have n := mul_nonneg hb (delta_nonneg (U := U) (k := k) hb)
    refine ⟨_, ((ord_moves (sizeFn_shift t.length (t.cut.iso d)) (t.cut.sub x)).sub_const
      (R.call k U)).harmonic, fun w => (sub_le_self _ n).trans ?_,
      fun w => (sub_le_self _ n).trans ?_, generic_upper hk l hi, p.upper l⟩
    · exact (sub_le_sub_right ((weight t U).monotone (run_sub t d x w)) _).trans
        (generic_lower hk _)
    · exact (p.lower _).trans ((weight t T).monotone (run_spot t d h x w))

end Paid

omit [Compatible R] in
theorem genericRank_fiber (A : R.Bundle) (u) :
    genericRank A.gen (A.fiber u) = R.rk u.obj :=
  A.rank_fiber _

theorem Paid.window {t : R.SlopeTilt} {k b : ℝ}
    (A : R.Bundle) {q : Mor A.obj T} (p : Paid t k b q)
    (d : IsoA A.obj A.obj)
    (hk : 0 ≤ k) (hb : 0 ≤ b)
    {e : IsoA T T} (h : d.hom ≫ₐ q = q ≫ₐ e.hom)
    {g : IsoA A.gen A.gen} (ed : A.map A d.hom = g.hom)
    {x} (l : R.trunc (k+b) A.obj ≤ x) (hi : SlopeGE k x.obj) :
    Window (fun w => k * genericRank A.gen ((ord g.sub).run w (A.fiber x)))
      (fun w => weight t T ((ord (shift t e)).run w (spot t q x)))
      ((k+b) * delta A.obj k b) (b * delta A.obj k b) := by
  simp_rw [← fiber_run A d g ed, genericRank_fiber]
  exact p.coherent d hk hb h l hi

theorem paid_of {q : Mor U T} {i : Mor V U} (hi : i.Monic) (h : ExactA i q)
    {k b} (c : R.call 0 V = R.call k U) {x : Sb V}
    (m : i.Sends x (R.trunc (k+b) U))
    (l : R.net 0 x.obj = R.net k (R.trunc (k+b) U).obj) :
    Paid t k b q := by
  obtain ⟨e,f⟩ := t.leftExact h hi
  constructor <;> rw [← e.range]
  · exact (t.length.rk_monic f).trans ((t.length_cut _).trans c)
  rw [← l]
  apply (R.net_le_call ..).trans
  rw [← weight_sub t]
  exact (t.length.sb_push_monic f (t.cut.sub x)).ge.trans
    (t.length.sb_mono (le_inf (Mor.sends_iff_push.mp (t.cut.map_sends m))
      ((Mor.push_mono _ le_top).trans_eq (Mor.push_top _))))

theorem shadow_high {k} (hk : 0 ≤ k) {q : Mor U T} (h : SlopeGE k U) :
    SlopeGE k (t.window (t.shadow q)) := by
  obtain ⟨f,e⟩ := (t.through (h.anti hk) _ q).mp le_rfl
  exact h.epi (t.cut_epi (t.epic_cut_of_same (f := f) (t.mono _) (by rw [e,t.shadow_out]))
    (t.high _))

theorem spot_high {k} (hk : 0 ≤ k) (q : Mor U T) {x : Sb U}
    (h : SlopeGE k x.obj) : SlopeGE k (t.window (spot t q x)) := by
  rw [spot_shadow]
  exact shadow_high t hk h

theorem spot_sends {q : Mor U T} {p : Mor V T} {x : Sb U} {y : Sb V}
    {a : Mor T T} {f : Mor U V} (h : f.Sends x y) (e : f ≫ₐ p = q ≫ₐ a) :
    (t.cut.map a).Sends (spot t q x) (spot t p y) := by
  rw [spot,spot,Mor.sends_iff_push,← Mor.seq_push, ← t.cut.map_seq,← e,
    t.cut.map_seq,Mor.seq_push]
  exact Mor.push_mono _ (Mor.sends_iff_push.mp (t.cut.map_sends h))

theorem spot_le {q : Mor U T} {p : Mor V T} {x : Sb U} {y : Sb V}
    {f : Mor U V} (h : f.Sends x y) (e : f ≫ₐ p = q) : spot t q x ≤ spot t p y := by
  rw [spot,spot,← e,t.cut.map_seq,Mor.seq_push]
  exact Mor.push_mono _ (Mor.sends_iff_push.mp (t.cut.map_sends h))

variable {s : Stride R} {t}

theorem Rotor.up_spot (r : Rotor t s T)
    (q : Mor U T) {x : Sb U} (h : SlopeGE 0 x.obj) :
    r.up (spot t q x) = spot t (r.roll q) (s.B.sub x) := by
  rw [spot_shadow,r.up_shadow h,r.roll_left,t.shadow_seq,spot]
  congr 1
  exact s.exact.leftExact.seq_sub t.cut x

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
