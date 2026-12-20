/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Book.Charge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}
section
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj}

theorem delta_formula (U V : X.Sub) :
    U.delta V = 2*(U.leak V) + V.dim - U.dim ∧ U.delta V = U.leak V + V.leak U := by
  constructor
  · rw [Sub.delta,Sub.leak_eq,Sub.leak_eq,sup_comm V]; ring
  · rfl

theorem delta_sym (U V : X.Sub) : |U.dim - V.dim| ≤ U.delta V := by
  xrtrop only [delta_formula U V]

theorem delta_comparison (U V U' V' : X.Sub) :
    |U.leak V - U'.leak V'| ≤ U.delta U' + V.delta V' := by
  xrtrop only [U.leak_triangle U' V,U'.leak_triangle V' V,
    U'.leak_triangle U V',U.leak_triangle V V',delta_formula U U',delta_formula V V']

end

structure Drift (k : Setup z) where
  a : z.k.K
  whole : NF.Whole a
  ne : a ≠ 0
  ready : z.ReadyVer k.J (z.scalar a)

namespace Drift

variable (d : k.Drift)

abbrev A := z.scalar d.a

def op : k.space.Aut :=
  ⟨z.ver k.B d.A, z.ver_scalar_bijective k.live_B (by trop only [d.ready.mod]) d.ne⟩

abbrev act (P : k.space.Sub) := d.op.image P

@[legal] theorem legal_act : Legal d.act := by unfold act; legal

@[simp] theorem dim_act (P) : (d.act P).dim = P.dim := d.op.dim_image P

theorem sky (P) : k.sky.d (d.act P) =ₐ[k.J.v] k.sky.d P := by
  have h : k.sky.Budget k.J k.sky d.op.hom 0 := k.sky_ver d.ready.mod
  xrtrop only [h.cost_aut P]

theorem leak (P Q) : (d.act P).leak (d.act Q) = P.leak Q := d.op.leak_image P Q

theorem fixed {P} (h : k.Fixed P) : k.J.Tiny ((d.act P).delta P) := by
  have t : d.act P ⊆ₐ[k.J] P := h d.a d.ready.mod
  xrtrop only [delta_formula (d.act P) P,t.tiny,d.dim_act P]

theorem of_invariant {P} (h : ∀ d : k.Drift, d.act P ⊆ₐ[k.J] P) : k.Fixed P := by
  refine ScalarStableFor.of_whole (z.action k.live_B).toVertAction (by trop) fun x hx m => ?_
  by_cases e : x = 0
  · rw [e, show z.scalar 0 = 0 by standardize; simp, z.ver_zero k.live_B]
    apply LeAt.of_le
    rw [Hom.image_le, Sub.le_iff]
    intro y _
    simp
  · exact h ⟨x,hx,e,z.ok_scalar hx,(z.ht_scalar_eq x).symm ▸ m⟩

end Drift

variable [Soundness] {s : Slot}

def cog (h : s.Good k.f) : Correction.Wheel (k.port s) :=
  (k.car h).wheel.choose

theorem cog_turn (h : s.Good k.f) (i) : ((k.cog h).turn i).hom = k.spin s i :=
  (k.car h).wheel.choose_spec i

namespace Bank
variable (b : Bank k I)

def wheel (i) := k.cog (b.good i)

def Quiet (M : b.Masks) := ∀ i, (b.wheel i).Still k.J (M i)

theorem quiet_top : b.Quiet ⊤ := fun i => (b.wheel i).still_top _

theorem quiet_shut (S) : b.Quiet (b.shut S) := by
  intro i
  unfold shut
  split
  · exact (b.wheel i).still_bot _
  · exact (b.wheel i).still_top _

variable {b} {M : b.Masks}

theorem Quiet.mask (h : b.Quiet M) (d : k.Drift) (i) :
    k.J.Tiny (((k.command (b.s i) d.A).image (M i)).delta (M i)) := by
  have t : (k.command (b.s i) d.A).image (M i) ⊆ₐ[k.J] M i := by
    refine Sub.leAt_eye.mpr ((k.car (b.good i)).command_scalar d.whole
      (by trop) (by trop) (M i) fun x => ?_)
    rw [← k.cog_turn (b.good i)]
    exact h i x
  xrtrop only [delta_formula ((k.command (b.s i) d.A).image (M i)) (M i),t.tiny,
    k.dim_command (b.good i) d.ready (u := d.op) rfl (M i)]

theorem Quiet.charge (h : b.Quiet M) (d : k.Drift) (P i) :
    b.charge M (d.act P) i =ₐ[k.J.v] b.charge M P i := by
  unfold Bank.charge
  let f := k.command (b.s i) d.A
  xrtrop +zetaDelta only [delta_comparison (k.scan (b.s i) (d.act P)) (M i)
    (f.image (k.scan (b.s i) P)) (f.image (M i)),h.mask d i,
    k.scan_ver (b.s i) d.ready (u := d.op) rfl P,
    k.leak_command (b.good i) d.ready (u := d.op) rfl (k.scan (b.s i) P) (M i),
    (f.image (M i)).delta_comm (M i)]

theorem Quiet.pay (h : b.Quiet M) (d : k.Drift) (c P) :
    b.pay M c (d.act P) =ₐ[k.J.v] b.pay M c P := by
  unfold Bank.pay
  rw [d.dim_act]
  xrtrop only [d.sky P,vsummed[Finset.univ.sum] (h.charge d P)]

end Bank

end OAI.NumberTheory.RankCircuits.SQ.Setup
