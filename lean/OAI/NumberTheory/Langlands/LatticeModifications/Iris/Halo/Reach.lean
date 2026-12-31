module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Posts
public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Exact

/-! # Reach: maps with unit conversion -/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}
variable (X Y : Cord d)

/-- Action with rate `k` (normalized losses multiplied by k). -/
structure Reach (k : ℝ) where
  f (i) : Mor ((d.g i).ev (X.wire i)) ((d.g i).ev (Y.wire i))
  pos : 0 < k
  rate : ∀ᶠ i in d.U.f, X.unit i = k * Y.unit i

variable {k : ℝ}

def reach (m : X.Arr Y) (hk : 0 < k)
    (r : ∀ᶠ i in d.U.f, X.unit i = k * Y.unit i) : Reach X Y k :=
  ⟨fun i => (d.g i).ev.map (m i), hk, r⟩

def same (m : X.Arr Y) (r : X.unit =ᶠ[d.U.f] Y.unit) : Reach X Y 1 :=
  reach X Y m zero_lt_one (r.mono fun _ h => by rw [h, one_mul])

def slide (t : ℝ) : Reach X X 1 :=
  ⟨fun i => tau (d.scale i * t) _, zero_lt_one, .of_forall fun _ => (one_mul _).symm⟩

namespace Reach
variable {X Y} (r : Reach X Y k)

abbrev send (A : X.Cut) : Y.Cut := fun i => (r.f i).push (A i)
abbrev back (B : Y.Cut) : X.Cut := fun i => (r.f i).pull (B i)


theorem charge (A B) : Y.loss (r.send A) B = k • X.loss A (r.back B) := by
  unfold Cord.loss Desk.price
  rw [←Bud.lot_smul]
  apply Bud.lot_congr
  filter_upwards [r.rate] with i hi
  simp only [send, back, Mor.gap_gc]
  rw [hi, mul_left_comm, ←mul_div_assoc, mul_div_mul_left _ _ r.pos.ne']

theorem raw {A B} : Y.Below (r.send A) B ↔ X.Below A (r.back B) := by
  rw [Cord.Below, r.charge, Cord.Below]
  constructor
  · intro h
    rw [←inv_smul_smul₀ r.pos.ne' (X.loss ..), h, smul_zero]
  · intro h
    rw [h, smul_zero]

variable [Rich X] [Rich Y]

def push : Patch X → Patch Y :=
  Quotient.lift (fun A => post Y (r.send A)) (by
    intro A B h
    exact le_antisymm
      (r.raw.mpr (below_trans X h.1 (r.raw.mp (below Y (.of_forall fun _ => le_rfl)))))
      (r.raw.mpr (below_trans X h.2 (r.raw.mp (below Y (.of_forall fun _ => le_rfl))))))

def pre : Patch Y → Patch X :=
  Quotient.lift (fun B => post X (r.back B)) (by
    intro A B h
    exact le_antisymm
      (r.raw.mp (below_trans Y (r.raw.mpr (below X (.of_forall fun _ => le_rfl))) h.1))
      (r.raw.mp (below_trans Y (r.raw.mpr (below X (.of_forall fun _ => le_rfl))) h.2)))

theorem gc : GaloisConnection r.push r.pre := by
  intro a b
  obtain ⟨A,rfl⟩ := present X a
  obtain ⟨B,rfl⟩ := present Y b
  exact r.raw


theorem push_toll (a b) : toll (r.push a) b = k • toll a (r.pre b) := by
  obtain ⟨A,rfl⟩ := present X a
  obtain ⟨B,rfl⟩ := present Y b
  exact r.charge A B

theorem push_pair (a b) : toll (r.push a) (r.push b) ≤ k • toll a b := by
  rw [push_toll]
  exact smul_le_smul_of_nonneg_left (upper_toll (r.gc.le_u_l b) _) r.pos.le

theorem pre_pair (a b) : k • toll (r.pre a) (r.pre b) ≤ toll a b := by
  rw [← push_toll]
  exact lower_toll (r.gc.l_u_le a) _

@[gcongr] theorem push_le {a b} (h : a ≤ b) : r.push a ≤ r.push b := r.gc.monotone_l h
@[gcongr] theorem pre_le {a b} (h : a ≤ b) : r.pre a ≤ r.pre b := r.gc.monotone_u h

end Reach

variable {X Y} [Rich X] [Rich Y]

def lag (t : ℝ) := (slide X t).push
def lift (t : ℝ) := (slide X t).pre

@[simp] theorem lag_post (t) (A) : post X (X.delay t A) = lag t (post X A) := rfl
@[simp] theorem lift_post (t) (A) : post X (X.peel t A) = lift t (post X A) := rfl

variable {s t : ℝ}

theorem lag_gc : GaloisConnection (lag (X := X) t) (lift t) := (slide X t).gc

theorem cutback (a b : Patch X) : toll (lag t a) b = toll a (lift t b) := by
  rw [lag, Reach.push_toll, one_smul]; rfl


@[gcongr] theorem lag_le {a b : Patch X} (h : a ≤ b) : lag t a ≤ lag t b := lag_gc.monotone_l h
@[gcongr] theorem lift_le {a b : Patch X} (h : a ≤ b) : lift t a ≤ lift t b := lag_gc.monotone_u h

@[simp] theorem lag_zero (a : Patch X) : lag 0 a = a := by
  obtain ⟨A,rfl⟩ := present X a
  rw [←lag_post]
  congr 1
  funext i
  simp only [Cord.delay, mul_zero, tau_zero, Mor.aid_push]

theorem lag_add (hs : 0 ≤ s) (ht : 0 ≤ t) (a : Patch X) :
    lag (s+t) a = lag t (lag s a) := by
  obtain ⟨A,rfl⟩ := present X a
  rw [←lag_post, ←lag_post, ←lag_post]
  apply post_same
  filter_upwards [(clear X).pos] with i hi
  simp only [Cord.delay, mul_add]
  rw [tau_add (mul_nonneg hi.le hs) (mul_nonneg hi.le ht), Mor.seq_push]

theorem swallow (t) (a : Patch X) : lag t a ≤ a := by
  obtain ⟨A,rfl⟩ := present X a
  rw [←lag_post]
  apply post_mono
  intro i
  simp only [Cord.delay]
  calc
    _ = (tau ..).push ((A i).incl.push ⊤) := by rw [Mor.push_top, Sb.range_incl]
    _ ≤ A i := by
      rw [←Mor.seq_push, ←tau_nat, Mor.push_top]
      exact (Mor.range_seq_le ..).trans_eq (A i).range_incl

theorem lag_anti (hs : 0 ≤ s) (h : s ≤ t) (a : Patch X) : lag t a ≤ lag s a := by
  rw [←add_sub_cancel s t, lag_add hs (sub_nonneg.mpr h)]
  exact swallow ..


theorem Reach.comm (r : Reach X Y k) (t) (a) :
    r.push (lag t a) = lag t (r.push a) := by
  obtain ⟨A,rfl⟩ := present X a
  change post Y (r.send (X.delay t A)) = post Y (Y.delay t (r.send A))
  congr 1
  funext i
  simp only [Reach.send, Cord.delay]
  rw [←Mor.seq_push, tau_nat, Mor.seq_push]

/-- A patch this high in the lattice sees no losses when postponed. -/
def Thick (a : Patch X) := ∃ s, 0 ≤ s ∧ lag s ⊤ ≤ a

theorem Thick.rep {a : Patch X} (h : Thick a) :
    ∃ A, post X A = a ∧ ∃ s, 0 ≤ s ∧ ∀ i, (d.g i).slice (d.scale i * s) _ ≤ A i := by
  obtain ⟨s,h0,hs⟩ := h
  obtain ⟨A,rfl⟩ := present X a
  refine ⟨X.delay s ⊤ ⊔ A,sup_eq_right.mpr hs,s,h0,fun i => ?_⟩
  rw [← Gadget.postpone_top]
  exact le_sup_left

theorem Thick.keep {b : Patch X} (hb : Thick b) (ht : 0 ≤ t) (a) :
    toll (lag t a) (lag t b) = toll a b := by
  obtain ⟨B,rfl,s,hs,h⟩ := hb.rep
  obtain ⟨A,rfl⟩ := present X a
  rw [←lag_post, ←lag_post, posted, posted]
  apply same_price
  filter_upwards [(clear X).pos, (clear X).deep (s+t)] with i hi hi'
  rw [mul_add] at hi'
  exact (d.g i).gap_shift_eq (mul_nonneg hi.le hs) (mul_nonneg hi.le ht) hi' (A i) (h i)


theorem Thick.reflect {a b : Patch X} (hb : Thick b) (ht : 0 ≤ t)
    (h : lag t a ≤ lag t b) : a ≤ b := by
  rw [←zero_toll, ←hb.keep ht, zero_toll]
  exact h

theorem band {r} (hr : X.Weighs r) (ht : 0 ≤ t) :
    toll ⊤ (lag (X := X) t ⊤) = d.bill (t*r) := by
  change X.loss ⊤ (X.delay t ⊤) = _
  rw [Cord.loss, Desk.price, Desk.bill, Bud.lot_eq_bill]
  apply (hr.gross.const_mul t).congr'
  filter_upwards [(clear X).pos, (clear X).deep t] with i hi hi'
  change _ = gap ⊤ ((d.g i).postpone (X := X.wire i) _ ⊤) / _
  rw [Gadget.postpone_top, Gadget.colength_slice _ (mul_nonneg hi.le ht) hi',
    mul_assoc, mul_div_mul_left _ _ hi.ne', mul_div_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
