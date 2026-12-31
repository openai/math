module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.AirMail

/-!
# Billing envelope on a ticket
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology


namespace Reservation

open CategoryTheory.Langlands

private lemma mergeKernel {C : Ac} [Abel C] [EMeasured C] {D E F : C}
    (a : Mor D E) (b : Mor D F) (t : Sb D) (d : Sb F)
    (le : a.pull ⊥ ⊓ t ≤ b.pull d)
    {r : ℝ}
    (ha : (elen _).eGap (a.push t) ⊥ = ENNReal.ofReal r)
    (hb : ENNReal.ofReal r ≤ (elen _).eGap (b.push t) d) :
    b.pull d ⊓ t = a.pull ⊥ ⊓ t := by
  refine le_antisymm ((elen_faithful _).eGap_eq_zero.mp (nonpos_iff_eq_zero.mp ?_))
    (le_inf le inf_le_right)
  apply (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
  rw [add_zero]
  exact (add_le_add hb (le_refl _)).trans (by
    rw [(elen _).eGap_gc b, ← (elen _).eGap_inf_right _ le_rfl,
      (elen _).eGap_chain inf_le_right (le_inf le inf_le_right),
      (elen _).eGap_inf_right _ le_rfl, ← (elen _).eGap_gc, ha])

open scoped Ac
universe u
variable {I : Type u} {U : UFrame I}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [Serre.Available.{u}]
variable {J : Type} {V : UFrame J}
variable {P : Depot J} {v : Viewport U} {X Y Z : Aerial C}
variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable {d : ℕ} {A : BoxWindow V P v X d} {B : BoxWindow V P v Y d}
  {D : BoxWindow V P v Z d} (x : A.Ticket)

local notation "P₀" => P.outer I
local notation "v₀" => v.outer V

abbrev flag := A.flags x.a
abbrev wide (p) := ((flag x).cut p (x.H+x.t.cash)).val

def stamp : Stamp P₀ := Stamp.ofTable v₀ (x.t.outer I)

abbrev cash := (stamp x).cash v₀ x.a.target
abbrev bill := (stamp x).bill v₀ x.a.target

lemma paid (p) : (cash x).push (wide x p) = ((flag x).cut p x.H).val :=
  congrArg Snapshot.val (((flag x).shaft p).lowers x.t.nonneg x.H_pos.le)

lemma kernel (p) : (cash x).pull ⊥ ⊓ wide x p = ((flag x).cut p x.t.cash).val := by
  rw [inf_comm, Mor.pull_bot]
  exact congrArg Snapshot.val (((flag x).shaft p).film (le_add_of_nonneg_left x.H_pos.le))

lemma loaded (p) : (cash x).pull ⊥ ⊓ wide x p ≤ (bill x).pull x.floor.val := by
  rw [kernel]
  exact Mor.push_le_iff.mp (show (bill x).push _ ≤ _ from x.load p)

def letter : Envelope P₀ v₀ x.a.target where
  stamp := stamp x
  thin := wide x x.B
  floor := x.floor.val
  full := by
    let r := x.H * (A.density * (x.B ^ d / d.factorial))
    refine mergeKernel (cash x) (bill x) _ _ (loaded x _) (r := r) ?_ ?_
    · rw [paid]
      calc
        _ = ENNReal.ofReal (gap ((flag x).cut x.B x.H) ⊥) :=
          (Snapshot.ofReal_gap _ ⊥).symm
        _ = _ := by rw [Snapshot.gap_bot, Shaft.length _ x.H_pos.le,
          (flag x).rate x.B_pos, flag, A.u]
    · exact (ENNReal.ofReal_le_ofReal x.full).trans_eq (Snapshot.ofReal_gap ..)

lemma range : (letter x).post.range = ((flag x).cut x.B x.H).val := paid x x.B

lemma image {p} (hp : p ≤ x.B) :
    (letter x).post.send ((flag x).cut p x.H).val = (x.image p).val := by
  have ht : wide x p ≤ (letter x).post.thin := (flag x).mono hp _
  rw [← paid]
  exact (letter x).post.send_push ht

lemma shield {L} (h : x.B ≤ L) : (letter x).post.Shield (wide x L) :=
  ⟨(flag x).mono h _, loaded x _⟩

lemma zero (p) : (letter x).post.zero (wide x p) = ((flag x).cut p x.t.cash).val := kernel x p

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

lemma writes (y : B.Ticket) (z : D.Ticket) {s : (X.outer V).Sends (Y.outer V) (Z.outer V)}
    (pair : A.Pair B D s) (hx : x.H = z.H) (hy : y.H = z.H) (hs : z.B = x.B+y.B)
    (ha : Depot.Table.Adds x.t y.t z.t)
    (f : x.a.gain.Feeds y.a.gain z.a.gain)
    (hf : ((s.watt x.a y.a z.a f).split v₀).Sees x.floor y.floor z.floor) :
    (letter x).Writes (letter y) (letter z) (s.watt x.a y.a z.a f) := by
  refine ⟨Stamp.adds _ ⟨ha.1,fun _ => ha.2 _⟩,hf,wide x z.B,wide y z.B,
    shield x (hs.symm ▸ le_add_of_nonneg_right y.B_pos.le),
    shield y (hs.symm ▸ le_add_of_nonneg_left x.B_pos.le),?_,?_⟩
  · rw [zero]
    have ht := (pair _ _ _ f).height (add_nonneg x.H_pos.le x.t.nonneg) y.t.nonneg z.B_pos
    rw [show x.H + x.t.cash + y.t.cash = z.H + z.t.cash by rw [hx,ha.1,add_assoc]] at ht
    exact ht
  · rw [zero]
    have ht := (pair _ _ _ f).height x.t.nonneg (add_nonneg y.H_pos.le y.t.nonneg) z.B_pos
    rw [show x.t.cash + (y.H + y.t.cash) = z.H + z.t.cash by rw [hy,ha.1,add_left_comm]] at ht
    exact ht

end Reservation

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
