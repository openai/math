module

import OAI.NumberTheory.Langlands.MeterBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Azur

/-!
# Upper bound with all peels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


variable {T : Tray} {F : Face} {X A B : Tokens} {s : ℕ} {p : Ticket} {t : Token}

lemma counts (G : Finset Badges) {m} (h : G.card ≤ m) :
    Fintype.card (Bits G) ≤ 2^m ∧ Fintype.card (Pair G) ≤ m*(2^m * 2^m) := by
  have k : Fintype.card (Bits G) ≤ 2^m := by
    simpa [Bits] using (Nat.pow_le_pow_right (show 0 < 2 by decide) h)
  let f (e : Pair G) : G × Bits G × Bits G := (⟨e.j,e.mates.mem⟩,e.lo,e.hi)
  have fi : Function.Injective f := by rintro ⟨⟩ ⟨⟩ h; cases h; rfl
  refine ⟨k,(Fintype.card_le_of_injective f fi).trans ?_⟩
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe]
  exact Nat.mul_le_mul h (Nat.mul_le_mul k k)

namespace Rise
variable {R : ℝ} (k : Rise T F s p t R X A B)

include k

lemma size (c : Calendar T F) (e : Early T s p A) :
    (T.dust (X ∪ A)).card ≤ (sheet p s).old := by
  rw [k.balloon.dust]
  exact (k.capped c).old c k.active e

lemma liftable (c : Calendar T F) (r : 0 < R) :
    Liftable T.badges (T.base (X ∪ A)) (T.dust (X ∪ A)) (T.cell B) := by
  have m := c.names.dust_disjoint k.sub k.dis
  refine ⟨(k.base c r).panel.fits,T.base_disjoint k.dis,c.names.dust_sub k.sub,m,?_,?_⟩
  · exact fun _ y => disjoint_union_left.mpr ⟨Tray.apart y _,Tray.apart y _⟩
  · exact fun _ y _ z => dust_pairs y z fun e => disjoint_left.mp m (e ▸ y) z

lemma join (c : Calendar T F) :
    Join (T.cell (X ∪ A)) (T.cell B) (T.cell (X ∪ A ∪ B)) :=
  c.names.join ⟨k.dis,rfl⟩ (union_subset k.sub k.pay.valid)

end Rise

namespace Road

variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
variable {P : Settings} (d : Road U N P T F)


def loose (A : Tokens) := d.free (T.cell A)

variable [Couple]

lemma increment (k : Rise T F s p t P.R X A B) (e : Early T s p A) :
    Tab U (d.wage t.pay) (fun i => d.loose (X ∪ A ∪ B) i - d.loose (X ∪ A) i) P.δ := by
  obtain ⟨j,g⟩ := k.halo d.cal P.Rpos (fun _ h => d.tuned.tall h)
  let H := T.dust (X ∪ A)
  let v := k.vessel d.cal P.Rpos
  have s := (d.halo_gain g).repeat_n (Fintype.card (Bits H))
  have t := Tab.count (fun y : Pair H => d.tab_toll (k.old_panel d.cal P.Rpos y.mates.mem))

  refine ((s.add t).of_le ?_).mono ?_
  · filter_upwards [d.stock,d.wheel_rotor v.d] with i h r
    exact (Couple.coupling h).dust (k.liftable d.cal P.Rpos) (k.join d.cal) _ r.rank
  · rw [←mul_assoc, ←add_mul]
    obtain ⟨g,h⟩ := counts H (k.size d.cal e)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (P.εpos v.pad).le) (P.count_ε v.pad)
    rw [←Nat.cast_mul,←Nat.cast_add,Nat.cast_le]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ g) h

lemma accumulation (b : Balloon T F s t P.R X) (a : Stow T s t X A) :
    Tab U (d.wage t.pay) (fun i => d.loose (X ∪ A) i - d.loose X i) (steps T s A * P.δ) := by
  induction n : steps T s A using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases e : A = ∅
    · simp only [e,union_empty,sub_self]
      exact Tab.zero.mono (mul_nonneg (Nat.cast_nonneg _) P.δpos.le)
    obtain ⟨p,B,k⟩ := chop a.toBlank T s e
    have h := n ▸ k.drop
    have r : Rise T F s p t P.R X (A \ B) B :=
      ⟨b,a.sdiff k.sub k.blank,a.sub k.sub k.blank,k.early.cap,k.peel,disjoint_sdiff_self_left⟩
    have g := d.increment r k.early
    rw [union_assoc,sdiff_union_of_subset k.sub] at g
    have acc := g.add (ih _ h r.old rfl)
    simp only [sub_add_sub_cancel] at acc
    rw [add_comm,←add_one_mul] at acc
    exact acc.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast h) P.δpos.le)

end Road

section
variable {C : Ac.{0}} [Tensor C] {c : Cost C} {w : Weave C Badge} {f : Badges}

lemma Stock.le_null (h : Stock f c w) {a : Cell Badge} (m : a.Fits f) :
    c.rank (w.v a) ≤ null w c a := by
  let p := h.workshop.toMeter
  rw [←p.split_mono (h.valid.split m)]
  exact p.complex (h.valid.complex m)

lemma Stock.plain_null (h : Stock f c w) {a : Cell Badge} (m : a.Fits f)
    (e : a.G = ∅) : null w c a = c.rank (w.v a) := by
  let p := h.workshop.toMeter
  apply le_antisymm _ (h.le_null m)
  have epi := h.valid.plain m.sub
  have : a = ⟨a.A,∅⟩ := by cases a; cases e; rfl
  rw [←this] at epi
  rw [←p.split_mono (h.valid.split m),p.split_epi epi]
  exact sub_le_self _ (p.cost_nonneg _)

end

namespace Road

variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
variable {P : Settings} (d : Road U N P T F)


lemma upper [Couple] (b : Balloon T F s t P.R X) (a : Stow T s t X A) :
    ∀ᶠ i in U.f, d.weight (X ∪ A) i - d.weight X i ≤
      ((T.card+1 : ℝ)*P.δ) * (d.r i).rate t.pay := by
  have e : (steps T s A : ℝ)*P.δ < (T.card+1 : ℝ)*P.δ :=
    mul_lt_mul_of_pos_right
      (lt_add_of_le_of_pos (Nat.cast_le.mpr (steps_le _ d.names a.valid)) one_pos) P.δpos

  filter_upwards [d.stock,(d.accumulation b a).eventually e] with i h k
  exact (sub_le_sub (h.le_null (d.names.fits (union_subset b.valid a.valid)))
    (h.plain_null (d.names.fits b.valid) (b.plain.dust T)).le).trans k

end Road

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
