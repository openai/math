module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Branches
public import OAI.NumberTheory.RankCircuits.XL.Cross.Totals

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

variable {W : Type*} [AddCommGroup W]
variable {m n : ℕ}

abbrev Packet (m : ℕ) := {A : Box // A.det = m}

abbrev PacketSum (m : ℕ) (f : Box → W) (a : W) :=
  Totals (fun A : Packet m => f A.val) a

variable {f : Box → W} {a : W}

theorem packet_zero (f : Box → W) : PacketSum 0 f 0 :=
  Totals.zero.congr fun A => (A.val.det_ne A.property).elim

theorem packet_one (h : Totals (fun γ => f (Box.sd γ)) a) :
    PacketSum 1 f a := by
  apply h.push (fun γ => ⟨Box.sd γ,Box.det_sd _⟩)
    (fun _ _ e => Box.sd_injective (congrArg Subtype.val e)) (fun _ => rfl)
  rintro ⟨A,hA⟩ _
  obtain ⟨γ,rfl⟩ := A.exists_sd hA
  exact ⟨γ,rfl⟩

open scoped Classical

theorem packet_ends (B : Box) (e : m * B.det = n)
    (h : PacketSum m (fun A => f (A * B)) a) :
    PacketSum n (fun C => if Ends C B then f C else 0) a := by
  apply h.push (fun A => ⟨A.val * B, by rw [map_mul, A.property, e]⟩)
  · exact fun _ _ d => Subtype.ext (mul_right_cancel (congrArg Subtype.val d))
  · intro A
    exact (ite_eq_left ⟨A.val,rfl⟩).symm
  · rintro ⟨C,hC⟩ nz
    have : Ends C B := by_contra fun hn => nz (ite_eq_right hn)
    obtain ⟨A,rfl⟩ := this
    rw [map_mul, ← e] at hC
    exact ⟨⟨A,Nat.eq_of_mul_eq_mul_right B.det_pos hC⟩, rfl⟩

variable (q : Primes)

theorem packet_round
    (h : q.val ∣ m → PacketSum (m / q.val) (fun A => f (A * roundBox q)) a) :
    PacketSum (q.val * m)
      (fun C => q.val • (if Ends C (roundBox q) then f C else 0))
      (if q.val ∣ m then q.val • a else 0) := by
  by_cases d : q.val ∣ m
  · rw [ite_eq_left d]
    have e : m / q.val * (roundBox q).det = q.val * m := by
      rw [det_roundBox, sq, ← mul_assoc, Nat.div_mul_cancel d, mul_comm]
    exact (packet_ends _ e (h d)).map (nsmulAddMonoidHom q.val)
  rw [ite_eq_right d]
  apply Totals.zero.congr
  rintro ⟨C,hC⟩
  have : ¬ Ends C (roundBox q) := by
    rintro ⟨A,rfl⟩
    rw [map_mul, det_roundBox, mul_comm A.det, sq, mul_assoc] at hC
    exact d ⟨_,Nat.eq_of_mul_eq_mul_left q.property.pos hC.symm⟩
  simp [this]

theorem packet_step (f : Box → W) (parts : BranchIndex q → W) (extra : W)
    (h : ∀ i, PacketSum m (fun A => f (A * branch q i)) (parts i))
    (j : q.val ∣ m → PacketSum (m / q.val) (fun A => f (A * roundBox q)) extra) :
    PacketSum (q.val * m) f
      ((∑ i, parts i) - if q.val ∣ m then q.val • extra else 0) := by
  have row (i) := packet_ends (branch q i)
    (show m * (branch q i).det = q.val * m by rw [det_branch, mul_comm]) (h i)
  apply ((Totals.sum row).sub (packet_round q j)).congr
  rintro ⟨C,hC⟩
  change (∑ i, if Ends C (branch q i) then f C else 0) -
    q.val • (if Ends C (roundBox q) then f C else 0) = f C
  by_cases d : Ends C (roundBox q)
  · simp [d, ends_round q d, Fintype.card_option, add_smul]
  obtain ⟨i,hi,un⟩ := unique_end q ⟨m,hC⟩ d
  rw [ite_eq_right d, smul_zero, sub_zero, Fintype.sum_eq_single i, ite_eq_left hi]
  exact fun i' ne => ite_eq_right (fun e => ne (un i' e))

end OAI.NumberTheory.RankCircuits.XL.Cross
