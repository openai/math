module

public import OAI.NumberTheory.ShaFiniteness.Assembly.Rounds
public import OAI.NumberTheory.ShaFiniteness.Edge.Packet

/-!
# Independent packets, jointly forming a trial
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : Param} {n k : ℕ}

/-- A packet at each step, on disjoint bits, jointly giving the marker word. -/
structure Batch (u : Param) (n k : ℕ) where
  packet : Step n k → Packet u
  disj : Pairwise (fun i j => Disjoint (packet i).bits (packet j).bits)
  l : Layout u (Word u n k)
  mark (x) : l.mark x = fun i => (packet i).full x

lemma Batch.exists_batch (u : Param) (n k : ℕ) : Nonempty (Batch u n k) := by
  obtain ⟨p,h,-⟩ := Packet.exists_family u (Step n k) infinite_univ
  let r : Reg (Word u n k) := Reg.pi (fun i => (p i).full) h
  have : ∃ a : ℕ, Nat.card u.Γ = 2 ^ a := by
    rw [u.card_Γ, u.D_dyadic, ← pow_mul]; exact ⟨_,rfl⟩
  obtain ⟨y,d⟩ := Reg.exists_disjoint this.choose_spec r.bits
  exact ⟨p, h, ⟨y,r,d⟩, fun _ => rfl⟩

namespace Batch
variable (b : Batch u n k)

abbrev bits (i : Step n k) : Set ℕ := (b.packet i).bits

lemma disjoint : Pairwise (fun i j => Disjoint (b.bits i) (b.bits j)) :=
  fun _ _ h => Finset.disjoint_coe.mpr (b.disj h)


lemma tag_eq (q e) :
    tags q e ∘ b.l.mark = fun x i => (b.packet i).tag q e x := by
  funext x i
  rw [Function.comp_apply, b.mark]
  rfl

lemma balanced (q e) : Balanced (tags q e ∘ b.l.mark) := by
  rw [b.tag_eq]
  exact Balanced.pi (fun _ => Packet.balanced_tag ..) (fun _ => Packet.tag_dep ..) b.disjoint

lemma locs_eq (x) : locs (b.l.mark x) = fun i => (b.packet i).m x := by
  rw [b.mark]; rfl

lemma m_dep (i) : DependsOn (b.packet i).m (b.bits i) :=
  fun _ _ h => (b.packet i).m.dep (fun _ hj => h _ ((b.packet i).m_subset hj))

lemma m_bal : Balanced (fun x i => (b.packet i).m x) :=
  Balanced.pi (fun _ => Reg.balanced _) b.m_dep b.disjoint

lemma full_bal : Balanced (fun x i => (b.packet i).full x) :=
  Balanced.pi (fun _ => Reg.balanced _) (fun _ => Reg.dep _) b.disjoint

end Batch
end Assembly
end OAI.NumberTheory.ShaFiniteness
