module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Conveyor
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# PACK construction and ranks

Create the duo from its lines, either those of a packet
or arbitrary carried rows.

Also: a fresh packet from a wider spigot, realizing independent
innovations; trivial presentation for one channel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open scoped Ac
variable {N : Ac.{0}} [Tensor N] {Y C E : N} {r : ℕ+} {ρ : N → ℝ}

namespace Channels

private theorem rank_aux (h : Spigot.IsRank ρ) (C : N) (n : ℕ) :
    ρ (bipro (fun _ : Fin (n+1) => C)) = ((n+1 : ℕ) : ℝ) * ρ C := by
  induction n with
  | zero => simpa using h.iso (bipro.singleton (fun _ : Fin 1 => C) 0)
  | succ n ih =>
    let e : Fin (n+2) ≃ Option (Fin (n+1)) := Fintype.equivOfCardEq (by simp)
    let P := biproData (fun _ : Fin (n+1) => C)
    let Q := (BiproData.option (fun _ => C) P).reindex e
    calc
      _ = ρ (bip C (bipro (fun _ : Fin (n+1) => C))) := (h.iso Q.iso).symm
      _ = _ := by rw [h.bip, ih, Nat.cast_add (n+1), Nat.cast_one, add_mul, one_mul, add_comm]

theorem carrier_rank (h : Spigot.IsRank ρ) (r : ℕ+) (C : N) :
    ρ (carrier r C) = (r : ℕ) * ρ C := by
  rcases r with ⟨(_|n),hr⟩
  · cases hr
  · exact rank_aux h C n

variable (c : Channels r C E)

include c in
theorem rank (h : Spigot.IsRank ρ) : ρ E = (r : ℕ) * ρ C :=
  (h.iso c.iso).trans (carrier_rank h _ _)

def desc (x : Fin r → Mor C Y) : Mor E Y := ∑ i, c.proj i ≫ₐ x i

omit [Tensor N] in
theorem inl_desc (x : Fin r → Mor C Y) (i) : c.inl i ≫ₐ c.desc x = x i := by
  rw [desc, Mor.seq_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [← Mor.seq_assoc, c.inl_proj, ite_eq_left rfl, Mor.aid_seq]
  · intro j _ h
    rw [← Mor.seq_assoc, c.inl_proj, ite_eq_right (Ne.symm h), Mor.zero_seq]

variable (x : Option (Fin r) → Mor C (Y ⊗ₒ C))

def pack : Mor E (bip Y Y ⊗ₒ E) :=
  c.desc fun i =>
    x none ≫ₐ Y ◁ₐ c.inl i ≫ₐ bip.inl ▷ₐ _ +
    x (some i) ≫ₐ Y ◁ₐ c.inl 0 ≫ₐ bip.inr ▷ₐ _

theorem code_pack : c.Code (c.pack x ≫ₐ bip.fst ▷ₐ _) (c.pack x ≫ₐ bip.snd ▷ₐ _) x where
  base i := by
    rw [← Mor.seq_assoc, pack, inl_desc]
    simp [Mor.add_seq, ← wr_seq]
  row i := by
    rw [← Mor.seq_assoc, pack, inl_desc]
    simp [Mor.add_seq, ← wr_seq]

end Channels

namespace Packet

open Channels

def make (p : Packet r Y) : Spigot (bip Y Y) :=
  ⟨carrier r p.core, (canonical _ _).pack p.line⟩

theorem shows_make (p : Packet r Y) :
    p.Shows p.make (canonical r p.core) :=
  code_pack _ _

theorem make_rank (p : Packet r Y) (h : Spigot.IsRank ρ) (s : p.Small ρ)
    (g : (r : ℕ) * ρ p.ribbon = 1) : ρ p.make.carrier = 1 := by
  change ρ (carrier _ _) = _
  rw [carrier_rank h, core, h.tensor, s, one_mul, g]

abbrev pipe (r : ℕ+) (Y : N) : N := bipro (fun _ : Option (Fin r) => Y)

/-- Raw tuple. -/
def wide (r : ℕ+) (Y : N) (s : Spigot (pipe r Y)) (D : N) : Packet r Y :=
  ⟨pipe r Y, bipro.proj _, s, D⟩

theorem wide_fresh {s : Spigot (pipe r Y)} (h : s.Hot) (D : N) :
    (wide r Y s D).Fresh := by
  refine ⟨h, bipro.incl (fun _ => Y), fun i j => ?_⟩
  split
  · subst j; exact bipro.incl_proj _ _
  · exact bipro.incl_proj_ne _ ‹_›

def unit (z : Spigot (bip Y Y)) : Packet 1 Y :=
  ⟨_, fun | none => bip.fst | some _ => bip.snd, z, tUnit _⟩

def single (z : Spigot (bip Y Y)) : Channels 1 (unit z).core z.carrier :=
  (Channels.unit z.carrier).coreChange (tRUnit _).symm

theorem single_inl (z : Spigot (bip Y Y)) (i) : (single z).inl i = (tRUnit z.carrier).hom :=
  Mor.seq_aid _

theorem shows_unit (z : Spigot (bip Y Y)) :
    (unit z).Shows z (single z) where
  base _ := by rw [single_inl]; exact RotorSet.carries_runit (z.val ≫ₐ bip.fst ▷ₐ _)
  row _ := by rw [single_inl, single_inl]; exact RotorSet.carries_runit (z.val ≫ₐ bip.snd ▷ₐ _)

theorem single_e (z : Spigot (bip Y Y)) (i) : (single z).e i = aid _ := by
  erw [single, e_coreChange]
  exact Mor.aid_seq _

theorem unit_fresh {z : Spigot (bip Y Y)} (h : z.Hot) : (unit z).Fresh := by
  refine ⟨h, (fun | none => bip.inl | some _ => bip.inr), ?_⟩
  rintro (_|i) (_|j)
  · rw [ite_eq_left rfl]; exact bip.inl_fst Y Y
  · rw [ite_eq_right (by simp)]; exact bip.inl_snd Y Y
  · rw [ite_eq_right (by simp)]; exact bip.inr_fst Y Y
  · rw [ite_eq_left (congrArg some (Channels.unique i j))]; exact bip.inr_snd Y Y

end Packet

theorem Ready.unit {z : Spigot (bip Y Y)} (h : z.Hot) (s : ρ z.carrier = 1) :
    Ready 1 ρ z := ⟨_, Packet.unit_fresh h, s, _, Packet.shows_unit z⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
