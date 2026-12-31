module

import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.NorthWind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Loss
public import OAI.NumberTheory.Langlands.LatticeModifications.PktPerm
import OAI.NumberTheory.Langlands.LatticeModifications.Reroute
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire

/-!
# Whiskering identities at Neutral
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Topology
open scoped Ac

variable {I : Type} {M : Machine I}

theorem Machine.fire_iso {i : I} {a b : Pkt (M.N i) Grade}
    (d : PktPerm a b) : (M.fire i (d.hom _ _)).IsIso := by
  refine ⟨M.fire i (d.inv _ _), ?_, ?_⟩
  · rw [← fire_seq,d.hom_inv, fire_id]
  · rw [← fire_seq,d.inv_hom, fire_id]

namespace Tape

variable (s : Station I) (p : Lamps M) {a b c d : Batch M.N}

theorem neutral_damage (f : Tape M a b) :
    f.Neutral s p ↔ Tendsto (fun i => (p i).damage (M.fire i (f.val i))) s.U.f (𝓝 0) := by
  constructor
  · rintro ⟨hl,hr⟩
    rw [← zero_add (0 : ℝ)]
    exact hl.add hr
  · intro h
    constructor
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun i => (p i).ν_nonneg _) (fun i => (p i).ker_le_damage _)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun i => (p i).ν_nonneg _) (fun i => (p i).coker_le_damage _)

variable (h : ∀ i, (p i).Good)
include h

theorem neutral_perm {f : Tape M a b} {g : Tape M c d}
    (r : ∀ i, PktPerm (a i) (c i)) (t : ∀ i, PktPerm (b i) (d i))
    (e : ∀ i, ((r i).hom _ _).seq (g.val i) = (f.val i).seq ((t i).hom _ _)) :
    f.Neutral s p ↔ g.Neutral s p := by
  rw [neutral_damage,neutral_damage]
  have eq i : (p i).damage (M.fire i (f.val i)) = (p i).damage (M.fire i (g.val i)) := by
    rw [← (h i).damage_seq_iso _ (Machine.fire_iso (t i)),
      ← Machine.fire_seq, ← e,
      Machine.fire_seq,(h i).damage_iso_seq (Machine.fire_iso _)]
  simp only [eq]

theorem neutral_assoc (f : Tape M a b) (c d : Batch M.N) :
    ((f.wr c).wr d).Neutral s p ↔ (f.wr (c.mul d)).Neutral s p :=
  neutral_perm s p h (fun _ => .assoc _ _ _) (fun _ => .assoc _ _ _)
    fun _ => PktPerm.assoc_left ..

theorem neutral_unit (f : Tape M a b) :
    (f.wr (.unit _)).Neutral s p ↔ f.Neutral s p :=
  neutral_perm s p h (fun _ => .right _) (fun _ => .right _) fun _ => PktPerm.right_nat ..

theorem neutral_text_empty (f : Tape M a b) :
    (f.wr (.text M fun _ => ∅)).Neutral s p ↔ f.Neutral s p := by
  have e : Batch.text M (fun _ => ∅) = .unit _ := by
    funext i
    dsimp only [Batch.text,Batch.word]
    rw [deg_empty]
    rfl
  rw [e,neutral_unit s p h]

end Tape

open Supply

theorem Billow.empty (s : Station I) : Billow s 0 (fun _ => ∅) where
  supp _ _ := rfl
  nonneg := le_rfl
  width := .of_forall fun _ => Tokens.width_empty
  allowed := .empty
  plain := .of_forall fun _ => by simp [Tokens.Plain]
  spare := Buffered.empty
  slow := .of_forall fun _ _ _ _ _ => Kit.empty_before _ _

theorem Tape.Floats.neutral {s : Station I} {p : Lamps M} {a b} {f : Tape M a b}
    (h : f.Floats s p) (g : ∀ i, (p i).Good) :
    f.Neutral s p := by
  obtain ⟨_,_,e⟩ := h
  exact (f.neutral_text_empty s p g).mp
    (e _ _ (.empty _) (.of_forall fun _ => by simp))

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
