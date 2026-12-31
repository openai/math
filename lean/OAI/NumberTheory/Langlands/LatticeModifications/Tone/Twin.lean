module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Clef
import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Swim
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.Length.WinLength
import OAI.CategoryTheory.Langlands.TailTensorLength

/-!
# Powered tuners

A pair of spectator wires can be inserted compatibly on three matched legs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tone

open CategoryTheory.Langlands
open Filter Mirror
open scoped Ac ENNReal


variable {g : Gear} {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] (k : Clef g C)

lemma Clef.rank (A : g.N) :
    len C (win 1 (k.J A.op)) = g.c.rank A := by
  apply mul_left_cancel₀ g.c.pos.ne'
  have h := k.cost (⊤ : g.c.Cut A) ⊥
  simp [gap, Sb.rk_bot] at h
  simpa only [Length.win_eq _ _ g.c.W, max_eq_left g.c.pos.le, g.c.len_ev] using h

namespace Tuner

variable [Subsingleton (Eval C)]

omit [StarTensor C] [WindowTensor C] in
lemma rank_tensor (A B : FB C) :
    len C (win 1 (A ⊗ₒ B)) = len C (win 1 A) * len C (win 1 B) := by
  obtain ⟨e⟩ := (evalLaw C).nonempty_of_neZero
  have h (X : C) : len C X = evlen e X := by
    rw [← integral_evlen, show (fun u => evlen u X) = (fun _ => evlen e X) from
      funext fun u => by rw [Subsingleton.elim u e]]
    simp
  rw [h, h, h]
  exact evlen_win_tensor e A (killed_win ..)

variable {k} {B D E : g.N} {X Y Z : FB C} (x : Tuner k B X)
    {A F : g.N}

@[instance_reducible]
def power (A : g.N) (h : g.c.rank A = 1) : Tuner k (B ⊗ₒ A) X where
  pad := x.pad ⊗ₒ k.J A.op
  pos := by rw [rank_tensor, k.rank, h, mul_one]; exact x.pos
  e := (k.J.mul B.op A.op).symm.trans
    ((x.e.tensor (.refl _)).trans (tAssoc ..))

lemma power_rank (h : g.c.rank A = 1) :
    len C (win 1 (x.power A h).pad) = len C (win 1 x.pad) := by
  change len C (win 1 (x.pad ⊗ₒ k.J A.op)) = _
  rw [rank_tensor, k.rank, h, mul_one]

variable {x} {y : Tuner k D Y} {z : Tuner k E Z}

def powerFeed (ha : g.c.rank A = 1) (hf : g.c.rank F = 1) (haf : g.c.rank (A ⊗ₒ F) = 1)
    (φ : IsoA z.pad (x.pad ⊗ₒ y.pad)) :
    IsoA (z.power _ haf).pad ((x.power _ ha).pad ⊗ₒ (y.power _ hf).pad) :=
  (φ.tensor (k.J.mul A.op F.op).symm).trans (tInterchange ..)

lemma Matches.power {f : Mor (B ⊗ₒ D) E} {δ : Mor Z (X ⊗ₒ Y)}
    {φ : IsoA z.pad (x.pad ⊗ₒ y.pad)} (h : Matches x y z f δ φ)
    (ha : g.c.rank A = 1) (hf : g.c.rank F = 1) (haf : g.c.rank (A ⊗ₒ F) = 1) :
    Matches (x.power A ha) (y.power F hf) (z.power _ haf)
      (Palet.swim f A F) δ (powerFeed ha hf haf φ) := by
  unfold Matches at h ⊢
  rw [swim_map, h]
  dsimp only [powerFeed, Tuner.power, tInterchange]
  strings

end Tuner
end OAI.NumberTheory.Langlands.LatticeModifications.Tone
