module

public import OAI.NumberTheory.Langlands.Law.Branch.Script
public import OAI.NumberTheory.Langlands.NFlag.Erase

/-!
# Read the script into a flag

Matrix requests used to move, control or blank positions of a script.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace NFlag

variable {A : Ac} [Abel A]
  {X : A} {K : Type*} [Finite K] {n k : ℕ}

theorem close_of_loss_map {F G : NFlag n (Sb (copies K X))}
    (h : Loss (bipro.map (fun _ => aid X)) F G k)
    (g : Loss (bipro.map (fun _ => aid X)) G F k) :
    Close F G k := by
  rw [bipro.map_aid] at h g
  exact ⟨fun i => by simpa using Mor.sends_iff_push.mp (h i),
    fun i => by simpa using Mor.sends_iff_push.mp (g i)⟩

end NFlag
namespace Law.Branch
open NFlag

variable {A : Ac} [Abel A] {P X : A}
  {K Z α : Type*} [Finite K] [Fintype Z] [Fintype α]
  {ε : α} {n k : ℕ}

namespace Script

variable (s : Script Z ε X)

def Free (F : NFlag n (Sb (copies K X))) : Prop :=
  ∀ z a, Loss (bipro.map (fun _ => s.letter z a)) F F 0

omit [Fintype α] in
theorem Free.allWords {s : Script Z ε X}
    {F : NFlag n (Sb (copies K X))} (h : s.Free F) (w) :
    Loss (bipro.map (fun _ => s.feed.act w)) F F 0 :=
  s.spell_induction (fun f => Loss (bipro.map (fun _ => f)) F F 0)
    (by rw [bipro.map_aid]; exact F.loss_id 0)
    (fun _ _ a b => by simpa [bipro.map_seq_map] using a.seq b)
    (fun _ _ => h _ _)

abbrev Tape (α Z K : Type*) := (Z → α) × K
abbrev Request (α Z K : Type*) := Matrix (Tape α Z K) (Tape α Z K) ℚ

variable [QLinear A] {F : NFlag n (Sb (copies (Tape α Z K) X))}

def twist (α K : Type*) (u : Equiv.Perm Z) : Request α Z K :=
  Feed.route (fun _ w => some (w ∘ u))

theorem close_turn (u : Equiv.Perm Z)
    (h : F.MatLoss (twist α K u) k) (h' : F.MatLoss (twist α K u.symm) k) :
    Close (F.feed s.feed) (F.feed (s.turn u).feed) k := by
  apply close_of_loss_map
  · apply lossRouteId _ h
    intro i w
    rw [Mor.seq_aid, feed_turn s u]
    rfl
  · apply lossRouteId _ h'
    intro i w
    rw [Mor.seq_aid, Option.elim_some, feed_turn s u,
      show (w ∘ _) ∘ u = w by ext; simp]

theorem loss_translate [Tensor A] (u : Equiv.Perm Z) (e : IsoA X X)
    (he : ∀ z a, (Port.ofIso e).insert (s.letter z a) = s.letter (u z) a)
    (free : Loss (bipro.map (fun _ => e.hom)) F F 0)
    (h : F.MatLoss (twist α K u.symm) k) :
    Loss (bipro.map (fun _ => e.hom)) (F.feed s.feed) (F.feed s.feed) k :=
  lossRoute _ e.hom h free (fun _ => s.feed_turn_iso u e he)

variable [DecidableEq Z]

def reset (ε : α) (K : Type*) (z : Z) : Option α → Request α Z K := by
  classical
  exact fun
    | none => Feed.route (fun _ w => some (Function.update w z ε))
    | some a => Feed.route (fun _ w => if w z = a then some w else none)

theorem close_blank (z : Z) (free : s.Free F)
    (h : ∀ a, F.MatLoss (reset ε K z a) k) :
    Close (F.feed s.feed) (F.feed (s.blank z)) k := by
  classical
  apply close_of_loss_map
  · refine lossRouteSum (fun a _ w => if w z = a then some w else none)
      (s.letter z) ?_ (free z) ?_
    · intro a
      simpa only [reset] using h (some a)
    intro i w
    rw [Finset.sum_eq_single (w z)]
    · simpa [blank] using s.extract' w z
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  · refine lossRouteId (fun _ w => some (Function.update w z ε)) ?_ ?_
    · simpa only [reset] using h none
    intro i w
    simpa using (s.update_unit w z).symm

def control (p : K → Z) (f : α → Option α) : Request α Z K :=
  Feed.route (fun i w => (f (w (p i))).map (Function.update w (p i)))

theorem loss_control (p : K → Z) (f : α → Option α) (g : K → Mor X X)
    (m : ∀ i a, s.letter (p i) a ≫ₐ g i = (f a).elim 0 (s.letter (p i)))
    (h : F.MatLoss (control p f) k) :
    Loss (bipro.map g) (F.feed s.feed) (F.feed s.feed) k :=
  lossRouteId (fun i w => (f (w (p i))).map (Function.update w (p i))) h
    (fun i w => s.action w _ _ f (m i))

end Script
end Law.Branch
end OAI.NumberTheory.Langlands
