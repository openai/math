module

public import OAI.NumberTheory.Langlands.Law.Branch.Fit
public import OAI.NumberTheory.Langlands.Law.Swap.Rank

/-! # Evaluation with two choices of aligned operator tuples, varying slot by slot -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac
open Branch Script Port
open bipro hiding map_zero

variable {A : Ac.{0}} [Tensor A]

structure Bank (Z : Type) (H : Bool → A) (P W : A) where
  seed : Port P W
  port (z : Z) (s : Bool) : Port (H s) W
  isolate (z : Z) : ∃ (R : A) (q : Port R W), (∀ s, Apart q (port z s)) ∧ Through seed q ∧
    ∀ z', z' ≠ z → ∀ s, Through (port z' s) q

namespace Bank

variable {Z α : Type} {ε : α} {H : Bool → A} {P W : A}
  (b : Bank Z H P W) (x : ∀ s, Labeling ε (H s))

def script (c : Z → Bool) : Script Z ε W where
  letter z a := (b.port z (c z)).insert ((x (c z)).op a)
  one z := by rw [Labeling.unit, insert_aid]
  comm := by
    intro z y h a u
    obtain ⟨_,_,d,-,t⟩ := b.isolate z
    exact ((d _).symm.right (t y (Ne.symm h) _)).comm ..

variable {R : A} (q : Port R W) (c d : Z → Bool)

private theorem spell (w) (s : Finset Z)
    (h : ∀ y ∈ s, Through (b.port y (c y)) q) :
    ∃ m : Mor R R, ∀ d, (∀ y ∈ s, d y = c y) → (b.script x d).spell s w = q.insert m := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨aid R, fun _ _ => by simp⟩
  | insert y s n ih =>
    obtain ⟨m,t⟩ := ih (fun z l => h z (Finset.mem_insert_of_mem l))
    obtain ⟨p,e⟩ := h y (Finset.mem_insert_self ..)
    refine ⟨m ≫ₐ p.insert ((x (c y)).op (w y)), fun d hd => ?_⟩
    rw [spell_insert _ n, t d (fun z l => hd z (Finset.mem_insert_of_mem l)), insert_seq,
        ← insert_trans, e]
    change _ ≫ₐ (b.port y (d y)).insert ((x (d y)).op (w y)) = _
    rw [hd y (Finset.mem_insert_self ..)]

variable [Fintype Z] [Finite α] {I J : Type} [Finite I] [Finite J]

def map (c : Z → Bool) (I : Type) [Finite I] : Mor (copies (Tape α Z I) W) (copies I W) :=
  (b.script x c).feed.emit I

variable (r : Mor (copies I W) (copies J W))

def Selects (r : Mor (copies I W) (copies J W)) : Prop :=
  ∀ j : J, ∃ i, r ≫ₐ proj _ j = proj _ i

private theorem factor [Fintype (Tape α Z I)] (sel : Selects r)
    (z : Z) (h : ∀ y, y ≠ z → Through (b.port y (c y)) q) :
    ∃ m, ∀ d, (∀ y, y ≠ z → d y = c y) →
      Columnwise q (b.port z (d z)) m
        (fun i : Tape α Z I => (x (d z)).op (i.1 z)) (b.map x d I ≫ₐ r) := by
  classical
  choose s e using sel
  choose f t using fun w => b.spell x q c w (Finset.univ.erase z)
    (fun y h' => h y (Finset.mem_erase.mp h').1)
  refine ⟨fun j i => if i.2 = s j then f i.1 else 0, ?_⟩
  rintro d hd j ⟨w,i⟩
  rw [entry,Mor.seq_assoc,e, ← entry, map, Feed.emit_entry]
  dsimp only
  by_cases a : i = s j
  · rw [ite_eq_left a, ite_eq_left a, extract _ w z, t w d
      (fun y h' => hd y (Finset.mem_erase.mp h').1)]
    rfl
  · simp [a]


variable [Abel A] [Measured A] [TensorMeasured A]
local notation "ν" => Length.sb (len A)

def screen {n : ℕ} (F : NFlag n (Sb (copies (Tape α Z I) P))) (c : Z → Bool) :=
  (F.inflate (b.seed.array _)).feed (b.script x c).feed

theorem mass_screen {n} (F : NFlag n (Sb (copies (Tape α Z I) P)))
    (h : Aligned (fun s => (x s).op)) (sel : Selects r) (k) :
    ν (r.push ((b.screen x F c).ge k)) =
      ν (r.push ((b.screen x F d).ge k)) := by
  classical
  let := Fintype.ofFinite (Tape α Z I)
  let mass a := ν (r.push ((b.screen x F a).ge k))
  have step (a d : Z → Bool) (z : Z) (hd : ∀ y, y ≠ z → d y = a y) : mass a = mass d := by
    obtain ⟨R,q,ap,⟨p,e⟩,rest⟩ := b.isolate z
    obtain ⟨m,fac⟩ := b.factor x q a r sel z (fun y n => rest y n _)
    change ν (r.push ((b.map x a I).push ((b.seed.array _).sub (F.ge k)))) =
      ν (r.push ((b.map x d I).push ((b.seed.array _).sub (F.ge k))))
    rw [← Mor.seq_push, ← Mor.seq_push, ← e, array_trans, sub_trans]
    exact h.mass_pair (h.len_eq ε (fun s => (x s).unit) _ _) (ap _) (ap _)
      (fun i => i.1 z) (fac a (fun _ _ => rfl)) (fac d hd) _
  let g (s : Finset Z) (y) := if y ∈ s then d y else c y
  have eq (s) : mass c = mass (g s) := by
    induction s using Finset.induction with
    | empty => simp [g]
    | insert z s _ ih =>
      exact ih.trans (step _ _ z (fun y n => by simp [g,n]))
  simpa [g,mass] using eq Finset.univ

end Bank
end OAI.NumberTheory.Langlands.Law.Swap
