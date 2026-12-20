module

public import OAI.NumberTheory.RankCircuits.SQ.Dice.Trial

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Trial

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z}

/-- A dial reading another trial: can be forced, with correct marginal
after resampling. -/
structure Dial (u v : Trial k) where
  read : u.D → v.D
  turn : v.D → u.D → u.D
  legal_read : Legal read
  legal_turn : Legal turn
  set (x d) : read (turn x d) = x
  law (f : u.D → z.G.R) (hf : Legal f := by legal) :
    u.avg f = v.avg fun x => u.avg fun d => f (turn x d)

attribute [legal] Dial.legal_read Dial.legal_turn
attribute [simp] Dial.set

variable {u v w t : Trial k}

/-- Read unaffected by turning this other dial. -/
def Dial.Free (a : u.Dial v) (b : u.Dial w) :=
  ∀ x d, a.read (b.turn x d) = a.read d

/-- Dial for first factor. -/
def dial (v w : Trial k) : (v.prod w).Dial v where
  read := ifst
  turn x d := ipair x (isnd d)
  legal_read := by legal
  legal_turn := by legal
  set := by simp
  law f hf := by
    rw [prod_avg v w hf]
    focus_sum
    intro x
    rw [prod_avg v w (by legal)]
    simp

namespace Dial

variable (a : u.Dial v) (b : u.Dial t)

/-- Lift over another trial. -/
def lift (w : Trial k) : (w.prod u).Dial v where
  read d := a.read (isnd d)
  turn x d := ipair (ifst d) (a.turn x (isnd d))
  legal_read := by legal
  legal_turn := by legal
  set := by simp
  law f hf := by
    rw [prod_avg w u hf]
    let g x y := u.avg fun d => f (ipair x (a.turn y d))
    trans w.avg (fun x => v.avg (g x))
    · focus_sum
      intro x
      exact a.law _
    rw [swap w v g]
    focus_sum
    intro x
    rw [prod_avg w u (by legal)]
    simp [g]

theorem lift_free (h : a.Free b) : (a.lift w).Free (b.lift w) := by
  simp [Free,lift,h _ _]

theorem lift_dial : (a.lift w).Free (w.dial u) := by simp [Free,lift,dial]
theorem dial_lift : (w.dial u).Free (a.lift w) := by simp [Free,lift,dial]

end Dial

variable {J : Type} (e : J → Trial k)

private theorem makeOn (s : Finset J) :
    ∃ (u : Trial k) (ds : ∀ j ∈ s, u.Dial (e j)),
      ∀ i j hi hj, i ≠ j → (ds i hi).Free (ds j hj) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Classical.ofNonempty,fun i hi => False.elim (Finset.notMem_empty i hi),
      fun i _ hi => False.elim (Finset.notMem_empty i hi)⟩
  | @insert j s _ ih =>
    obtain ⟨u,g,h⟩ := ih
    refine ⟨(e j).prod u,fun i hi =>
      if h : i = j then
        show ((e j).prod u).Dial (e i) from
        (congrArg (fun i => ((e j).prod u).Dial (e i)) h).mpr ((e j).dial u)
      else (g i ((Finset.mem_insert.mp hi).resolve_left h)).lift _, ?_⟩
    intro p q hp hq n
    dsimp only
    split_ifs with h₁ h₂ h₃
    · exact False.elim (n (h₁.trans h₂.symm))
    · subst p; exact Dial.dial_lift _
    · subst q; exact Dial.lift_dial _
    · exact Dial.lift_free _ _ (h p q _ _ n)

/-- Independent dials with prescribed laws. -/
theorem make [Fintype J] :
    ∃ (u : Trial k) (ds : ∀ j, u.Dial (e j)),
      ∀ i j, i ≠ j → (ds i).Free (ds j) := by
  obtain ⟨u,g,h⟩ := makeOn e .univ
  exact ⟨u,fun j => g j (Finset.mem_univ j),fun i j => h i j _ _⟩

variable {p : z.G.R} {h : Light k p}

theorem Dial.condition (a : u.Dial h.coin) (b : Bool)
    (f : u.D → z.G.R) (hf : Legal f := by legal) :
    u.avg (fun d => if a.read d = std b then f d else 0) =
      (if b then p else 1-p) * u.avg (fun d => f (a.turn (std b) d)) := by
  rw [a.law _]
  refine Eq.trans ?_ (h.conditioned b (fun x => u.avg fun d => f (a.turn x d)))
  focus_sum
  intro x
  simp only [a.set]
  split_ifs
  · rfl
  · exact avg_const ..

end OAI.NumberTheory.RankCircuits.SQ.Setup.Trial
