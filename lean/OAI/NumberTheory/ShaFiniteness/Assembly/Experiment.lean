module

public import OAI.NumberTheory.ShaFiniteness.ActData
public import OAI.NumberTheory.ShaFiniteness.Switches
public import OAI.NumberTheory.ShaFiniteness.Assembly.Trial
public import OAI.NumberTheory.ShaFiniteness.Assembly.Event
public import OAI.NumberTheory.ShaFiniteness.FS.BranchAPI

/-!
# An experiment

The layout, offsets and edge determine the readings and two horizontal
tests for each packet. By preparation we can choose a single switch per
packet realizing both, with the assigned gate belonging to the corresponding
move set on every embedding in the event.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR Terminal

variable {E : Geo} {u : Param} {a : ActData E u} {n k : ℕ}

structure Experiment (a : ActData E u) (n k : ℕ) where
  dim : Dimensions n k
  l : Layout u (Word u n k)
  q : a.arena.Offsets
  τ : Fin k → u.Γ
  e : Fin u.d → ℤ
  balanced (v) : Balanced (tags (q v) e ∘ l.mark)
  switch (i : Step n k) : Switch a.arena (Word u n k)
  ev (i : Step n k) (b : Bool) : Finset (FinEmb a.K a.arena.p)
  sh (i : Step n k) (b : Bool) : FinEmb a.K a.arena.p → Word u n k → u.Γ
  realizes (i b) :
    (switch i).Realizes (ev i b) (sh i b) (fun v => tags (q v) e)
  allowed (i b w) : l.shift (sh i b w) ∈ moves l τ i b

namespace Experiment
variable (x : Experiment a n k)

def read (v) := tags (n := n) (k := k) (x.q v) x.e

def moves : Moves n k := Assembly.moves x.l x.τ

def event (i : Step n k) (b : Bool) : Event u a.script a.arena.p where
  ev := x.ev i b
  gate w := x.l.shift (x.sh i b w)
  mass := by
    rw [← a.script.card_finEmb a.arena.p, ← Nat.card_eq_fintype_card]
    exact (x.realizes i b).mass

include x in
lemma entropy :
    u.h ≤ Real.log (Nat.card (Tags u n k)) ∧
    Real.log (Nat.card (Tags u n k)) ≤ u.L ^ (0.001 : ℝ) * u.h := by
  rw [Tags, Nat.card_fun, Nat.cast_pow, Real.log_pow, ← Param.g, Step, Nat.card_prod,
    Nat.card_fin, Nat.card_fin, Nat.cast_mul, x.dim.blocks, x.dim.digits]
  constructor <;> money

variable [FlagTheory.{1}] {B : Type} {w : VPlace a.K a.arena.p → ℝ}

def test (s : Ops.Site w B) := testR s x.q x.l x.e

lemma ready {s : Ops.Site w B} {q : a.arena.Offsets} (prep : a.arena.Prepared q)
    {bill : ℚ → (B → ℝ) → ℝ}
    (h : ∀ {n k} (x : Experiment a n k),
      Winnable s.meter x.moves (signal s x.l)
        (s.leaf (x.test s)) (fun z => bill z s.budget ≤ 21) target) :
    Ready s q bill := by
  intro n k dim l τ e he bal
  let X (i : Step n k) (w : Word u n k) := (w i).1.1
  let Z (i : Step n k) (w : Word u n k) := (w i).1.2
  let b (i : Step n k) (w : Word u n k) := (w i).2
  choose f ev hf using (fun i => prep e he (τ i.2) _ (X i) (Z i) (b i))
  exact h {
    dim := dim
    l := l
    q := q
    τ := τ
    e := e
    balanced := bal
    switch := f
    ev := ev
    sh i c := a.arena.target q (X i) (b i) (τ i.2) c
    realizes i c := (hf i c).mono (fun _ a => a i) (fun _ _ => rfl)
    allowed i c w := ⟨horiz (q (VPlace.mk w)),rfl⟩
  }

end Experiment
end Assembly
end OAI.NumberTheory.ShaFiniteness
