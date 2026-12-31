module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Boards
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Tow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Swing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hdr.Second
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.WTReady.Gate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flame

/-!
# Master canal seam for wall
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Ordnance Filter

variable {R : Roster}

section
variable {S : Shape R}

def wall (r : S.Rattle) (T : Trait S) : Tow S r.dst where
  rel t x y := r.Joins (T.input.app t) x y
  dot c d := c.g = d.g

variable {r : S.Rattle} {A : Ordnance S}

/-- Supply of genuine arc-lifting lenses. -/
def Tide (F : r.Flame A) (B : Ordnance r.dst) : Prop :=
  ∀ n, 0 < n → ∀ᶠ m in atTop, ∃ s : r.Roll A F.M B m n,
    s.Fair F ∧ Runs (wall r A.T).current s.arch

end

class Wallways (R : Roster) [Subsingleton R.I] : Prop where
  narrow {S : Shape R} {r : S.Rattle} {A : Ordnance S} {B : Ordnance r.dst}
    (m : r.Match A B) {o : r.Spark A} (z : o.Valid) :
    Narrow (wall r A.T).current B.T
  passage {S : Shape R} {r : S.Rattle} (hot : r.Hot)
    (A : Ordnance S) (B : Ordnance r.dst)
    (a : A.WTReady) (b : (B.usingLabels A.D).WTReady)
    (m : r.Match A (B.usingLabels A.D))
    (exactly : r.Exact A.N)
    {o : r.Spark A} (z : o.Valid)
    {F : r.Flame A} (ok : F.Ok) (t : Tide F (B.usingLabels A.D))
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    {dA : Dial S σ} {dB : Dial r.dst τ}
    {E : A.Edition ρ} {g f} (peak : F.Meets dA dB E g f) :
    Passage ((B.usingLabels A.D).alcove dB) E.chart (r.swingChord A B f)
      (wall r A.T).current ∧
    ∀ Y, ∀ᶠ n in atTop, ∀ k,
      ∀ s : r.Roll A F.M (B.usingLabels A.D) k n,
      s.Fair F → Runs (wall r A.T).current s.arch →
      Conveys ((B.usingLabels A.D).alcove dB) E.chart (r.swingChord A B f)
        (wall r A.T).current (wall r A.T).dot s.arch Y

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
