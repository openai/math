module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Reading
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Snap.Deficit

/-!
# Cut interface for weather comparisons

The cone of `Forecast` tables is stable under integration; basic members
are cut-layer loss tables built by arithmetic aperture peeling.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

namespace Scene
variable {S : Static} {κ : Type} [Fintype κ] (X : Scene S κ) {A : Alphabet}

open Classical in
def paint (d : κ → S.Cut A) : X.Cut A :=
  if h : X.Sound then h.fuse (fun i => (X.pane i).st (d i)) else ⊥

lemma Sound.res_paint {X : Scene S κ} (h : X.Sound) (d : κ → S.Cut A) (i : κ) :
    (X.res i).cut (X.paint d) = (X.pane i).st (d i) := by
  rw [paint,dite_eq_left h,Split.cut_fuse]

end Scene

variable {g : Geo} {A : Alphabet}

structure Paint (g : Geo) (A : Alphabet) where
  tag : Bool → Ray g → g.S.Cut A
  bot (τ) : tag false τ ⊓ tag true τ = ⊥
  top (τ) : tag false τ ⊔ tag true τ = ⊤

def Paint.snap (p : Paint g A) {b} (a : Aperture g b) (i : ℤ)
    (Y : g.F.board.Cut A) : Snap (a.scene.Cut A) :=
  ⟨⊤,a.reduce.cut Y,fun t => a.scene.paint (p.tag t ∘ a.rays i)⟩

/-- Adjacent arc splitting. -/
structure SplitArc (a b c : Arc) : Prop where
  left : a.lo = b.lo
  right : a.hi = c.hi
  seam : b.hi = c.lo

/-- Function of base frequency arc, pitch, age. Values are in total
(mass times price) units. -/
abbrev Table := Arc → ℤ → ℝ → ℝ

structure Ahead (w : Window) (a : Arc) (i j : ℤ) (x y : ℝ) : Prop where
  pos : 0 < x
  le : x ≤ y
  gap : x + max (overhead w.p w.len a i) (overhead w.p w.len a j) ≤ y

def lossTable (k : Skyview g) (w : Window) (Y : g.F.board.Cut A) (p : Paint g A) : Table :=
  fun a i x => (x * a.len) * (p.snap (k w (pitchedBox w.p a i x)) i Y).loss

structure Forecast (w : Window) (T : Table) (C E : ℝ) : Prop where
  floor (a i) {x} (hx : 0 < x) : 0 ≤ T a i x
  bound (a i) {x} (hx : 0 < x) : T a i x ≤ (x*a.len) * C
  split {a b c} (h : SplitArc a b c) (i) {x} (hx : 0 < x) :
    T a i x = T b i x + T c i x
  double (a i) {x} (hx : 0 < x) : 2 * T a i x ≤ T a i (2*x) + E
  rises {a i j x y} (h : Ahead w a i j x y) :
    T a i x ≤ T a j y + E
  lip {a i j x y} (h : Ahead w a i j x y) :
    T a j y ≤ T a i x + ((y-x)*a.len) * C + E
  step {a i j x y} (h : Ahead w a i j x y) :
    T a i (2*x) - 2 * T a i x ≤ T a j (2*y) - 2 * T a j y + E

def Skyview.Forecasts (k : Skyview g) : Prop :=
  ∀ (w : Window), g.K.good w.p →
    ∀ {A} (Y : g.F.board.Cut A) (p : Paint g A),
      ∀ e : ℝ, (g.F.cost .low).bill Y ≤ e →
        Forecast w (lossTable k w Y p) 1 (16*e)

/-- Weather interface rests on this arithmetic lemma. -/
class WeatherProof : Prop where
  clear {I : Type} {U : UFrame I} (s : Frame U) {g : I → Geo} {A : I → Alphabet}
      (y : ∀ i, (g i).F.board.Flag (A i)) (k : ∀ i, Skyview (g i)) :
    (∀ᶠ i in U.f, (g i).F.Sound) →
    (∀ᶠ i in U.f, (k i).Sound) →
    (∀ᶠ i in U.f, (k i).Forecasts) →
    s.Grounded g y → s.ClearLaw y k

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
