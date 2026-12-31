module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Studio
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Canvas.Recipe

/-!
# Transfer interface for calibration

A recipe has letter matrices (`Harness`, its first and last gates)
and a paint palette (`Palette`, its middle gate). Its probes are
positive graph directions tested on indicated inputs. The transfer
property compares pairings against such probes from one window to
the next.

Besides a stationary-probe comparison there are two key moving
experiments:

* Hermite (`herm`): test many source palettes at their columns of
  powers. Transfer to a single target palette, on the **whole** tag
  block. This also requires bounds on an auxiliary scratch.
* Final transfers (`finish`): separately for each column, again many
  to one. The same *target layout* can be used across columns.

The palettes, moves and columns appearing here are specified by a
`Pens`. The `Pens.Valid` identities are separate, not a premise in
these experiments since the transfer bridge uses stronger and more
geometric input.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

abbrev Run.Dab (r : Run) (M : ℕ → Type) := r.Stamp M false false

structure Harness (r : Run) (M : ℕ → Type) where
  f : Matrix r.C.Work r.C.Tags (r.Dab M)
  h : Matrix r.C.Out r.C.Out (r.Dab M)

variable {r : Run} {M : ℕ → Type}

namespace Ink

variable {R : Type} [Ring R] (ink : Ink r M R)

def gate (H : Harness r M) (G : r.Palette) : Matrix r.C.Out r.C.Tags R :=
  r.C.recipe (H.f.map ink.post.ev)
    (fun b k => (ink.dye b).mapMatrix (G b k)) (H.h.map ink.post.ev)

def echo (u : ℕ → ℕ) : Matrix r.C.Tags Unit R :=
  Matrix.of fun k _ => ink.dye false (r.dyeNum false u) ^ k.val

theorem echo_apply (u k x) :
    ink.echo u k x = ink.dye false (r.dyeNum false u) ^ k.val := rfl

end Ink

namespace Studio

open PageMatrix

variable (s : Studio r M)

def probe (θ : r.Ship) (H : Harness r M) (G : r.Palette)
    {A : Type} [Fintype A] (c : Matrix r.C.Tags A s.R) : s.S :=
  (s.book θ).cpos (r.C.flagCol (s.ink.gate H G) * c)

def whole (θ : r.Ship) (H : Harness r M) (G : r.Palette) : s.S :=
  (s.book θ).cpos (r.C.flagCol (s.ink.gate H G))

/-- Scratch condition: nonnegative testing both ways on plain
idempotents in `Canvas.auxIn`. -/
structure Bare (x : s.S) : Prop where
  pos (θ) {e} : Plain s.post.proj e → IsIdempotentElem e →
    0 ≤ pairing x ((s.book θ).pos (box r.C.auxIn e))
  neg (θ) {e} : Plain s.post.proj e → IsIdempotentElem e →
    0 ≤ pairing x ((s.book θ).neg (box r.C.auxIn e))

end Studio

namespace Triptych

structure Transfers (T : Triptych r M) (P : Pens r) : Prop where
  steady (p : Phase) (θ : r.Ship) (hθ : r.Docked p.narrow θ)
      (H : Harness r M) (G : r.Palette) (k x) :
    pairing x ((T.stage p.broad).probe θ H G (r.C.button k)) ≤
      pairing (T.fall p x) ((T.stage p.narrow).probe θ H G (r.C.button k))
  herm (g : r.Mast) (H : Harness r M) (x) (hx : T.first.Bare x)
      (h : ∀ s, 0 ≤ pairing x (T.first.probe (P.hShip g s) H (P.h s)
        (T.first.ink.echo (P.u s)))) :
    0 ≤ pairing (T.fall .herm x) (T.second.whole (P.hShip' g) H P.h')
  finish (g : r.Mast) (H : Harness r M) (k x)
      (h : ∀ s, 0 ≤ pairing x (T.second.probe (P.fShip g k s) H (P.f k s)
        (r.C.button k))) :
    0 ≤ pairing (T.fall .finish x) (T.third.probe (P.fShip' g) H (P.f' k) (r.C.button k))

end Triptych

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
