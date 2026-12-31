module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Cast
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Healthy
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.PeelAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Reading
public import OAI.NumberTheory.Langlands.UFrame.Strong

/-!
# Company of casts

At one common final octave, a cast on every dry and wet attending scene.
Comparison of full joint low response even across pitched changes of aperture and
dyadic age. This handles marker calibration under aliasing without an
identification of responses across arbitrary geometry changes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

namespace Farm

abbrev Sky (f : Farm P U) := ∀ i, Skyview (f i).g

variable {f : Farm P U} (y : f.State) (k : f.Sky) (j : I → ℕ)

structure Clear : Prop where
  sound : ∀ᶠ i in U.f, (k i).Sound
  law : f.s.ClearLaw (fun i => (y i).y) k

abbrev generic (B : Box) := f.dry y (fun i => physical (j i) B)

abbrev focusBox (w : Window) (B : Box) (i : I) :=
  k i w (physical (j i) B)

/-- Attending a wet scene. -/
abbrev wet (w : Window) (B : Box) : Visit y where
  pane i := (focusBox k j w B i).Pane
  stage i := (focusBox k j w B i).stage (y i).y

/-- Address at relative pitch `m`. -/
abbrev addr (w : Window) (B : Box) (m : ℤ) : (wet y k j w B).Addr :=
  fun i => (focusBox k j w B i).addr m

structure Company where
  dry {n} (hn : P.d < n) (B : Box) : Cast (generic y j B) n ℂ
  rain {n} (hn : P.d < n) (w : Window) (hp : w.p ∈ P.sig.good) (B : Box) (l : ℤ) :
    Cast (wet y k j w B) n (P.V w.p)

structure Company.Valid {y : f.State} {k : f.Sky} {j} (c : Company y k j) : Prop where
  gen_good (B) : (generic y j B).Good
  wet_good (w) (hp : w.p ∈ P.sig.good) (B) : (wet y k j w B).Good
  focus_dry {n} (hn : P.d < n) (B) :
    (c.dry hn B).Focus (fun _ a => a) 1
  wake {n} (hn : P.d < n) (B) :
    (c.dry hn B).engine.Wake 1
  /-- This wet cast considers the reference pitch (#0) `l` pitches below its own.
  Thus it sees pitch #`r` at relative pitch `r-l`. -/
  focus {n} (hn : P.d < n) (w hp B l r) :
    (c.rain hn w hp B l).Focus (addr y k j w B (r-l)) (P.v w.p r)
  shift {n} (hn : P.d < n) (w : Window) (hp) (A B : Box) (l : ℤ)
    (small : A.band.len ≤ finalBandwidth) (pitch : B.band = pitched w.p A.band l)
    (age : ∃ d, A.age = octave d * B.age) :
    Response.Rigidity.Common ((c.rain hn w hp A 0).engine.graph .low)
      ((c.rain hn w hp B l).engine.graph .low)

end Farm

class Tour : Prop where
  get {P : Seed} {I : Type} {U : UFrame I} {f : Farm P U}
    (hu : U.Strong ℝ) (hf : f.Healthy)
    {y : f.State} (hy : f.Tuned y) {k : f.Sky} (hc : Farm.Clear y k) :
    ∃ j, f.s.Center j ∧ ∃ c : Farm.Company y k j, c.Valid

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
