module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Frame
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Higher
public import OAI.NumberTheory.Langlands.FundamentalCurve.GameBasic

/-!
# The game for a framed operator model

Given a model, framing (realization on words of the pool), and class
of denominators, take the background operators specified by
`fc:topos:operators` on every word (constant scalars only in the empty
context). Along with a palette in each context this gives a game and thus
the chart system used at the curve level.

This file defines the game in terms of the data. For signature
convenience we define this even if there can be no such background, by
a default trivial game (so no Prop arguments required by this construction).
To establish that the construction works in a particular situation and
gives the background prescribed in the manuscript, one must prove
`Configured` (and verify the underlying framed model). In particular
this ensures that membership in the pooled background (at a word) is
equivalent to *on that same word* having a background operator
in the sense of `Wires.Denoms.Background`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms

open CategoryTheory Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {V : Type}

/-- A choice of background subalgebras stable under substitutions. -/
structure Layers (G : Ground) {P : Pool V} (m : Model k P) where
  layer (c : Context G.Z) : Shadow.Background (fun _ : c.Pose => m)
  stable {c d : Context G.Z} (u : c ⟶ d)
      {I : Finset P.I} {f : d.Pose → m.R} :
    f ∈ (layer d).bg I → f ∘ u.act ∈ (layer c).bg I

instance {P : Pool V} (m : Model k P) : Nonempty (Layers G m) := by
  refine ⟨⟨(fun c => ⟨fun _ => ⊥, monotone_const, ?_, ?_⟩), ?_⟩⟩
  · intro I f hf p
    obtain ⟨a,rfl⟩ := Algebra.mem_bot.mp hf
    exact (m.onWord I).algebraMap_mem a
  · intro I f q hf
    obtain ⟨a,rfl⟩ := Algebra.mem_bot.mp hf
    refine Algebra.mem_bot.mpr ⟨a, funext fun p => ?_⟩
    exact ((m.move q).commutes a).symm
  · intro c d u I f hf
    obtain ⟨a,rfl⟩ := Algebra.mem_bot.mp hf
    exact Algebra.mem_bot.mpr ⟨a,rfl⟩

variable {P : Pool W.Live} {m : Model k P}

/-- Identification with the per-word background. -/
structure Frames (D : W.Denoms) (F : W.Frame m) (d : Layers G m) : Prop where
  put_iff {c : Context G.Z} (hc : 0 < c.n) (w : P.Word)
      (f : c.Pose → Mor w.obj w.obj) :
    (fun p => F.put w (f p)) ∈ (d.layer c).bg w.rows ↔ D.Background c f
  empty {c : Context G.Z} (hc : c.n = 0) (I) : (d.layer c).bg I = ⊥

variable (D : W.Denoms) (F : W.Frame m)

open scoped Classical in
/-- Pick the layers of the model. -/
def layers : Layers G m :=
  if h : ∃ d, D.Frames F d then h.choose else Classical.ofNonempty

/-- The model has the prescribed background. -/
def Configured : Prop := D.Frames F (D.layers F)

theorem configured_of {d} (hd : D.Frames F d) : D.Configured F := by
  have h : ∃ d, D.Frames F d := ⟨_, hd⟩
  rw [Configured, layers, dite_eq_left h]
  exact h.choose_spec

/-- Weak denominator used to transport gates between charts. -/
def OnPool (U : Pattern G.Z) (d : G.Z → G.Z → m.R) : Prop :=
  d = 1 ∨ ∃ (V : Pattern G.Z), V ≤ U ∧
    ∃ (w : P.Word) (g : G.Z → G.Z → Mor w.obj w.obj), D.Has V g ∧
      ∀ x y, F.put w (g x y) = d x y

/-- The game for the framed model. -/
abbrev game (s : Scores A m.R)
    (p : (c : Context G.Z) → Palette (fun _ : c.Pose => m)) : Game G k where
  Wire := W.Live
  pool := P
  model := m
  stage c := ⟨(D.layers F).layer c, p c⟩
  bg_subst := (D.layers F).stable
  depth := s.nu
  Denom := D.OnPool F

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
