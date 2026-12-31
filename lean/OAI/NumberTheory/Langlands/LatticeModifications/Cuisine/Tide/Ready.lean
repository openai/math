module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker
public import OAI.NumberTheory.Langlands.LatticeModifications.SlotSplit

/-!
# Year Era scope for Tide Solver
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac
open Stereo

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S}

/-- Strengthened brightness: positive limiting volume on white fares. -/
def Fluid (x : Years K S) (U : UFrame I) (m : S.Records) (F : Face) :=
  ∃ vol, Positive U m.kit F m.scale (x.machine m).book (fun i => (x.lamp m i).cost) vol ∧
    ∀ w, F.White w → 0 < vol (fun c => w c)

structure Ready (U : UFrame I) (p : x.Buttons) (s : ℕ → ℕ) (t : Twin) (m : S.Records) : Prop where
  good : t.Good
  age : ∃ d, x.Age U p s d t.fx m ∧ x.Age U p s d t.fy m ∧ x.Age U p s d t.face m
  left : Fluid x U m t.fx
  right : Fluid x U m t.fy
  fluid : Fluid x U m t.face
  wide : ∀ᶠ i in U.f, ∀ a, ∃ w, (x i).rank w = (x i).bench.rank a
  onTokens : ∀ᶠ i in U.f, ((x.machine m).R i).On (m.kit i).tokens
  split : ∀ᶠ i in U.f, ((x.machine m).book i).SlotSplit (m.kit i).tokens

/-- The conditions used when the face is operated as a whole (no sub-slot
information). Also for activation of a unary Era. -/
structure Primed (U : UFrame I) (p : x.Buttons) (s : ℕ → ℕ) (F : Face) (m : S.Records) : Prop where
  age : ∃ d, x.Age U p s d F m
  fluid : Fluid x U m F
  wide : ∀ᶠ i in U.f, ∀ a, ∃ w, (x i).rank w = (x i).bench.rank a
  onTokens : ∀ᶠ i in U.f, ((x.machine m).R i).On (m.kit i).tokens

variable {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ} {t : Twin} {m : S.Records}

theorem Ready.xy (h : Ready U p s t m) : Primed U p s t.face m :=
  ⟨h.age.imp (fun _ w => w.2.2), h.fluid, h.wide, h.onTokens⟩

theorem Ready.l (h : Ready U p s t m) : Primed U p s t.fx m :=
  ⟨h.age.imp (fun _ w => w.1), h.left, h.wide, h.onTokens⟩

theorem Ready.r (h : Ready U p s t m) : Primed U p s t.fy m :=
  ⟨h.age.imp (fun _ w => w.2.1), h.right, h.wide, h.onTokens⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
