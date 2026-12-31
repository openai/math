module

public import OAI.NumberTheory.Langlands.Mask.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Call
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting

/-!
# Gate test on the lamp years

Positive words only. At fixed aperture, give a passive column into
the satellite, independent of the root. Uniformity through every
root term; estimates on the slit of width b (any 0 < b ≤ W,
where W is the window), using sufficiently deep finite coupons.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open PIT Supply Filter
open scoped Ac

variable {I C : Type} {M : Machine I}

/-- A beam into a word. -/
structure Beam (M : Machine I) (Y : I → Tokens) where
  D : Battery M
  E : Battery M
  val : ∀ i, Mor (D i) (M.V i (Y i) ⊗ₒ E i)

/-- A coupon test at each cell and depth, with window W. -/
structure BeamTest (p : Lamps M) (C : Type) where
  W : ℝ
  τ : ∀ i, ℝ → Scalar (p i).C
  plate : C → ℝ → Plate p

namespace Beam

variable {Y : I → Tokens} (g : Beam M Y)

def Sized (U : UFrame I) (rate : I → ℝ) : Prop :=
  ∀ᶠ i in U.f, (M.bench i).rank (g.D i) = 1 ∧
    (M.bench i).rank (g.E i) = (rate i)⁻¹

def plug (i) (A : Tokens) :
    Mor (M.V i A ⊗ₒ g.D i) (M.V i (A ∪ Y i) ⊗ₒ g.E i) :=
  Insert.one ((M.book i).mul ..) (g.val i)

variable {p : Lamps M} (q : BeamTest p C)

def bad (i) (A : Tokens) (cs : Finset C) (N b : ℝ) :
    (p i).Cut (M.V i A ⊗ₒ g.D i) :=
  ((q.τ i (q.W-b)).app _).pull (cs.inf fun c =>
    ((p i).eval.map (g.plug i A)).pull
      ((p i).wr ((q.plate c N).cut i _ ⊔ (p i).deep _) _))

def score (i : I) (A : Tokens) (cs : Finset C) (N b : ℝ) : ℝ :=
  (p i).factor * len (p i).C (g.bad q i A cs N b).quot

variable [GeneralizedBooleanAlgebra C]

def Shines (U : UFrame I) (size : I → ℝ) (A : I → Tokens) (Ω : C) (target : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ q.W → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℝ in atTop, ∀ π : Finpartition Ω, ∀ᶠ i in U.f,
      b/q.W * target - ε ≤ g.score q i (A i) π.parts N b / size i

end Beam

variable {p : Lamps M} [GeneralizedBooleanAlgebra C]

/-- Beam through the horizontal ray of roots, at given satellite width y. -/
def Beaming (s : Station I) (S T : Finset ℕ) (H y : Qty)
    (q : BeamTest p C) (Ω : C) (gross : ℚ → ℝ) (mass δ : ℝ) : Prop :=
  ∀ (n : I → Marker) (Y : I → Tokens), Amber (s.onSlots T) y Y n →
    ∃ g : Beam M Y, g.Sized s.U (fun i => mass * s.unit n i) ∧
      ∀ m : I → Marker, (∀ᶠ i in s.U.f, (m i).For s.F ∧ s.Gate (m i)) →
      Slots.markers m T = n →
      ∀ x : ℚ, 0 < x → ∀ A, Amber (s.onSlots S) (x • H) A (Slots.markers m S) →
        g.Shines q s.U (s.unit (Slots.markers m S)) A Ω ((1-δ)*gross x)

lemma Beaming.atMarker {s : Station I} {S T : Finset ℕ} {H y : Qty} {q : BeamTest p C}
    {Ω : C} {gross : ℚ → ℝ} {mass δ : ℝ} (h : Beaming s S T H y q Ω gross mass δ)
    (m : I → Marker) (hm : ∀ᶠ i in s.U.f, (m i).For s.F ∧ s.Gate (m i))
    (Y : I → Tokens) (hY : Amber (s.onSlots T) y Y (Slots.markers m T)) :
    ∃ g : Beam M Y, g.Sized s.U (fun i => mass * s.unit (Slots.markers m T) i) ∧
      ∀ x : ℚ, 0 < x → ∀ A, Amber (s.onSlots S) (x • H) A (Slots.markers m S) →
        g.Shines q s.U (s.unit (Slots.markers m S)) A Ω ((1-δ)*gross x) := by
  have ⟨g, hg, h'⟩ := h _ Y hY
  exact ⟨g, hg, h' m hm rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
