module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Player
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Player.FacetJet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation.SeparationClips
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Vector

/-!
# Relative intervals in the array flag
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac
open Filter Topology

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B B' : Box L} {w : ℝ} {C : R.Bundle} {Y : C.Cut}

namespace Player

variable (h : r.Player C Y)
include h

local notation "S₀" => r.S B w
local notation "col" => AF.sub (tLeft C.gen)
local notation "cyl" => AF.sub (tRight (Bundle.gen (r.S B w)))
local notation "J" => r.arrayJet B w C Y

/-- Rational junction of the grading test (also used on induced tests). -/
structure Plate (h : r.Player C Y) (a : (S₀).Cut) : Prop where
  rational : (S₀).Rational a
  splits : r.Splits B w a
  exact : rk (J ⊓ col a) = rk Y * rk a

/-- Local model on an edge. Rank increment multiplies the admissible error ε.
The mask equation says the edge lies on E. -/
structure Step (h : r.Player C Y) (z : TimeGroup G) (E : Set (TimeGroup G)) (ε : ℝ)
    (a b : (S₀).Cut) : Prop where
  loc : a ⊓ r.mask B w Eᶜ = b ⊓ r.mask B w Eᶜ
  dist : dist (grCut (col a) (col b) J) (grCut (col a) (col b) (cyl (h.model z))) ≤
    (rk b - rk a) * ε

variable [LengthComplete R.G]

private def Dom (r : Roster P L G ι) (B : Box L) (i : ι) (f : Profile G) : Prop :=
  (r.label i).Regular f ∧ f ≤ B.profile

local notation "F₀" => r.facet B w
variable {f g : ι → Profile G}

private lemma plate (d : ∀ i, Dom r B i (f i)) : h.Plate (F₀ f) :=
  ⟨(r.mixer B w).rational (fun i => (d i).1 B _), h.ready.facet_splits B w f,
    h.facet_inter fun i => (d i).2⟩

private lemma loc {E} (e : MeasurableSet E) (le : f ≤ g) (fit : ∀ i, g i ≤ B.profile)
    (small : ∀ i, Function.support (g i - f i : Profile G) ⊆ E) :
    F₀ g ⊓ r.mask B w Eᶜ = F₀ f ⊓ r.mask B w Eᶜ := by
  rw [r.mask_eq B w e.compl, ← h.ready.facet_sup, ← h.ready.facet_sup]
  congr 1; funext i; ext z
  by_cases hz : z ∈ E
  · simp [Set.indicator, hz, max_eq_right (fit i z),
      max_eq_right ((le i z).trans (fit i z))]
  · have q : (g i - f i) z = 0 := not_not.mp (fun k => hz (small i k))
    have eq : f i z = g i z := le_antisymm (le i z) (by simpa [Profile.sub_apply] using q)
    rw [Pi.sup_apply, Pi.sup_apply, Profile.sup_apply, Profile.sup_apply, eq]

/-- Flag refinement. Cells with indicated accuracy of modeling and support,
concatenated across slots. No need for common regularity. -/
lemma refine_plates (Q : (S₀).Cut → (S₀).Cut → Prop)
    (refl : ∀ a, h.Plate a → Q a a)
    (trans : ∀ a b c, h.Plate a → h.Plate b → h.Plate c →
      a ≤ b → b ≤ c → Q a b → Q b c → Q a c)
    (small : ∀ (_ : ι) (z : TimeGroup G), ∃ E ∈ 𝓝 z, MeasurableSet E ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ a b, h.Plate a → h.Plate b → a ≤ b → h.Step z E ε a b → Q a b) :
    Q ⊥ ⊤ := by
  have ph := h.ready.phase
  have anti := h.ready.facet_anti B w
  rw [← h.ready.facet_profile, ← h.ready.facet_zero]
  refine refine_vector (Dom r B) ?_ (fun f g => Q (F₀ g) (F₀ f))
    (fun _ d => refl _ (h.plate d))
    (fun _ _ _ x y z ab bc j k =>
      trans _ _ _ (h.plate z) (h.plate y) (h.plate x) (anti bc) (anti ab) k j)
    ?_ (fun i => ⟨(ph i).label.regular_zero (ph i).tape,bot_le⟩)
    (fun i => ⟨(ph i).label.regular_profile (ph i).tape B,le_rfl⟩)
    (fun _ => bot_le)
  · intro i
    exact ((ph i).separation.splits (ph i).tape (ph i).label).restrict _
      (fun _ _ _ _ l _ => l.trans)
  · intro j z
    obtain ⟨E,nb,e,ε,pos,k⟩ := small j z
    obtain ⟨U,hu,c,hc,bd⟩ := h.thin pos
    have t : Tendsto (· * z) (𝓝 1) (𝓝 z) := by
      have k : Continuous fun x => x * z := continuous_id.mul continuous_const
      simpa only [one_mul] using k.tendsto 1
    refine ⟨_, inter_mem hu (t nb), c, hc, fun f g df dg le sm => ?_⟩
    have fit := fun i => (dg i).2
    refine k _ _ (h.plate dg) (h.plate df) (anti le) ⟨h.loc e le fit ?_,
      bd B w z le fit (fun i => (sm i).mono Set.inter_subset_left le_rfl)⟩
    intro i x hx
    have hx' : x * z⁻¹ * z ∈ E := ((sm i).1 hx).2
    simpa using hx'

end Player

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
