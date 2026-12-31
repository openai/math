module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Parade
public import OAI.NumberTheory.Langlands.Fair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotMeet
import OAI.NumberTheory.Langlands.ED.PencilBasic
import OAI.NumberTheory.Langlands.ED.DomainBasic
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Parades in broad widths

At widths sufficiently large relative to mass, we have slots for
longer profiles as well. Same price formula, and for shorter profiles
the restrictions are compatible with evaluation.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Parade

open ArithmeticIntersections ED
open scoped Ac

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {d : Type} [Fintype d]

/-- Upper domain of broad widths for an eligible profile, on a valid parade. -/
structure Broad (F : Parade P L G d) (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)
    (D : Set (Width d)) (w : ℝ) (f : Profile G) : Prop where
  setup : Fair l m
  scalar : s.Valid
  valid : F.Valid l m s
  upper : Upper D
  zero : 0 ∈ D
  eligible : l.Eligible f
  wide {W} : W ∈ D → f.mass < w + F.shift W

variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {F : Parade P L G d} {D : Set (Width d)} {w : ℝ}
variable {f g : Profile G}

namespace Broad

variable (h : F.Broad l m s D w f)
include h

theorem smaller (hg : l.Eligible g) (le : g ≤ f) : F.Broad l m s D w g :=
  { h with
    eligible := hg
    wide hw := lt_of_le_of_lt (Profile.mass_le_mass le) (h.wide hw) }

theorem sub : D ⊆ F.domain w :=
  fun _ hw => lt_of_le_of_lt f.mass_nonneg (h.wide hw)

theorem tape : IsPencil s.target D (F.T w) :=
  (h.valid.tape ⟨_,h.sub h.zero⟩).mono h.upper.domain h.sub

theorem run (W) : Fair (F W).label m :=
  (h.valid.obj W).fair h.setup

variable [SetupPricesAPI] {W : Width d}

theorem slots (W) : (F W).label.HasSlots := (h.run W).prices.slots

theorem ok (hw : W ∈ D) : l.SlotOK (w + F.shift W) f :=
  h.setup.prices.broad h.eligible (h.wide hw)

variable [RatesAPI]

theorem ok' (hw : W ∈ D) : (F W).label.SlotOK (w + F.shift W) f := by
  rw [((h.valid.obj W).fair_rates h.setup).slotOK]
  exact h.ok hw

theorem rank (hw : W ∈ D) : brank (F.slot w f W) = f.mass :=
  ((h.valid.obj W).fair_slot h.setup (h.ok hw)).1

theorem degree (hw : W ∈ D) :
    bdeg (F.slot w f W) = l.slotCost f + (w + F.shift W - f.mass) * f.moment :=
  ((h.valid.obj W).fair_slot h.setup (h.ok hw)).2

theorem epic : ∀ W ∈ D, (R.obj.map (F.eval w f W)).Epic :=
  fun W hw => (h.slots W).valid.eval_epic (h.ok' hw) (h.wide hw)

theorem eval_res (k : F.Broad l m s D w g) (hle : g ≤ f) :
    ∀ W ∈ D, F.eval w f W ≫ₐ F.res w f g W = F.eval w g W :=
  fun W hw => (h.slots W).valid.eval_res ⟨k.ok' hw,h.ok' hw,hle⟩ (h.sub hw).le

theorem res_monic (k : F.Broad l m s D w g) (p : F.Broad l m s D w (f ⊔ g)) :
    ∀ W ∈ D, (bip.lift (R.obj.map (F.res w (f ⊔ g) f W))
      (R.obj.map (F.res w (f ⊔ g) g W))).Monic :=
  letI := h.setup.ambient
  fun W hw => (h.slots W).res_monic (h.run W).label (h.run W).tape
    (p.wide hw) (h.ok' hw) (k.ok' hw) (p.ok' hw)

end Broad
end OAI.NumberTheory.Langlands.FundamentalCurve.Parade
