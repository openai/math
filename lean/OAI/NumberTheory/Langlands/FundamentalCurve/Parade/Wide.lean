module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Parade.Broad
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.QuotientPencil
import OAI.NumberTheory.Langlands.ED.PencilBasic
import OAI.NumberTheory.Langlands.ED.DomainBasic
import OAI.NumberTheory.Langlands.ED.Family

/-! # Elliptic structure on broader slots -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Parade

open ArithmeticIntersections ED
open scoped Ac

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {d : Type} [Fintype d]

/-- Candidate slot arrows (even for longer profiles). -/
structure SlotArrows (F : Parade P L G d) (w : ℝ) (f : Profile G) where
  map : ∀ {W V}, Division.Arrow W V → Mor (F.slot w f W) (F.slot w f V)

def slotArrows (F : Parade P L G d) (w : ℝ) (f : Profile G) :
    F.SlotArrows w f :=
  ⟨(F.slot w f).map⟩

variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {F : Parade P L G d} {D : Set (Width d)} {w : ℝ}
variable {f g : Profile G}

@[instance_reducible] def SlotArrows.diagram (x : F.SlotArrows w f) : Diagram d R.B :=
  ⟨(F.slot w f).obj, x.map⟩

/-- Valid broad arrows: pencil exactness and evaluation naturality. -/
structure Wide (F : Parade P L G d) (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)
    (D : Set (Width d)) {w f} (x : F.SlotArrows w f) : Prop extends F.Broad l m s D w f where
  pencil : IsPencil s.target D x.diagram
  natural : (F.T w).Natural x.diagram D (F.eval w f)

theorem Broad.short (h : F.Broad l m s D w f) (hf : l.SlotOK 0 f) :
    F.Wide l m s D (F.slotArrows w f) :=
  ⟨h, (h.valid.slot w hf).mono h.upper.domain (Set.subset_univ _),
    (h.valid.eval w hf).mono h.sub⟩

variable [SetupPricesAPI] [RatesAPI]

private theorem Broad.even (h : F.Broad l m s D w f) :
    Renewal.EvenPrice D (F.slot w f) where
  rank hw i := by
    have d := h.upper.domain
    rw [h.rank (d.axis hw i), h.rank hw, h.rank (d.axis (d.axis hw i) i)]
    ring
  degree hw i := by
    have d := h.upper.domain
    rw [h.degree (d.axis hw i), h.degree hw, h.degree (d.axis (d.axis hw i) i),
      h.valid.score.add (_ + _), h.valid.score.add]
    ring

namespace Wide

variable {x : F.SlotArrows w f} {y : F.SlotArrows w g}
variable (h : F.Wide l m s D x) (k : F.Wide l m s D y)
include h k

theorem res (hle : g ≤ f) :
    x.diagram.Natural y.diagram D (F.res w f g) :=
  Renewal.via_epic h.natural h.epic k.natural (h.eval_res k.toBroad hle)

theorem glue (p : F.Broad l m s D w (f ⊔ g)) :
    ∃ z : F.SlotArrows w (f ⊔ g), F.Wide l m s D z := by
  have e := Renewal.gluePencil
    (q := F.eval w (f ⊔ g))
    p.scalar.effective p.tape h.pencil h.natural k.pencil k.natural
    (p.eval_res h.toBroad le_sup_left) (p.eval_res k.toBroad le_sup_right)
    (h.res_monic k.toBroad p) p.epic p.even
  exact ⟨⟨(Renewal.quot (F.eval w (f ⊔ g))).map⟩, p, e.1, e.2⟩

end Wide
end OAI.NumberTheory.Langlands.FundamentalCurve.Parade
