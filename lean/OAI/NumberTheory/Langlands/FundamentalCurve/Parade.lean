module

public import OAI.NumberTheory.Langlands.Pennant
public import OAI.NumberTheory.Langlands.ED.Score
public import OAI.NumberTheory.Langlands.ED.AmbientDefs

/-!
# Parades

Output data of Paper 2 `fc:alignment:renew`.
At each external width get a pencil module of tapes (on
positive effective widths) and of slots (all widths).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections ED

variable [Division]
variable {R : Arith}

/-- Elliptic diagram together with its tape structure. -/
structure Parade (P : PrimePlaces R) (L : ℝ)
    (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (d : Type) [Fintype d] where
  obj : Width d → Pennant P L G
  map : ∀ {W V}, Division.Arrow W V → (obj W).Map (obj V)

namespace Parade

variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {d : Type} [Fintype d]

instance : CoeFun (Parade P L G d) (fun _ => Width d → Pennant P L G) :=
  ⟨Parade.obj⟩

variable (F : Parade P L G d)

/-- The score function. -/
def shift (W : Width d) : ℝ := (F W).shift

/-- Widths in the pencil domain. -/
abbrev domain (w : ℝ) := effective F.shift w

/-- Tape pencil at external width `w`. -/
@[instance_reducible] def T (w : ℝ) : Diagram d R.B where
  obj W := (F W).T w
  map a := (F.map a).tape w

/-- Slot family, ambient version. -/
@[instance_reducible] def slot (w : ℝ) (f : Profile G) : Diagram d R.B where
  obj W := (F W).slot w f
  map a := (F.map a).slot w f

abbrev eval (w : ℝ) (f : Profile G) (W : Width d) :
    Mor (F.T w W) (F.slot w f W) :=
  (F W).eval w f

abbrev res (w : ℝ) (f g : Profile G) (W : Width d) :
    Mor (F.slot w f W) (F.slot w g W) :=
  (F W).res w f g

abbrev rad (p : Nat.Primes) (u w : ℝ) (f : Profile G) (W : Width d) :
    Mor (F.slot u f W) (F.slot w f W) :=
  (F W).rad p u w f

/-- Basic correctness specification. Slot claims on regular lsc profiles
fitting a box. -/
structure Valid (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R) : Prop where
  obj (W) : (F W).Valid l m
  map {W V} (a : Division.Arrow W V) : (F.map a).Valid l
  score : IsScore F.shift
  tape {w} : (F.domain w).Nonempty → IsPencil s.target (F.domain w) (F.T w)
  slot (w) {f} : l.SlotOK 0 f → IsPencil s.target Set.univ (F.slot w f)

namespace Valid

variable {F} {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}

theorem eval (h : F.Valid l m s) (w) {f} (hf : l.SlotOK 0 f) :
    (F.T w).Natural (F.slot w f) (F.domain w) (F.eval w f) :=
  fun _ _ hw hv a => ((h.map a).eval hw hv hf).symm

theorem res (h : F.Valid l m s) (w) {f g} (hf : l.SlotOK 0 f) (hg : l.SlotOK 0 g)
    (hle : g ≤ f) :
    (F.slot w f).Natural (F.slot w g) Set.univ (F.res w f g) :=
  fun _ _ _ _ a => ((h.map a).res w hf hg hle).symm

theorem rad (h : F.Valid l m s) {p u w f} (hp : p ∈ t.uses) (hle : u ≤ w)
    (hf : l.SlotOK 0 f) :
    (F.slot u f).Natural (F.slot w f) Set.univ (F.rad p u w f) :=
  fun _ _ _ _ a => ((h.map a).rad hp hle hf).symm

end Valid

end Parade
end OAI.NumberTheory.Langlands.FundamentalCurve
