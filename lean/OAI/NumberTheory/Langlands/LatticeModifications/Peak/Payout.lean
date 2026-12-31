module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Legacy.Link.Import
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Static

/-!
# Payout interface

One side worth of static questions. A request is specified by rational
aperture `a` and **total static width** `b` (including the width of the
Y satellite, not including the width of the variable X seed or of a query
packet on the active side). In the peak tester, use any packet `w` of rank
one accounting for this aperture and the passive slot's contribution; that
is, for the width `(b - satellite) H_passive` (`H` a specified line direction).

The enhanced functor `F` from active tester to peak tester is specified
on packets as the given legacy import with prefix `w`. We do *not* require
this to make sense at every `w`, as e.g. the prefix may cause token overlaps;
`AllRates` holds for any static request well-defined in the sense above.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open _root_.CategoryTheory DG PIT Lab


variable {I : Type} {A : Machine I} {D D' : Type} [AddCommGroup D] [AddCommGroup D']
  {R : Turret} {l : Legacy R A D D'}
  {ι ι' : Type} {e : Edict A D ι} {E : Edict (R.machine A) D' ι'}
  (h : l.Link e E)

namespace Legacy.Link

def Fits (w : E.Packet) : Prop :=
  ∀ p : e.Packet, E.program.ok (w.val * (h.packet p).val)

@[instance_reducible] def prepend {w} (ok : h.Fits w) (p : e.Packet) : E.Packet :=
  ⟨_,ok p⟩

/-- Packet contract including action on generators. -/
def Over (w : E.Packet) (F : Enh e.program.test.T E.program.test.T) : Prop :=
  ∃ ok : h.Fits w,
  ∃ i : ∀ p : e.Packet,
    F.h.obj (e.program.test.gen.obj p) ≅ E.program.test.gen.obj (h.prepend ok p),
  ∀ (p q : e.Packet) (f), e.program.Go false p.val q.val f →
    F.h.map (e.program.test.gen.map (e.program.arrow p q f)) ≫ (i q).hom =
      (i p).hom ≫ E.program.test.gen.map
        (E.program.arrow (h.prepend ok p) (h.prepend ok q) ((l.act f).wl w.val.box))

end Legacy.Link

/-- Static prefix and aperture questions. `target` is determined by
the geometry: in Mount coordinates, aperture a, width
`(b - satellite) H_passive`, vertical cost coordinates zero. -/
structure Asked (target : ℚ → ℚ → (ι' → ℚ)) (a b : ℚ)
    (w : E.Packet) (F : Enh e.program.test.T E.program.test.T) : Prop where
  pos : 0 < a
  label : E.program.test.label w = target a b
  rank : E.program.test.rank w = 1
  over : h.Over w F

/-- There is at least one way to ask each question. -/
def CanAsk (target : ℚ → ℚ → (ι' → ℚ)) : Prop :=
  ∀ (a b : ℚ), 0 < a → ∃ w F, Asked h target a b w F

variable {σ : Type} {L : Lab σ}

/-- For one side, all static assessments are compatible with the score.

Used only in **pairs**, X and Y, sharing `M,K,c,inp,s,X`. The sequence X
comes from a source via lifting beta-raw seeds to a peak representation;
`inp` the apex fare for that source, `c` a normalization factor
(*not* including aperture to the d). -/
def AllRates (target : ℚ → ℚ → (ι' → ℚ))
    (B : Branch e.program.test L) (H : σ → ℚ) (i : Side)
    (M : Metal) (K : Key) (c : ℝ) (inp : ℂ → Fare) (s : Score)
    (X : Diag seq (E.program.test.Rep M.C)) : Prop :=
  ∀ a b w F, Asked h target a b w F →
    B.Assessed H M K inp s i a b (c * (a:ℝ)^K.d) ((F.pre M.C).enh.comp X)

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
