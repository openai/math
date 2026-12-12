module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Defs
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Relabel

/-!
# Full-band calculus

Part of §E8. Assembly specification (`FullBand.Core`) for the core of the
macroscopic pad theory. Properties can be read for arbitrary sequences
of objects via the representation API.

* A sequence is a valid representative if localized and has zero
  self-defects in the macroscopic sense (`BandFamily.Live`). The latter condition
  can equivalently be checked in the full-band convention.
* We use the full-band calculations for all scales: lengths and squared
  distances are additive `Ht` values, even when larger than any real.
* `fullIn` computes using any choice of inner ultrafilters extending
  the cofinite filter (even depending on the outer index); `full`
  is a specialization.
* Dshift is used for nonnegative shifts only.
* Invariance under GL implemented for a varying matrix, assumed
  invertible ultrafilter-eventually.

Elementary operations listed here focus on the real case; complex
convenience API elsewhere.

Following *Arithmetic estimates* and *p-adic Schanuel*; credits as usual (including OAI.NumberTheory.Transcendence.Schanuel etc.).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology LimitStates
open scoped Alphabet

section

variable [Digit] [Arena.Facts] {α : Type}

variable {B : Batch α} {t : Therm} {I : Type} [Finite I] in
def BandFamily.rebase (x : BandFamily B t I) (t' : Therm) : BandFamily B t' I :=
  fun i => (x i).rebase t'

def fullDivision (I J : Type) (p : α × ℕ) :
    FullLabels (I ⊕ J) p ≃+ (FullLabels I p × FullLabels J p) :=
  (radial p.2).divide

def fullRelabel {I J : Type} (e : I ≃ J) (p : α × ℕ) :
    FullLabels I p ≃+ FullLabels J p :=
  (radial p.2).relabel e

namespace FullBand

variable {B : Batch α} {t : Therm} {I : Type} [Finite I] in
def rebase (a : FullBand B t I) (t' : Therm) : FullBand B t' I :=
  (a.rep.rebase t').obj

/-- Representation calculus: scalar observables can all be read on any
representative, and the indicated products show how to represent
the derived object. -/
class Display (B : Batch α) (t : Therm) (I : Type) [Finite I] : Prop where
  length {x : BandFamily B t I} {a} : x.Shows a → x.length = a.length
  Dshift {x y : BandFamily B t I} {a b} : x.Shows a → y.Shows b →
    ∀ ⦃s : ℝ⦄, 0 ≤ s → x.Dshift s y = a.Dshift s b
  sq {x y : BandFamily B t I} {a b} : x.Shows a → y.Shows b → x.sq y = a.sq b

  fullIn {x : BandFamily B t I} {a} : x.Shows a → ∀ u, (x.fullIn u).Shows (a.fullIn u)
  restrict {x : BandFamily B t I} {a} : x.Shows a → ∀ J, (x.restrict J).Shows (a.restrict J)

  lowOut {x y : BandFamily B t I} {a b} : x.Shows a → y.Shows b → (x.lowOut y).Shows (a ⊓ b)
  highOut {x y : BandFamily B t I} {a b} : x.Shows a → y.Shows b → (x.highOut y).Shows (a ⊔ b)
  shift {x : BandFamily B t I} {a} : x.Shows a → ∀ s, (x.shift s).Shows (a.shift s)
  sliceLow {x : BandFamily B t I} {a} : x.Shows a → ∀ s, (x.sliceLow s).Shows (a.sliceLow s)
  sliceHigh {x : BandFamily B t I} {a} : x.Shows a → ∀ s, (x.sliceHigh s).Shows (a.sliceHigh s)

  act [Fintype I] [DecidableEq I] {x : BandFamily B t I} {a} :
    x.Shows a → ∀ ⦃g : α → Matrix I I ℝ⦄, (∀ᶠ i in B.U, IsUnit (g i)) →
      (x.act g).Shows (a.act g)
  tensor {J : Type} [Finite J] {x : BandFamily B t I} {y : BandFamily B t J} {a b} :
    x.Shows a → y.Shows b → (x.tensor y).Shows (a.tensor b)
  gradeQ {J : Type} [Finite J] {x : BandFamily B t (I ⊕ J)} {a} :
    x.Shows a → x.gradeQ.Shows a.gradeQ
  gradeK {J : Type} [Finite J] {x : BandFamily B t (I ⊕ J)} {a} :
    x.Shows a → x.gradeK.Shows a.gradeK
  reindex {J : Type} [Finite J] {x : BandFamily B t I} {a} :
    x.Shows a → ∀ e : I ≃ J, (x.reindex e).Shows (a.reindex e)
  pile {J : Type} [Finite J] {f : J → BandFamily B t I} {a} :
    (∀ j, (f j).Shows (a j)) → (BandFamily.pile f).Shows (FullBand.pile a)

/-- Full-band convention. -/
class Convention (B : Batch α) (t : Therm) (I : Type) [Finite I] : Prop where
  exists_live : ∃ x : BandFamily B t I, x.Live
  le_iff {a b : FullBand B t I} : a ≤ b ↔ a.D b = 0
  live_iff (x : BandFamily B t I) (u) : x.Live ↔ x.Localized ∧ (x.fullIn u).Live

  maxwell_live {x : BandFamily B t I} : x.Localized → x.RMaxwell → x.Live
  cmaxwell_live {x : ComplexBandFamily B t I} : x.Localized → x.Maxwell → x.Live

  band_restrict (a : FullBand B t I) (J) : (a.restrict J).Band t.l t.u
  restrict_D_le (a b : FullBand B t I) (J) : (a.restrict J).D (b.restrict J) ≤ a.D b
  restrict_sq_le (a b : FullBand B t I) (J) : (a.restrict J).sq (b.restrict J) ≤ a.sq b

  fullIn_band (a : FullBand B t I) (u) : (a.fullIn u).Band t.l t.u
  fullIn_D (a b : FullBand B t I) (u) :
    (a.fullIn u).D (b.fullIn u) = B.belowIn u (a.D b)
  fullIn_Dshift (a b : FullBand B t I) (u) {s : ℝ} :
    0 ≤ s → ((a.fullIn u).shift (-s)).D (b.fullIn u) = B.belowIn u (a.Dshift s b)
  fullIn_sq (a b : FullBand B t I) (u) :
    (a.fullIn u).sq (b.fullIn u) = B.belowIn u (a.sq b)
  fullIn_length_sub (a b : FullBand B t I) (u) :
    (a.fullIn u).length - (b.fullIn u).length = B.belowIn u (a.length - b.length)

  fullIn_inf (a b : FullBand B t I) (u) :
    (a ⊓ b).fullIn u = a.fullIn u ⊓ b.fullIn u
  fullIn_sup (a b : FullBand B t I) (u) :
    (a ⊔ b).fullIn u = a.fullIn u ⊔ b.fullIn u

  fullIn_shift (a : FullBand B t I) (s) (u) :
    (a.shift s).fullIn u = (a.fullIn u).shift s
  fullIn_sliceLow (a : FullBand B t I) (s : t.Span) (u) :
    (a.sliceLow s).fullIn u = a.fullIn u ⊓ Obj.anchor _ _ s
  fullIn_sliceHigh (a : FullBand B t I) (s : t.Span) (u) :
    (a.sliceHigh s).fullIn u = a.fullIn u ⊔ Obj.anchor _ _ s

  fullIn_gradeQ {J : Type} [Finite J] (a : FullBand B t (I ⊕ J)) (u) :
    a.gradeQ.fullIn u = (a.fullIn u).gradeQ (fun i => (fullDivision I J i).toEquiv)
  fullIn_gradeK {J : Type} [Finite J] (a : FullBand B t (I ⊕ J)) (u) :
    a.gradeK.fullIn u = (a.fullIn u).gradeK (fun i => (fullDivision I J i).toEquiv)
  fullIn_tensor {J : Type} [Finite J] (a : FullBand B t I) (b : FullBand B t J) (u) :
    (a.tensor b).fullIn u =
      ((a.fullIn u).pack (b.fullIn u)).relabel (fun i => (fullDivision I J i).toEquiv.symm)
  fullIn_reindex {J : Type} [Finite J] (a : FullBand B t I) (e : I ≃ J) (u) :
    (a.reindex e).fullIn u = (a.fullIn u).relabel (fun i => (fullRelabel e i).toEquiv)

class Symmetry (B : Batch α) (t : Therm) (I : Type) [Fintype I] [DecidableEq I] : Prop where
  Dshift_act {g : α → Matrix I I ℝ} : (∀ᶠ i in B.U, IsUnit (g i)) →
    ∀ (a b : FullBand B t I) {s}, 0 ≤ s →
      (a.act g).Dshift s (b.act g) = a.Dshift s b
  length_act {g : α → Matrix I I ℝ} : (∀ᶠ i in B.U, IsUnit (g i)) →
    ∀ (a : FullBand B t I),
      (a.act g).length = a.length - B.eval fun i => t.width * Real.log (g i).det
  sq_act {g : α → Matrix I I ℝ} : (∀ᶠ i in B.U, IsUnit (g i)) →
    ∀ (a b : FullBand B t I), (a.act g).sq (b.act g) = a.sq b
  act_one (a : FullBand B t I) : a.act 1 = a
  act_mul {g h : α → Matrix I I ℝ} :
    (∀ᶠ i in B.U, IsUnit (g i)) → (∀ᶠ i in B.U, IsUnit (h i)) →
    ∀ a : FullBand B t I, a.act (g * h) = (a.act h).act g

end FullBand
end

namespace FullBand

/-- Assembly specification for macroscopic order + full-band calculations.
This form bundles the background arena facts. -/
class Core : Prop extends Arena.Facts where
  display [Digit] {α : Type} (B : Batch α) [B.VanishingBatch] (t : Therm) (I : Type) [Finite I] :
    Display B t I
  convention [Digit] {α : Type} (B : Batch α) [B.VanishingBatch] (t : Therm) (I : Type) [Finite I] :
    Convention B t I
  symmetry [Digit] {α : Type} (B : Batch α) [B.VanishingBatch] (t : Therm)
      (I : Type) [Fintype I] [DecidableEq I] :
    Symmetry B t I

attribute [instance] Core.display Core.convention Core.symmetry

export Convention
  (exists_live le_iff live_iff maxwell_live cmaxwell_live band_restrict restrict_D_le restrict_sq_le
   fullIn_band fullIn_D fullIn_Dshift fullIn_sq fullIn_length_sub fullIn_inf fullIn_sup fullIn_shift
   fullIn_sliceLow fullIn_sliceHigh fullIn_gradeQ fullIn_gradeK fullIn_tensor fullIn_reindex)
export Symmetry (Dshift_act length_act sq_act act_one act_mul)

end FullBand

namespace BandFamily.Shows

export FullBand.Display
  (length Dshift sq fullIn restrict lowOut highOut shift sliceLow sliceHigh act tensor gradeQ gradeK
   reindex pile)

end BandFamily.Shows

variable [Digit] {α : Type} {B : Batch α} {t : Therm} {I : Type} [Finite I]

namespace FullBand

variable [Core] [B.VanishingBatch]

lemma shows (a : FullBand B t I) : a.rep.Shows a :=
  shows_of _ exists_live

lemma live_rep (a : FullBand B t I) : a.rep.Live :=
  a.shows.live

lemma obj_rep (a : FullBand B t I) : a.rep.obj = a :=
  a.shows.eq

lemma full_band (a : FullBand B t I) : a.full.Band t.l t.u := by
  simpa only [fullIn_default] using fullIn_band a default

lemma full_D (a b : FullBand B t I) :
    a.full.D b.full = B.below (a.D b) := by
  simpa only [fullIn_default] using fullIn_D a b default

lemma full_Dshift (a b : FullBand B t I) {s : ℝ} :
    0 ≤ s → (a.full.shift (-s)).D b.full = B.below (a.Dshift s b) := by
  simpa only [fullIn_default] using fullIn_Dshift a b default (s := s)

lemma full_sq (a b : FullBand B t I) :
    a.full.sq b.full = B.below (a.sq b) := by
  simpa only [fullIn_default] using fullIn_sq a b default

lemma full_length_sub (a b : FullBand B t I) :
    a.full.length - b.full.length = B.below (a.length - b.length) := by
  simpa only [fullIn_default] using fullIn_length_sub a b default

lemma full_inf (a b : FullBand B t I) :
    (a ⊓ b).full = a.full ⊓ b.full := by
  simpa only [fullIn_default] using fullIn_inf a b default

lemma full_sup (a b : FullBand B t I) :
    (a ⊔ b).full = a.full ⊔ b.full := by
  simpa only [fullIn_default] using fullIn_sup a b default

lemma full_shift (a : FullBand B t I) (s) :
    (a.shift s).full = a.full.shift s := by
  simpa only [fullIn_default] using fullIn_shift a s default

lemma full_sliceLow (a : FullBand B t I) (s : t.Span) :
    (a.sliceLow s).full = a.full ⊓ Obj.anchor _ _ s := by
  simpa only [fullIn_default] using fullIn_sliceLow a s default

lemma full_sliceHigh (a : FullBand B t I) (s : t.Span) :
    (a.sliceHigh s).full = a.full ⊔ Obj.anchor _ _ s := by
  simpa only [fullIn_default] using fullIn_sliceHigh a s default

lemma full_gradeQ {J : Type} [Finite J] (a : FullBand B t (I ⊕ J)) :
    a.gradeQ.full = a.full.gradeQ (fun i => (fullDivision I J i).toEquiv) := by
  simpa only [fullIn_default] using fullIn_gradeQ a default

lemma full_gradeK {J : Type} [Finite J] (a : FullBand B t (I ⊕ J)) :
    a.gradeK.full = a.full.gradeK (fun i => (fullDivision I J i).toEquiv) := by
  simpa only [fullIn_default] using fullIn_gradeK a default

lemma full_tensor {J : Type} [Finite J] (a : FullBand B t I) (b : FullBand B t J) :
    (a.tensor b).full =
      (a.full.pack b.full).relabel (fun i => (fullDivision I J i).toEquiv.symm) := by
  simpa only [fullIn_default] using fullIn_tensor a b default

lemma full_reindex {J : Type} [Finite J] (a : FullBand B t I) (e : I ≃ J) :
    (a.reindex e).full = a.full.relabel (fun i => (fullRelabel e i).toEquiv) := by
  simpa only [fullIn_default] using fullIn_reindex a e default

instance lattice : Lattice (FullBand B t I) :=
  Function.Injective.lattice full full_injective full_le_full Iff.rfl full_sup full_inf

instance modular : IsModularLattice (FullBand B t I) where
  sup_inf_le_assoc_of_le y _ h := by
    rw [← full_le_full]
    rw [full_inf, full_sup, full_sup, full_inf]
    exact IsModularLattice.sup_inf_le_assoc_of_le _ (full_le_full.mpr h)

omit [Digit] [Core] in
private lemma rebase_sameWitness (t' : Therm) (h : t'.width = t.width) : ∃ s,
    s = t'.l - t.l ∧ t' = t.offset s := by
  refine ⟨_, rfl, ?_⟩
  ext <;> simp [Therm.width] at *
  linarith

lemma fullIn_rebase (a : FullBand B t I) {t' : Therm} (h : t'.width = t.width) (u) :
    (a.rebase t').fullIn u = (a.fullIn u).shift (t'.l - t.l) := by
  obtain ⟨s, hs, rfl⟩ := rebase_sameWitness t' h
  rw [← hs]
  exact fullIn_shift a s u

lemma full_rebase (a : FullBand B t I) {t' : Therm} (h : t'.width = t.width) :
    (a.rebase t').full = a.full.shift (t'.l - t.l) := by
  simpa using a.fullIn_rebase h default

end FullBand

variable [FullBand.Core] [B.VanishingBatch]

namespace BandFamily

lemma Shows.rebase {x : BandFamily B t I} {a} (hx : x.Shows a) {t' : Therm} (h : t'.width = t.width) :
    (x.rebase t').Shows (a.rebase t') := by
  obtain ⟨s, _, rfl⟩ := FullBand.rebase_sameWitness t' h
  exact hx.shift s

lemma Shows.D {x y : BandFamily B t I} {a b} (hx : x.Shows a) (hy : y.Shows b) :
    x.D y = a.D b := hx.Dshift hy le_rfl

lemma Shows.full {x : BandFamily B t I} {a} (hx : x.Shows a) : x.full.Shows a.full := by
  simpa only [FullBand.fullIn_default] using hx.fullIn default

lemma Good.live {x : ComplexBandFamily B t I} (hx : x.Good) : x.Live :=
  FullBand.cmaxwell_live hx.localized hx.maxwell

lemma Good.shows {x : ComplexBandFamily B t I} (hx : x.Good) : x.Shows x.obj := hx.live.shows

lemma Good.obj_maxwell {x : ComplexBandFamily B t I} (hx : x.Good) : x.obj.Maxwell :=
  ⟨_, hx.shows, hx.maxwell⟩

end BandFamily

namespace FullBand

instance : Nonempty (FullBand B t I) := by
  obtain ⟨x, _⟩ := exists_live (B := B) (t := t) (I := I)
  exact ⟨x.obj⟩

lemma restrict_mono (J) : Monotone (fun a : FullBand B t I => a.restrict J) := by
  intro x y le
  apply LimitStates.Obj.le_def.mpr
  exact le_antisymm ((restrict_D_le x y J).trans (le_iff.mp le).le) (Obj.D_nonneg _ _)

lemma onBand_mono (J) : Monotone (fun a : FullBand B t I => a.onBand J) := restrict_mono _

end FullBand

end OAI.NumberTheory.Transcendence.PeriodBounds
