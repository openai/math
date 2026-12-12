module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Dilation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Limit
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandProducts
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Maxwell

/-!
# Maxwell API for objects

Mechanical transfers from StateSpace laws. Moved from FullBand.Maxwell.

Credits as usual (including *Arithmetic estimates* and *p-adic Schanuel*).
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter LimitStates
open scoped Alphabet

variable [Digit] [StateSpace.MaxwellFacts] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}
variable {I J : Type} [Finite I] [Finite J] {P : Type} [Fintype P] [DecidableEq P]

namespace BandFamily.RMaxwell

lemma lowOut {x y : BandFamily B t I} (hx : x.RMaxwell) (hy : y.RMaxwell) :
    (x.lowOut y).RMaxwell :=
  (hx.and hy).mono fun _ hi => StateSpace.RMaxwell.lowOut hi.1 hi.2

lemma highOut {x y : BandFamily B t I} (hx : x.RMaxwell) (hy : y.RMaxwell) :
    (x.highOut y).RMaxwell :=
  (hx.and hy).mono fun _ hi => StateSpace.RMaxwell.highOut hi.1 hi.2

lemma normalizedLow {x y : BandFamily B t I} (hx : x.RMaxwell) (hy : y.RMaxwell) :
    (x.normalizedLow y).RMaxwell :=
  (hx.and hy).mono fun _ hi => StateSpace.RMaxwell.normalizedLow hi.1 hi.2

lemma normalizedHigh {x y : BandFamily B t I} (hx : x.RMaxwell) (hy : y.RMaxwell) :
    (x.normalizedHigh y).RMaxwell :=
  (hx.and hy).mono fun _ hi => StateSpace.RMaxwell.normalizedHigh hi.1 hi.2

lemma tensor {x : BandFamily B t I} {y : BandFamily B t J} (hx : x.RMaxwell) (hy : y.RMaxwell) :
    (x.tensor y).RMaxwell :=
  (hx.and hy).mono fun _ hi => StateSpace.RMaxwell.tensor hi.1 hi.2

lemma dial {x : BandFamily B t I} (hx : x.RMaxwell) (s) :
    (x.dial s).RMaxwell :=
  hx.mono fun _ hi => hi.dial _

lemma rebase {x : BandFamily B t I} (hx : x.RMaxwell) {t' : Therm} (h : t'.width = t.width) :
    (x.rebase t').RMaxwell :=
  hx.mono fun _ hi => hi.rebase h.symm

lemma sliceLow {x : BandFamily B t I} (hx : x.RMaxwell) (s) :
    (x.sliceLow s).RMaxwell :=
  hx.mono fun _ hi => hi.sliceLow _

lemma sliceHigh {x : BandFamily B t I} (hx : x.RMaxwell) (s) :
    (x.sliceHigh s).RMaxwell :=
  hx.mono fun _ hi => hi.sliceHigh _

lemma reindex {x : BandFamily B t I} (hx : x.RMaxwell) (e : I ≃ J) :
    (x.reindex e).RMaxwell :=
  hx.mono fun _ hi => hi.reindex _

lemma gradeQ {x : BandFamily B t (I ⊕ J)} (hx : x.RMaxwell) :
    x.gradeQ.RMaxwell :=
  hx.mono fun _ hi => hi.gradeQ

lemma gradeK {x : BandFamily B t (I ⊕ J)} (hx : x.RMaxwell) :
    x.gradeK.RMaxwell :=
  hx.mono fun _ hi => hi.gradeK

lemma toComplex {x : BandFamily B t I} (hx : x.RMaxwell) :
    x.toComplex.Maxwell :=
  hx.mono fun _ hi => hi.toComplex

lemma act {x : BandFamily B t P} (hx : x.RMaxwell)
    {g : α → Matrix P P ℝ} (hg : ∀ᶠ i in B.U, IsUnit (g i)) :
    (x.act g).RMaxwell :=
  (hx.and hg).mono fun _ hi => StateSpace.RMaxwell.act hi.1 (((Matrix.isUnit_iff_isUnit_det _).mp hi.2).ne_zero)

lemma pile {x : J → BandFamily B t I} (hx : ∀ j, (x j).RMaxwell) :
    (BandFamily.pile x).RMaxwell :=
  (eventually_all.mpr hx).mono fun _ hi => StateSpace.RMaxwell.pile hi

lemma family {x : J → BandFamily B t Unit} (hx : ∀ j, (x j).RMaxwell) :
    (BandFamily.family x).RMaxwell :=
  (pile hx).reindex _

end BandFamily.RMaxwell

namespace BandFamily.Maxwell

lemma lowOut {x y : ComplexBandFamily B t I} (hx : x.Maxwell) (hy : y.Maxwell) :
    (x.lowOut y).Maxwell :=
  (hx.and hy).mono fun _ hi => StateSpace.Maxwell.lowOut hi.1 hi.2

lemma highOut {x y : ComplexBandFamily B t I} (hx : x.Maxwell) (hy : y.Maxwell) :
    (x.highOut y).Maxwell :=
  (hx.and hy).mono fun _ hi => StateSpace.Maxwell.highOut hi.1 hi.2

lemma normalizedLow {x y : ComplexBandFamily B t I} (hx : x.Maxwell) (hy : y.Maxwell) :
    (x.normalizedLow y).Maxwell :=
  (hx.and hy).mono fun _ hi => StateSpace.Maxwell.normalizedLow hi.1 hi.2

lemma normalizedHigh {x y : ComplexBandFamily B t I} (hx : x.Maxwell) (hy : y.Maxwell) :
    (x.normalizedHigh y).Maxwell :=
  (hx.and hy).mono fun _ hi => StateSpace.Maxwell.normalizedHigh hi.1 hi.2

lemma ctensor {x : ComplexBandFamily B t I} {y : ComplexBandFamily B t J} (hx : x.Maxwell) (hy : y.Maxwell) :
    (x.ctensor y).Maxwell :=
  (hx.and hy).mono fun _ hi => StateSpace.Maxwell.ctensor hi.1 hi.2

lemma dial {x : ComplexBandFamily B t I} (hx : x.Maxwell) (s) :
    (x.dial s).Maxwell :=
  hx.mono fun _ hi => hi.dial _

lemma rebase {x : ComplexBandFamily B t I} (hx : x.Maxwell) {t' : Therm} (h : t'.width = t.width) :
    (x.rebase t').Maxwell :=
  hx.mono fun _ hi => hi.rebase h.symm

lemma sliceLow {x : ComplexBandFamily B t I} (hx : x.Maxwell) (s) :
    (x.sliceLow s).Maxwell :=
  hx.mono fun _ hi => hi.sliceLow _

lemma sliceHigh {x : ComplexBandFamily B t I} (hx : x.Maxwell) (s) :
    (x.sliceHigh s).Maxwell :=
  hx.mono fun _ hi => hi.sliceHigh _

lemma creindex {x : ComplexBandFamily B t I} (hx : x.Maxwell) (e : I ≃ J) :
    (x.creindex e).Maxwell :=
  hx.mono fun _ hi => hi.creindex _

lemma cgradeQ {x : ComplexBandFamily B t (I ⊕ J)} (hx : x.Maxwell) :
    x.cgradeQ.Maxwell :=
  hx.mono fun _ hi => hi.cgradeQ

lemma cgradeK {x : ComplexBandFamily B t (I ⊕ J)} (hx : x.Maxwell) :
    x.cgradeK.Maxwell :=
  hx.mono fun _ hi => hi.cgradeK

lemma label {x : ComplexBandFamily B t P} (hx : x.Maxwell)
    {g : α → Matrix P P ℂ} (hg : ∀ᶠ i in B.U, IsUnit (g i)) :
    (x.label g).Maxwell :=
  (hx.and hg).mono fun _ hi => StateSpace.Maxwell.label hi.1 (((Matrix.isUnit_iff_isUnit_det _).mp hi.2).ne_zero)

lemma wire {x : ComplexBandFamily B t P} (hx : x.Maxwell)
    {g : α → Matrix P P ℂ} (hg : ∀ᶠ i in B.U, IsUnit (g i)) :
    (x.wire g).Maxwell :=
  (hx.and hg).mono fun _ hi => StateSpace.Maxwell.wire hi.1 (((Matrix.isUnit_iff_isUnit_det _).mp hi.2).ne_zero)

lemma cpile {x : J → ComplexBandFamily B t I} (hx : ∀ j, (x j).Maxwell) :
    (BandFamily.cpile x).Maxwell :=
  (eventually_all.mpr hx).mono fun _ hi => StateSpace.Maxwell.cpile hi

lemma cfamily {x : J → ComplexBandFamily B t Unit} (hx : ∀ j, (x j).Maxwell) :
    (BandFamily.cfamily x).Maxwell :=
  (cpile hx).creindex _

end BandFamily.Maxwell

section
variable [FullBand.Core]

namespace FullBand.RMaxwell

lemma inf {x y : FullBand B t I} (hx : x.RMaxwell) (hy : y.RMaxwell) :
    (x ⊓ y).RMaxwell := by
  obtain ⟨_, a, b⟩ := hx
  obtain ⟨_, a', b'⟩ := hy
  exact ⟨_, a.lowOut a', b.lowOut b'⟩

lemma sup {x y : FullBand B t I} (hx : x.RMaxwell) (hy : y.RMaxwell) :
    (x ⊔ y).RMaxwell := by
  obtain ⟨_, a, b⟩ := hx
  obtain ⟨_, a', b'⟩ := hy
  exact ⟨_, a.highOut a', b.highOut b'⟩

lemma tensor {x : FullBand B t I} {y : FullBand B t J} (hx : x.RMaxwell) (hy : y.RMaxwell) :
    (x.tensor y).RMaxwell := by
  obtain ⟨_, a, b⟩ := hx
  obtain ⟨_, a', b'⟩ := hy
  exact ⟨_, a.tensor a', b.tensor b'⟩

lemma dial {x : FullBand B t I} (hx : x.RMaxwell) (s) :
    (x.dial s).RMaxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.dial s, b.dial s⟩

lemma rebase {x : FullBand B t I} (hx : x.RMaxwell) {t' : Therm} (h : t'.width = t.width) :
    (x.rebase t').RMaxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.rebase h, b.rebase h⟩

lemma sliceLow {x : FullBand B t I} (hx : x.RMaxwell) (s) :
    (x.sliceLow s).RMaxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.sliceLow s, b.sliceLow s⟩

lemma sliceHigh {x : FullBand B t I} (hx : x.RMaxwell) (s) :
    (x.sliceHigh s).RMaxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.sliceHigh s, b.sliceHigh s⟩

lemma reindex {x : FullBand B t I} (hx : x.RMaxwell) (e : I ≃ J) :
    (x.reindex e).RMaxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.reindex e, b.reindex e⟩

lemma gradeQ {x : FullBand B t (I ⊕ J)} (hx : x.RMaxwell) :
    x.gradeQ.RMaxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.gradeQ, b.gradeQ⟩

lemma gradeK {x : FullBand B t (I ⊕ J)} (hx : x.RMaxwell) :
    x.gradeK.RMaxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.gradeK, b.gradeK⟩

lemma toComplex {x : FullBand B t I} (hx : x.RMaxwell) :
    x.toComplex.Maxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.toComplex, b.toComplex⟩

lemma act {x : FullBand B t P} (hx : x.RMaxwell)
    {g : α → Matrix P P ℝ} (hg : ∀ᶠ i in B.U, IsUnit (g i)) :
    (x.act g).RMaxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.act hg, b.act hg⟩

lemma pile {x : J → FullBand B t I} (hx : ∀ j, (x j).RMaxwell) :
    (FullBand.pile x).RMaxwell := by
  choose a ha hb using hx
  exact ⟨_, BandFamily.Shows.pile ha, BandFamily.RMaxwell.pile hb⟩

lemma family {x : J → FullBand B t Unit} (hx : ∀ j, (x j).RMaxwell) :
    (FullBand.family x).RMaxwell := by
  choose a ha hb using hx
  exact ⟨_, BandFamily.Shows.family ha, BandFamily.RMaxwell.family hb⟩

end FullBand.RMaxwell

namespace FullBand.Maxwell

lemma inf {x y : ComplexBand B t I} (hx : x.Maxwell) (hy : y.Maxwell) :
    (x ⊓ y).Maxwell := by
  obtain ⟨_, a, b⟩ := hx
  obtain ⟨_, a', b'⟩ := hy
  exact ⟨_, a.lowOut a', b.lowOut b'⟩

lemma sup {x y : ComplexBand B t I} (hx : x.Maxwell) (hy : y.Maxwell) :
    (x ⊔ y).Maxwell := by
  obtain ⟨_, a, b⟩ := hx
  obtain ⟨_, a', b'⟩ := hy
  exact ⟨_, a.highOut a', b.highOut b'⟩

lemma ctensor {x : ComplexBand B t I} {y : ComplexBand B t J} (hx : x.Maxwell) (hy : y.Maxwell) :
    (x.ctensor y).Maxwell := by
  obtain ⟨_, a, b⟩ := hx
  obtain ⟨_, a', b'⟩ := hy
  exact ⟨_, a.ctensor a', b.ctensor b'⟩

lemma dial {x : ComplexBand B t I} (hx : x.Maxwell) (s) :
    (x.dial s).Maxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.dial s, b.dial s⟩

lemma rebase {x : ComplexBand B t I} (hx : x.Maxwell) {t' : Therm} (h : t'.width = t.width) :
    (x.rebase t').Maxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.rebase h, b.rebase h⟩

lemma sliceLow {x : ComplexBand B t I} (hx : x.Maxwell) (s) :
    (x.sliceLow s).Maxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.sliceLow s, b.sliceLow s⟩

lemma sliceHigh {x : ComplexBand B t I} (hx : x.Maxwell) (s) :
    (x.sliceHigh s).Maxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.sliceHigh s, b.sliceHigh s⟩

lemma creindex {x : ComplexBand B t I} (hx : x.Maxwell) (e : I ≃ J) :
    (x.creindex e).Maxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.creindex e, b.creindex e⟩

lemma cgradeQ {x : ComplexBand B t (I ⊕ J)} (hx : x.Maxwell) :
    x.cgradeQ.Maxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.cgradeQ, b.cgradeQ⟩

lemma cgradeK {x : ComplexBand B t (I ⊕ J)} (hx : x.Maxwell) :
    x.cgradeK.Maxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.cgradeK, b.cgradeK⟩

lemma label [StateSpace.ComplexFacts] {x : ComplexBand B t P} (hx : x.Maxwell)
    {g : α → Matrix P P ℂ} (hg : ∀ᶠ i in B.U, IsUnit (g i)) :
    (x.label g).Maxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.label hg, b.label hg⟩

lemma wire [StateSpace.ComplexFacts] {x : ComplexBand B t P} (hx : x.Maxwell)
    {g : α → Matrix P P ℂ} (hg : ∀ᶠ i in B.U, IsUnit (g i)) :
    (x.wire g).Maxwell := by
  obtain ⟨_, a, b⟩ := hx
  exact ⟨_, a.wire hg, b.wire hg⟩

lemma cpile {x : J → ComplexBand B t I} (hx : ∀ j, (x j).Maxwell) :
    (FullBand.cpile x).Maxwell := by
  choose a ha hb using hx
  exact ⟨_, BandFamily.Shows.cpile ha, BandFamily.Maxwell.cpile hb⟩

lemma cfamily {x : J → ComplexBand B t Unit} (hx : ∀ j, (x j).Maxwell) :
    (FullBand.cfamily x).Maxwell := by
  choose a ha hb using hx
  exact ⟨_, BandFamily.Shows.cfamily ha, BandFamily.Maxwell.cfamily hb⟩

end FullBand.Maxwell

namespace BandFamily.Good

lemma lowOut {x y : ComplexBandFamily B t I} (hx : x.Good) (hy : y.Good) :
    (x.lowOut y).Good :=
  ⟨(hx.shows.lowOut hy.shows).live.localized, hx.maxwell.lowOut hy.maxwell⟩

lemma highOut {x y : ComplexBandFamily B t I} (hx : x.Good) (hy : y.Good) :
    (x.highOut y).Good :=
  ⟨(hx.shows.highOut hy.shows).live.localized, hx.maxwell.highOut hy.maxwell⟩

lemma ctensor {x : ComplexBandFamily B t I} {y : ComplexBandFamily B t J} (hx : x.Good) (hy : y.Good) :
    (x.ctensor y).Good :=
  ⟨(hx.shows.ctensor hy.shows).live.localized, hx.maxwell.ctensor hy.maxwell⟩

lemma dial {x : ComplexBandFamily B t I} (hx : x.Good) (s) :
    (x.dial s).Good :=
  ⟨(hx.shows.dial s).live.localized, hx.maxwell.dial s⟩

lemma rebase {x : ComplexBandFamily B t I} (hx : x.Good) {t' : Therm} (h : t'.width = t.width) :
    (x.rebase t').Good :=
  ⟨(hx.shows.rebase h).live.localized, hx.maxwell.rebase h⟩

lemma sliceLow {x : ComplexBandFamily B t I} (hx : x.Good) (s) :
    (x.sliceLow s).Good :=
  ⟨(hx.shows.sliceLow s).live.localized, hx.maxwell.sliceLow s⟩

lemma sliceHigh {x : ComplexBandFamily B t I} (hx : x.Good) (s) :
    (x.sliceHigh s).Good :=
  ⟨(hx.shows.sliceHigh s).live.localized, hx.maxwell.sliceHigh s⟩

lemma creindex {x : ComplexBandFamily B t I} (hx : x.Good) (e : I ≃ J) :
    (x.creindex e).Good :=
  ⟨(hx.shows.creindex e).live.localized, hx.maxwell.creindex e⟩

lemma cgradeQ {x : ComplexBandFamily B t (I ⊕ J)} (hx : x.Good) :
    x.cgradeQ.Good :=
  ⟨(hx.shows.cgradeQ).live.localized, hx.maxwell.cgradeQ⟩

lemma cgradeK {x : ComplexBandFamily B t (I ⊕ J)} (hx : x.Good) :
    x.cgradeK.Good :=
  ⟨(hx.shows.cgradeK).live.localized, hx.maxwell.cgradeK⟩

lemma label [StateSpace.ComplexFacts] {x : ComplexBandFamily B t P} (hx : x.Good)
    {g : α → Matrix P P ℂ} (hg : ∀ᶠ i in B.U, IsUnit (g i)) :
    (x.label g).Good :=
  ⟨(hx.shows.label hg).live.localized, hx.maxwell.label hg⟩

lemma wire [StateSpace.ComplexFacts] {x : ComplexBandFamily B t P} (hx : x.Good)
    {g : α → Matrix P P ℂ} (hg : ∀ᶠ i in B.U, IsUnit (g i)) :
    (x.wire g).Good :=
  ⟨(hx.shows.wire hg).live.localized, hx.maxwell.wire hg⟩

lemma cpile {x : J → ComplexBandFamily B t I} (hx : ∀ j, (x j).Good) :
    (BandFamily.cpile x).Good :=
  ⟨(Shows.cpile fun j => (hx j).shows).live.localized,
    Maxwell.cpile fun j => (hx j).maxwell⟩

lemma cfamily {x : J → ComplexBandFamily B t Unit} (hx : ∀ j, (x j).Good) :
    (BandFamily.cfamily x).Good :=
  ⟨(Shows.cfamily fun j => (hx j).shows).live.localized,
    Maxwell.cfamily fun j => (hx j).maxwell⟩

end BandFamily.Good

end

lemma BandFamily.Maxwell.real {x : ComplexBandFamily B t I} (hx : x.Maxwell) : x.RMaxwell :=
  hx.mono fun _ hi => hi.real

omit [B.VanishingBatch] [StateSpace.MaxwellFacts] in
lemma FullBand.Maxwell.witness [Arena.Facts] {a : ComplexBand B t I} (ha : a.Maxwell) :
    ∃ x : ComplexBandFamily B t I, x.Good ∧ x.obj = a := by
  obtain ⟨x,h,m⟩ := ha
  exact ⟨x, ⟨h.live.localized, m⟩, h.eq⟩

end OAI.NumberTheory.Transcendence.PeriodBounds
