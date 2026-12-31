module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.PhysicalVenue
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Sheet
public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
public import OAI.NumberTheory.Langlands.QpBar

/-!
# Local fare goal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open ArithmeticGeometry.Langlands


open Probe Marker ArithmeticIntersections _root_.MeasureTheory _root_.Finset Filter
open scoped BigOperators Classical
variable {p : Nat.Primes} {F : GField} {S : OpenSubgroup (AbsGal ℚ)}
  {I : Type} {ι W : Type} [Fintype ι] [AddCommGroup W] [Finite W]

abbrev Localizer (p : Nat.Primes) := ClosureHom ℚ ℚ_[p.val]

/-- Compatibility of the localizer with a sector. -/
structure At (α : Localizer p) (v : FinPlace F) : Prop where
  eq : v.p = p
  value x : ‖α.bar (F.emb x)‖ = v.toPlace.abv x

def embed (α : Localizer p) (F : GField) : F →+* Cp p :=
  (algebraMap (QpBar p) (Cp p)).comp (α.bar.comp F.emb)

/-- Light of a port seen by the local estimate. -/
structure Port.Light (P : Port p F ι W) (α : Localizer p)
    (v : FinPlace F) (w : ℝ) (M : ℕ) : Prop extends P.Open v, At α v where
  physical : P.venue.Physical
  focused : P.addr = embed α F
  width : P.w = w
  copies : P.copies = M

structure Fare (F : GField) (S : OpenSubgroup (AbsGal ℚ)) (I Z : Type) where
  m : Modulation S
  s : Fold S I
  v : FinPlace F
  π : S → ℝ
  tag : S → Z
  r : ℝ



namespace Fare

section
variable {Z : Type} (j : Fare F S I Z)

abbrev q := j.v.p
abbrev l := j.s.h

def c (i : I) : Leaf F Z where
  x := j.s.x i - j.l
  g := j.s.label F i
  amp := j.r * j.s.A j.m i
  tag := j.tag (j.s.g i)
  fee := j.π (j.s.g i) / logPrime j.q

def rates (t : Round) (rate ε : ℝ) : Rates where
  round := t
  u := grain F j.l
  δ := pdiff j.v / logPrime j.q
  ρ := ratio j.l
  rate := rate
  ε := ε

structure Smooth : Prop extends j.s.Valid j.m F j.q where
  radial : 0 < j.r
  short : j.l ≤ logPrime j.q

lemma Smooth.combed {j : Fare F S I Z} (h : j.Smooth) {v : FinPlace F}
    (hv : v.p = j.q) : Leaf.Combed v j.c j.l := by
  refine ⟨h.pos,hv.symm ▸ h.short,fun i => mul_pos h.radial (h.amp i),?_,?_⟩
  · intro i m
    obtain ⟨k,e⟩ := h.align i m
    exact ⟨k,by simp only [hv,c,e]; unfold logPrime; ring⟩
  · intro i m hx hg
    exact h.inj i m (sub_left_inj.mp hx) (inv_injective hg)

lemma leg (i : I) (y : ℝ) :
    j.s.leg F i y = Price.leg (j.c i).x j.l (j.c i).g y := by
  simp [Fold.leg,c,Price.leg,l]


lemma leg_age (i : I) (θ : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    j.s.leg F i (j.s.age j.m j.r θ f i z) = (j.c i).leg j.l (θ + f z) := by
  rw [leg]; rfl

variable [Fintype I]

def allowance (f : ℝ → ℝ) :=
  j.r^2/2 * ∑ i, j.s.A j.m i ^ 2 * (j.s.leg F i 1).moment *
    (j.π (j.s.g i) - pdiff j.v * m2 f)

lemma budget (hl : 0 < j.l) {v : FinPlace F} (hv : v.p = j.q) (t : Round) (rate ε : ℝ) :
    (∑ i, (Leaf.entries v j.c i).budget (j.rates t rate ε))/2 = j.allowance t.f := by
  rw [allowance,sum_div,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [leg,leg_moment _ _ hl zero_le_one,Entry.budget]
  simp only [rates,Leaf.entries,hv,c,Leaf.rod,scale]
  have hp := logP_pos j.q
  unfold logPrime
  field_simp

end

variable [Fintype I]
variable (j : Fare F S I (Tag ι W)) (t : Round) (rate ε w : ℝ)

structure Ready : Prop extends j.Smooth where
  raw g : (j.tag g).Unit
  fits : t.Fit
  wide : grain F j.l * Leaf.capacity j.c t.Q < w
  rate_nonneg : 0 ≤ rate
  error : 0 ≤ ε


structure Covered (M : ℕ) : Prop extends j.Ready t rate ε w where
  fair {v α} {P : Port j.q F ι W} : P.Light α v w M →
    P.Fair v j.c (j.rates t rate ε) j.l

def Checkout (M : ℕ) : Prop :=
  ∃ rate ε, j.Covered t rate ε w M

variable {j t rate ε w} {v : FinPlace F} {P : Port j.q F ι W} {α : Localizer j.q} {M : ℕ}

omit [Fintype ι] [Finite W] in
lemma Ready.fit (h : j.Ready t rate ε w) (hv : v.p = j.q) :
    Leaf.Fits v j.c j.l t.Q w := by
  obtain ⟨k,hk⟩ := h.fits.nonempty
  have ht := h.fits.θ k hk
  exact ⟨h.combed hv, ht.1.trans ht.2, h.wide⟩

omit [Fintype ι] [Finite W] in
lemma Ready.tuned (h : j.Ready t rate ε w) :
    (j.rates t rate ε).Tuned F j.l :=
  ⟨⟨h.fits,(grain_pos F h.pos).le,ratio_ge h.pos,h.rate_nonneg,h.error⟩,rfl,rfl⟩

lemma Ready.safe (h : j.Ready t rate ε w) (hp : P.Light α v w M) :
    P.Safe v j.c (j.rates t rate ε) j.l :=
  ⟨hp.toOpen,h.tuned,by rw [hp.width];exact h.fit hp.eq,fun _ => h.raw _⟩


lemma Covered.bound (h : j.Covered t rate ε w M) (hp : P.Light α v w M) :
    𝔼 k ∈ t.steps, (P.charge j.c j.l (t.θ k) 0 - P.charge j.c j.l (t.θ k) t.f) ≤
      j.allowance t.f := ((h.safe hp).bound (h.fair hp)).trans_eq (j.budget h.pos hp.eq t rate ε)

end Fare


variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

/-- Local LF goal. -/
def FairBound (m : Modulation S) (π : Nat.Primes → S → ℝ) (mark : S → Marker ι L) : Prop :=
  ∀ᶠ R : ℝ in atTop,
  ∀ B : ℕ, 0 < B →
  ∃ η : ℝ, 0 < η ∧
  ∀ᶠ M : ℕ in atTop,
  ∀ F₀ : GField,
  ∀ᶠ T : ℝ in atTop,
  ∀ᶠ N : ℕ in atTop,
  ∃ F : GField, F₀ ≤ F ∧
  ∀ v : FinPlace F,
  ∃ C : ℝ, 0 < C ∧
  ∀ f, Clip f R η →
  ∀ r w, 0 < r → C * r ≤ w →
  ∀ (I : Type) [Fintype I] (s : Fold S I),
    s.Valid m F v.p → s.h ≤ C⁻¹ →
    Fare.Checkout ⟨m,s,v,π v.p,fun g => (mark g).tag B,r⟩ ⟨T,N,f⟩ w M

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
