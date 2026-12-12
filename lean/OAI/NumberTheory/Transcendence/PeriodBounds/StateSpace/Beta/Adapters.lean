module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Pricing

/-!
# Using StateCosts

Helpers, especially for the smooth case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel.CAT MeasureTheory
open scoped unitInterval

namespace IsIntegralRep

variable {Γ ι : Type} [Group Γ] {ρ : Γ → Matrix ι ι ℤ}

section
variable [Fintype ι] [DecidableEq ι]

lemma mk' (ho : ρ 1 = 1) (hm : ∀ γ δ, ρ (γ * δ) = ρ γ * ρ δ) :
    IsIntegralRep ρ := by
  constructor
  · intro d
    convert! ho
  · intro f γ δ
    convert! hm γ δ

lemma of_hom (r : Γ →* Matrix ι ι ℤ) : IsIntegralRep (fun γ => r γ) :=
  mk' r.map_one r.map_mul

def hom (h : IsIntegralRep ρ) : Γ →* Matrix ι ι ℤ where
  toFun := ρ
  map_one' := h.map_one
  map_mul' := h.map_mul

lemma isUnit (h : IsIntegralRep ρ) (γ : Γ) : IsUnit (ρ γ) :=
  (Group.isUnit γ).map h.hom

lemma abs_det (h : IsIntegralRep ρ) (γ : Γ) : |(ρ γ).det| = 1 :=
  Int.isUnit_iff_abs_eq.mp ((Matrix.isUnit_iff_isUnit_det _).mp (h.isUnit γ))

lemma abs_det_cast (h : IsIntegralRep ρ) (γ : Γ) :
    |(((ρ γ).map Int.cast).det : ℝ)| = 1 := by
  rw [← Int.cast_det, ← Int.cast_abs, h.abs_det, Int.cast_one]

lemma det_cast_ne (h : IsIntegralRep ρ) (γ : Γ) :
    (((ρ γ).map Int.cast).det : ℝ) ≠ 0 :=
  abs_pos.mp ((h.abs_det_cast γ).symm ▸ one_pos)

lemma intertwine (h : IsIntegralRep ρ) (g : Matrix ι ι ℝ) (hg : g.det ≠ 0)
    {τ : Γ → Matrix ι ι ℤ}
    (he : ∀ γ, (τ γ).map Int.cast * g = g * (ρ γ).map Int.cast) :
    IsIntegralRep τ := by
  let r : Matrix ι ι ℤ →+* Matrix ι ι ℝ := (Int.castRingHom ℝ).mapMatrix
  have inj : Function.Injective r := Matrix.map_injective Int.cast_injective
  have hu : IsUnit g := g.isUnit_iff_isUnit_det.mpr hg.isUnit
  change ∀ γ, r (τ γ) * g = g * r (ρ γ) at he
  apply mk'
  · apply inj
    apply hu.mul_right_cancel
    rw [he, h.map_one, r.map_one, one_mul, mul_one]
  · intro γ δ
    apply inj
    apply hu.mul_right_cancel
    rw [he, h.map_mul, r.map_mul, r.map_mul, mul_assoc (r (τ γ)), he,
      ← mul_assoc (r (τ γ)), he, mul_assoc]
end

variable [Finite ι] {κ : Type} [Finite κ]

lemma reindex (h : IsIntegralRep ρ) (e : ι ≃ κ) :
    IsIntegralRep (fun γ => Matrix.reindex e e (ρ γ)) := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  exact of_hom ((Matrix.reindexRingEquiv ℤ e).toRingHom.toMonoidHom.comp h.hom)

lemma tensor (h : IsIntegralRep ρ) {τ : Γ → Matrix κ κ ℤ} (ht : IsIntegralRep τ) :
    IsIntegralRep (fun γ => Matrix.fromBlocks (ρ γ) 0 0 (τ γ)) := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  apply mk'
  · rw [h.map_one, ht.map_one, Matrix.fromBlocks_one]
  · intro γ δ
    simp [h.map_mul, ht.map_mul, Matrix.fromBlocks_multiply]

lemma grade {τ : Γ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ} (h : IsIntegralRep τ)
    (he : ∀ γ, (τ γ).toBlocks₁₂ = 0) :
    IsIntegralRep (fun γ => (τ γ).toBlocks₁₁) ∧ IsIntegralRep (fun γ => (τ γ).toBlocks₂₂) := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  constructor
  · apply mk'
    · rw [h.map_one, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁]
    · intro γ δ
      rw [h.map_mul]
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks (τ γ), ← Matrix.fromBlocks_toBlocks (τ δ)]
      rw [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, he, Matrix.zero_mul, add_zero]
  · apply mk'
    · rw [h.map_one, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₂₂]
    · intro γ δ
      rw [h.map_mul]
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks (τ γ), ← Matrix.fromBlocks_toBlocks (τ δ)]
      rw [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₂, he, Matrix.mul_zero, zero_add]

end IsIntegralRep

variable [StateCosts] [Digit]
namespace StateSpace
variable {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
    {t : Therm} {ι : Type} [Finite ι]

lemma isTariff_tariff : IsTariff (tariff A t ι) :=
  (StateCosts.tariffs A t).tariff ι

section
variable {Γ : Type} [Group Γ] {ρ : Γ → Matrix ι ι ℤ}

lemma monodromy_wMap (hr : IsIntegralRep ρ) (γ : Γ) : WMap (monodromy A t ρ γ) :=
  (StateCosts.monodromy A hr γ).1

lemma monodromy_apply (hr : IsIntegralRep ρ) (γ : Γ) (x : StateSpace A t ι) :
    monodromy A t ρ γ x = x.act ((ρ γ).map Int.cast) :=
  (StateCosts.monodromy A hr γ).2.2 x

lemma monodromy_mapsTo (hr : IsIntegralRep ρ) (γ : Γ) :
    (tariff A t ι).MapsTo (tariff A t ι) (monodromy A t ρ γ) :=
  (StateCosts.monodromy A hr γ).2.1

lemma IsTariff.mapsTo {B : Form (StateSpace A t ι)} (hB : IsTariff B)
    (hr : IsIntegralRep ρ) (γ : Γ) : B.MapsTo B (monodromy A t ρ γ) := by
  classical
  cases nonempty_fintype ι
  rw [show ⇑(monodromy A t ρ γ) = act ((ρ γ).map Int.cast)
    from funext (monodromy_apply hr γ)]
  exact hB.symmetry _ (hr.det_cast_ne γ)
end

variable {T S : Type} [TopologicalSpace T] {p : T → S}
  {ρ : deck p → Matrix ι ι ℤ} {f : T → StateSpace A t ι} {B : Form (StateSpace A t ι)}

lemma Ticket.equivariant {P : Prop} (hf : Ticket P ρ f) :
    Equivariant (monodromy A t ρ) f := by
  intro γ x
  rw [hf.eqv, monodromy_apply hf.mono]

variable [TopologicalSpace S]

lemma IsTariff.total_eq (hB : IsTariff B) (Ω : Expo p) (hf : Hosts Ω ρ f) :
    Ω.J B f = total Ω f :=
  tendsto_nhds_unique (hB.tendsto Ω hf) (isTariff_tariff.tendsto Ω hf)

variable [ChartedSpace ℂ S] {g : ConformalMetric S}

lemma House.admissible (hf : House g ρ f) : Admissible g (monodromy A t ρ) f :=
  ⟨hf.equivariant, hf.span⟩

lemma house_iff (hr : IsIntegralRep ρ) :
    House g ρ f ↔ Admissible g (monodromy A t ρ) f := by
  refine ⟨House.admissible, fun h => ⟨hr, fun γ x => ?_, h.span⟩⟩
  rw [h.eqv γ, monodromy_apply hr]

variable [IsSurface S] [MeasurableSpace S] [BorelSpace S]
      [ChartedSpace ℂ T] [IsSurface T]

lemma IsTariff.price_eq (hB : IsTariff B) (hp : Coast g p) (hf : House g ρ f) :
    B.J p f = price p f :=
  hB.total_eq (.shore g hp) hf

variable {gown : ConformalMetric S} (hp : Coast gown p)
include hp

lemma House.nonneg :
    House gown ρ f → 0 ≤ price p f :=
  (StateCosts.counter A (.shore gown hp) t ι).nonneg

lemma House.const (x : StateSpace A t ι) :
    price p (fun _ => x) = 0 :=
  (StateCosts.counter A (.shore gown hp) t ι).const x

lemma House.restrict (R : Region) (hf : House gown ρ f) :
    A.House gown (hf.mono.labels R) (fun x => (f x).restrict (R.all ι)) ∧
    A.price p (fun x => (f x).restrict (R.all ι)) ≤ price p f :=
  (StateCosts.counter A (.shore gown hp) t ι).restrict R hf

lemma House.sup (hf : House gown ρ f) :
    price p f = ⨆ R : Region, A.price p (fun x => (f x).restrict (R.all ι)) :=
  (StateCosts.counter A (.shore gown hp) t ι).sup hf

lemma House.convex {g : T → StateSpace A t ι} (hf : House gown ρ f) (hg : House gown ρ g) (r : I) :
    House gown ρ (fun x => chord (f x) (g x) r) ∧
    price p (fun x => chord (f x) (g x) r) ≤
      (1 - (r : ℝ)) * price p f + (r : ℝ) * price p g :=
  (StateCosts.counter A (.shore gown hp) t ι).convex hf hg r

lemma House.center {u : T → C(Circle, StateSpace A t ι)}
    (hu : ∀ z, House gown ρ (fun x => u x z))
    (hs : ∃ d, ∀ z, Depth.Span d gown p (fun x => u x z)) :
    House gown ρ (fun x => wCenter (u x)) ∧
    Integrable (fun z => price p (fun x => u x z)) circleMeasure ∧
    price p (fun x => wCenter (u x)) ≤
      ∫ z, price p (fun x => u x z) ∂circleMeasure :=
  (StateCosts.counter A (.shore gown hp) t ι).center hu hs

lemma House.frame [Fintype ι] [DecidableEq ι]
    (hf : ∃ d, Depth.Span d gown p f) (g : Matrix ι ι ℝ) (hg : g.det ≠ 0) :
    price p (fun x => (f x).act g) = price p f :=
  (StateCosts.counter A (.shore gown hp) t ι).frame hf g hg

lemma House.intertwine [Fintype ι] [DecidableEq ι] (hf : House gown ρ f)
    (g : Matrix ι ι ℝ) (hg : g.det ≠ 0) {τ : deck p → Matrix ι ι ℤ}
    (he : ∀ γ, (τ γ).map Int.cast * g = g * (ρ γ).map Int.cast) :
    House gown τ (fun x => (f x).act g) :=
  (StateCosts.counter A (.shore gown hp) t ι).intertwine hf g hg he

lemma House.reindex {κ : Type} [Finite κ] (e : ι ≃ κ) (hf : House gown ρ f) :
    House gown (fun γ => Matrix.reindex e e (ρ γ)) (fun x => (f x).reindex e) ∧
    price p (fun x => (f x).reindex e) = price p f :=
  (StateCosts.counter A (.shore gown hp) t ι).reindex e hf

lemma House.tensor {κ : Type} [Finite κ] {τ : deck p → Matrix κ κ ℤ} {g : T → StateSpace A t κ}
    (hf : House gown ρ f) (hg : House gown τ g) :
    House gown (fun γ => Matrix.fromBlocks (ρ γ) 0 0 (τ γ)) (fun x => (f x).tensor (g x)) ∧
    price p (fun x => (f x).tensor (g x)) = price p f + price p g :=
  (StateCosts.counter A (.shore gown hp) t ι).tensor hf hg

lemma House.grade {κ : Type} [Finite κ] {ρ : deck p → Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ}
    {f : T → StateSpace A t (ι ⊕ κ)}
    (hf : House gown ρ f) (he : ∀ γ, (ρ γ).toBlocks₁₂ = 0) :
    House gown (fun γ => (ρ γ).toBlocks₁₁) (fun x => (f x).gradeQ) ∧
    House gown (fun γ => (ρ γ).toBlocks₂₂) (fun x => (f x).gradeK) ∧
    price p (fun x => (f x).gradeQ) + price p (fun x => (f x).gradeK) ≤ price p f :=
  (StateCosts.counter A (.shore gown hp) t ι).grade hf he

lemma House.comparison {g : T → StateSpace A t ι}
    (hf : House gown ρ f) (hg : House gown ρ g) :
    House gown ρ (fun x => (f x).lowOut (g x)) ∧
    House gown ρ (fun x => (f x).highOut (g x)) ∧
    price p (fun x => (f x).lowOut (g x)) + price p (fun x => (f x).highOut (g x))
      ≤ price p f + price p g :=
  (StateCosts.counter A (.shore gown hp) t ι).comparison hf hg

lemma House.normalized {g : T → StateSpace A t ι}
    (hf : House gown ρ f) (hg : House gown ρ g) :
    House gown ρ (fun x => (f x).normalizedLow (g x)) ∧
    House gown ρ (fun x => (f x).normalizedHigh (g x)) ∧
    price p (fun x => (f x).normalizedLow (g x)) +
      price p (fun x => (f x).normalizedHigh (g x)) ≤ price p f + price p g :=
  (StateCosts.counter A (.shore gown hp) t ι).normalized hf hg

lemma House.slice (hf : House gown ρ f) (s : t.Span) :
    House gown ρ (fun x => (f x).sliceLow s) ∧
    House gown ρ (fun x => (f x).sliceHigh s) ∧
    price p (fun x => (f x).sliceLow s) + price p (fun x => (f x).sliceHigh s) ≤ price p f :=
  (StateCosts.counter A (.shore gown hp) t ι).slice hf s

lemma House.shift (hf : House gown ρ f) (s : ℝ) :
    House gown ρ (fun x => (f x).shift s) ∧
    price p (fun x => (f x).shift s) = price p f :=
  (StateCosts.counter A (.shore gown hp) t ι).shift hf s

lemma House.rebase (hf : House gown ρ f)
    (t' : Therm) (h : t'.width = t.width) :
    House gown ρ (fun x => (f x).rebase t') ∧
    price p (fun x => (f x).rebase t') = price p f :=
  (StateCosts.counter A (.shore gown hp) t ι).rebase hf t' h

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
