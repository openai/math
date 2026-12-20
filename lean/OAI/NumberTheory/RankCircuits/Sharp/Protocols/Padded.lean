module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Plan

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

open Analytic Filter

namespace Plan
variable (p : Plan K)

/-- RMS width, padded. -/
def room (i : p.I) (σ) := p.w i + 2 * exp (-p.prec i σ)

/-- Hartley cube log side accommodating noise. -/
def wall (i : p.I) := p.w i + p.B + 1

variable [Fintype N]

/-- Padded RMS envelope. -/
def Fits (i) (X : α → N → 𝓞 K) :=
  ∀ a σ, RMS (fun l => har σ (X a l)) (exp (p.room i σ))

/-- Noise envelope. -/
def Noise (i : p.I) (X : α → N → 𝓞 K) :=
  (∀ a σ, RMS (fun l => har σ (X a l)) (exp (p.w i))) ∧ Cubic (p.wall i) X

variable {p} {i : p.I} {X : α → N → 𝓞 K}

theorem Noise.comp (h : p.Noise i X) (q : β → α) : p.Noise i (X ∘ q) :=
  ⟨fun _ => h.1 _,h.2.comp q⟩

theorem Noise.fits (h : p.Noise i X) : p.Fits i X :=
  fun a σ => (h.1 a σ).mono (by unfold room; lcash only)


theorem Noise.close (h : p.Noise i X) {Y : α → N → 𝓞 K}
    (c : ∀ a l (σ : Arch K), ‖σ (↑(Y a l - X a l) : K)‖ ≤ exp (p.w i - p.prec i σ)) :
    p.Fits i Y := by
  intro a σ
  have b : exp (p.w i) + 2 * exp (p.w i - p.prec i σ) ≤ exp (p.room i σ) := by
    rw [room,exp_add,sub_eq_add_neg,exp_add]
    cash only [add_one_le_exp (2 * exp (-p.prec i σ)), exp_pos (p.w i)]
  refine ((h.1 a σ).close (by positivity) ?_).mono b
  intro l
  rw [←map_sub,Real.norm_eq_abs]
  cash only [abs_har_le σ (Y a l - X a l), c a l σ]

variable (p) (P)

/-- Envelope entropy caps will hold. -/
def Comfortable (ι : K →+* F) :=
  ∀ m : ℕ, m = 0 ∨ m = 1 → ∃ T : ℝ, 0 ≤ T ∧ Caps P ι m T ∧
    (∀ i, T * exp (-p.w i) ≤ exp (-p.B))

theorem eventually_comfortable [IsGalois ℚ K] [Destruction P] (ι : K →+* F) (B : ℝ) :
    ∃ W : ℝ, ∀ p : Plan K, p.B = B → (∀ i, W ≤ p.w i) → p.Comfortable P ι := by
  obtain ⟨T,h,c⟩ := Destruction.caps (P := P) ι 0
  obtain ⟨T',h',c'⟩ := Destruction.caps (P := P) ι 1
  obtain ⟨W,b⟩ := eventually_atTop.mp
    ((eventually_small T (exp_pos (-B))).and (eventually_small T' (exp_pos (-B))))
  refine ⟨W,?_⟩
  rintro p rfl hw m (rfl|rfl)
  · exact ⟨_,h,c,fun i => (b _ (hw i)).1⟩
  · exact ⟨_,h',c',fun i => (b _ (hw i)).2⟩

variable {p} {P} {ι : K →+* F}


private theorem room_sum (p : Plan K) (i : p.I) {T : ℝ} (ht : 0 ≤ T)
    (b : T * exp (-p.w i) ≤ exp (-p.B)) :
    ∑ σ, (p.room i σ + T * exp (-p.room i σ) + HR.gaussianVol - rdLog K / 2) ≤
    p.shelf i + (p.band i).ell := by
  have e : p.shelf i + (p.band i).ell =
      ∑ σ, ((p.w i + HR.gaussianVol - rdLog K / 2) + 4 * exp (-p.prec i σ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card,
      nsmul_eq_mul,←Finset.mul_sum,shelf,error,ideal,HR.vol]
    ring
  rw [e]
  refine Finset.sum_le_sum fun σ _ => ?_
  have i : T * exp (-p.room i σ) ≤ exp (-p.prec i σ) := by
    refine ((mul_le_mul_of_nonneg_left ?_ ht).trans b).trans (by lcash only [p.good.hi i σ])
    unfold room; lcash only
  unfold room at *
  lcash only [i]

variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Nonempty N]
variable (c : p.Comfortable P ι) {x : Desk P α}
include c

private theorem Comfortable.both {m : ℕ} (hm : m = 0 ∨ m = 1)
    (f : p.Fits i X) (tag : Mark ι (p.band i) m x X) :
    x.H X ≤ lanes N * (p.shelf i + (p.band i).ell - m * (p.band i).ell) := by
  obtain ⟨T,h,a,b⟩ := c m hm
  obtain ⟨y,o,_,vals⟩ := x.image_batch X
  have fit : p.Fits i y.signal := by
    intro s; obtain ⟨r,e⟩ := vals s; rw [e]; exact f r
  rw [←div_le_iff₀' (lane_pos N),←o.e]
  exact (a.rms _ _ (p.good.ratio i) (o.tagged tag) _ fit).trans
    (sub_le_sub (room_sum p i h (b i)) le_rfl)

theorem Comfortable.marked (f : p.Fits i X) (tag : Mark ι (p.band i) 1 x X) :
    x.H X ≤ lanes N * p.shelf i := by simpa using c.both (.inr rfl) f tag

theorem Comfortable.plain (f : p.Fits i X) :
    x.H X ≤ lanes N * (p.shelf i + (p.band i).ell) := by
  have tag : Mark ι (p.band i) 0 x X := by
    intro j v G b _
    have h {R : Type 1} [CommSemiring R] (I : Ideal R) (y : R) : y ∈ I ^ 0 := by simp
    unfold Spectrum.World.Tag; exact h _ _
  simpa using c.both (.inl rfl) f tag

theorem Comfortable.cap (f : p.Fits i X) (tag : Mark ι (p.band i) 1 x X) :
    p.t.eu K N * x.H X ≤ p.limit i := by
  rw [limit,←p.emul (N := N)]
  exact mul_le_mul_of_nonneg_left (c.marked f tag) (by lcash only)

end Plan

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
