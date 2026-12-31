module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Port.Sail

/-!
# Pressure parameters and local-basin readiness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open Annuli
open scoped Classical
variable {p : Nat.Primes} {F : GField}
open basin
variable {I Z : Type}
open Probe
variable {S : OpenSubgroup (AbsGal ℚ)}
open ArithmeticGeometry.Langlands.Marker
variable {ι W : Type} [Fintype ι] [AddCommGroup W] [Finite W]

/-- Global settings shared among evaluations. -/
structure Clock where
  R : ℝ
  η : ℝ
  M : ℕ
  T : ℝ
  N : ℕ

/-- Local settings. -/
structure Port.Timed (P : Port p F ι W) (α : Localizer p) (r : Rates)
    (t : Clock) (K : LExt p) (d e σ : ℝ) : Prop where
  physical : P.venue.Physical
  focused : P.addr = embed α F
  copies : P.copies = t.M
  place : basin F α = K
  diff : r.δ = K.diff
  rate : r.rate = d
  error : r.ε = e
  T : r.round.T = t.T
  N : r.round.N = t.N
  clip : Clip r.round.f t.R t.η
  excess : r.ρ - 1 ∈ Set.Icc 0 σ

def Permit (p : Nat.Primes) (m : Modulation S) (tag : S → Tag ι W)
    (t : Clock) (K : LExt p) (A d e : ℝ) : Prop :=
  ∀ B, ∃ σ, 0 < σ ∧
    ∀ {F : GField} {α : Localizer p} {P : Port p F ι W} {r},
      P.Timed α r t K d e σ → ∀ l, P.Sail α m tag r l A B

variable {α : Localizer p} {P : Port p F ι W} {r : Rates} {t : Clock} {K : LExt p}
  {A B d e σ : ℝ}



lemma Port.Timed.weaken (hp : P.Timed α r t K d e σ) {σ'} (h : σ ≤ σ') :
    P.Timed α r t K d e σ' :=
  {hp with excess := ⟨hp.excess.1,hp.excess.2.trans h⟩}

/-- Fit a scalar error by shrinking bandwidth. -/
lemma shrink (x : ℝ) (he : 0 < e) :
    ∃ σ, 0 < σ ∧ ∀ {z}, z ∈ Set.Icc 0 σ → z * x ≤ e := by
  have hp : 0 < max x 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  exact ⟨e / max x 1, div_pos he hp, fun hz =>
    (mul_le_mul_of_nonneg_left (le_max_left ..) hz.1).trans ((le_div_iff₀ hp).mp hz.2)⟩

namespace Permit

variable {m : Modulation S} {tag : S → Tag ι W}

lemma with_size (q : ℝ) (he : q ≠ 0 → 0 < e) {σ₀} (hσ : 0 < σ₀)
    (h : ∀ {F : GField} {α : Localizer p} {P : Port p F ι W} {r} {l B},
      P.Timed α r t K d e σ₀ → r.Sized α F q A B → P.Sail α m tag r l A B) :
    Permit p m tag t K A d e := by
  intro B
  obtain ⟨σ,hs,hb⟩ : ∃ σ, 0 < σ ∧ (q ≠ 0 → ∀ {z}, z ∈ Set.Icc 0 σ →
      z * (K.ht q * A * B * (3*t.T)^2 + K.diff) ≤ e) := by
    by_cases hq : q = 0
    · exact ⟨1,zero_lt_one,fun h => (h hq).elim⟩
    · simpa [hq] using shrink (K.ht q * A * B * (3*t.T)^2 + K.diff) (he hq)
  refine ⟨min σ σ₀,lt_min hs hσ,?_⟩
  intro F α P r hp l
  refine h (hp.weaken (min_le_right ..)) ⟨by rw [hp.diff,hp.place],?_⟩
  intro hq
  rw [hp.place,hp.diff,hp.error,Round.Q,hp.T]
  exact hb hq (hp.weaken (min_le_left ..)).excess

variable [LExt.Theory p] {ℓ n : ℕ}

lemma dry (ht : m.toll p = .ordinary n) (o : m.Ordinary ℓ p n)
    (g : ∀ α, Port.Dry (p:=p) α tag n) (he : n ≠ 0 → 0 < e) :
    Permit p m tag t K A d e :=
  with_size n (by simpa using he) zero_lt_one
    (fun _ hs => Port.sail_o hs ht o (.inl (g _)))

lemma marked [RentAPI] {M : Mark S} (ht : m.toll p = .marked M)
    (o : m.Marked ℓ p M) (g : ∀ α, Port.Gust α m tag M o.split)
    (hd : Admits K M)
    {s : ℝ} (hs : 0 ≤ s) (hA : A*s ≤ e) (he : 0 < e)
    (hc : ∀ {f}, Clip f t.R t.η → Copy f M.l s) :
    Permit p m tag t K A d e :=
  with_size 1 (fun _ => he) zero_lt_one fun hp hsize =>
    Port.sail_m hsize ht o (g _) (by rw [hp.place];exact hd)
      hp.clip (hc hp.clip) hs (hp.error.symm ▸ hA)

end Permit

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
