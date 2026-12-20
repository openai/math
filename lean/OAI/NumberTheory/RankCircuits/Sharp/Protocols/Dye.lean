module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Load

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

/-- Small payload alphabet. -/
def Small (w : ℝ) (B : Finset (𝓞 K)) :=
  ∀ a ∈ B, ∀ σ : Arch K, ‖σ a‖ ≤ exp w

def Uses (B : Finset (𝓞 K)) (x : Batch P K) :=
  ∀ a i, x.signal a i ∈ B

omit [NumberField K] in
theorem Small.cubic {w : ℝ} {B : Finset (𝓞 K)} (s : Small w B)
    {x : Batch.On P K N} (u : ∀ a i, x.signal a i ∈ B) :
    Cubic (w+2) x.signal := by
  intro a i σ
  apply (abs_har_le ..).trans
  apply (mul_le_mul_of_nonneg_left (s _ (u a i) σ) (by norm_num : (0:ℝ) ≤ 2)).trans
  lcash only

namespace Mask

variable {D : ℝ} {ι : K →+* F} {b : Band} {ℓ : ℝ} {m : ℕ} {w g : ℝ}
  [Spectrum.WAPI] [IsGalois ℚ K]

theorem copy {x y : Batch P K} (s : Mask ι D b ℓ m w g x) (c : x.Copy y) :
    Mask ι D b ℓ m w g y :=
  ⟨s.sealed.copy c, by rw [c.e]; exact s.entropy,c.h.trans s.height⟩


variable [Fintype N] [Nonempty N] [Laws P] {B : Finset (𝓞 K)}

/-- A single mask stain. -/
theorem dye {x v : Batch.On P K N} (s : Mask ι D b ℓ m w g x.batch)
    (pos : 0 < m) (wide : HR.rad K ≤ exp w) (hg : 1 ≤ g)
    (small : Small w B) (a : Uses B v.batch) :
    ∃ y : Batch.On P K N,
      Uses B y.batch ∧ y.batch.Tagged ι b m ∧
      v.desk.Carries v.signal y.desk y.signal ∧
      v.batch.e - m*b.ell - dimℚ K * m * exp (-g) / 4 ≤ y.batch.e ∧
      y.batch.h ≤ v.batch.h + m*b.mu*load K D ℓ m w g := by
  obtain ⟨y,tag,c,r,e,h⟩ := stain v (x := x) s.sealed.marked
  have u : Uses B y.batch := by
    intro z i
    obtain ⟨p,b⟩ := r z
    change y.signal z i ∈ B
    rw [b]
    exact a p i
  refine ⟨y,u,tag,c,?_,?_⟩
  · let δ := exp (-g) / 20
    let z := w+12*g + δ
    have cx : Cubic (w+12*g) x.signal := s.sealed.cubic
    have fit : exp (w+12*g) + exp (w+2) ≤ exp z := by
      have i : exp (w+2) ≤ exp (w+12*g) * δ := by lcash only [hg]
      unfold z; rw [exp_add (w+12*g)]
      cash only [i,add_one_le_exp δ,exp_pos (w+12*g)]

    have loss : 4 * HR.rad K / exp z ≤ δ := by lcash only [wide,hg]
    have bnd := (cx.joined (small.cubic (x := v) a) fit).cap (x.desk.pair v.desk)
      (by lcash only [wide,hg])
    have lo : x.batch.e + v.batch.e - dimℚ K * (z-rdLog K/2+4*HR.rad K/exp z) ≤ y.batch.e := by
      apply le_of_mul_le_mul_left _ (lane_pos N)
      rw [lanes_e,e,mul_sub,mul_add,lanes_e,lanes_e]
      exact sub_le_sub le_rfl bnd
    have j : 2*δ + m*exp (-g)/10 ≤ m*exp (-g)/4 := by
      cash only [show (1:ℝ) ≤ m by exact_mod_cast pos,exp_pos (-g)]
    cash only [s.entropy,j,lo,loss]
  · apply le_trans _ (add_le_add le_rfl s.height)
    apply le_of_mul_le_mul_left _ (lane_pos N)
    rwa [lanes_h,mul_add,lanes_h,lanes_h,add_comm _ x.desk.ht]

end Mask
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
