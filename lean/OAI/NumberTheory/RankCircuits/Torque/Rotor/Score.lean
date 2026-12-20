module

public import OAI.NumberTheory.RankCircuits.Torque.Rotor.Pigment
public import OAI.NumberTheory.RankCircuits.Torque.Game.Loom

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism
open Assembly Pas NSA ScaleSeq Growth
open Igneous (pencilWidth pencilWidthN shearBase)

lemma two_near {x : ℝˢ} (hx : 1 ≤ x) : ∃ m, TwoSize m ∧ x ≤ (m:ℝˢ) ∧ (m:ℝˢ) ≤ 2*x := by
  standardize with hx
  obtain ⟨k,h1,h2⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ)<2)
  refine ⟨2^(k+1), ⟨k+1, by norm_num⟩, by simpa using h2.le, ?_⟩
  push_cast
  rw [pow_succ]
  linarith

/-- Allocate a chunk at the indicated relative scale. -/
lemma chunk_size {r : ℝˢ} (p : 0 < r) (h : r⁻¹ ≼ₐ[pasFuel] 1) :
    ∃ m, TwoSize m ∧ comb ∣ m ∧ r*pencilWidth ≤ (m:ℝˢ) ∧ (m:ℝˢ) ≤ 2*(r*pencilWidth) := by
  obtain ⟨m,hm,l,u⟩ := two_near (by trop : 1 ≤ r*pencilWidth)
  exact ⟨m,hm,(TwoSize.qn 400000).dvd hm (by trop),l,u⟩

namespace Loom

def badge {S : Type} (d : Recipe) (q : Strip) (j : ℕ) (B ε : ℝ)
    {n m} (p : m ∣ n) (z : Port S (Fin n × Bool)) (b : Port S Bool) (o : b.Orth z) : Badge S m :=
  ⟨rail d q j p z b o, k d q j z b B ε, 1, (d.N:ℝ)⁻¹, q.taxLog d⟩

end Loom

open Sticky

variable (d : Recipe) (q : Strip)

/-- Dithered offsets, **in Round units**. -/
@[internal] def strokeLane (A : Card) (i : Bin) : Paint lane :=
  ★[c := color d q, u := jitterU](
    fun l => A.b i + A.m i*(c l*u l))

variable (j : ℕ) (ε t : ℝˢ) {S : Obj.{0}} (f : S ⟶ᵢ lane) (b : Swatch S)

@[internal] def strike (A : Card) : Paint S :=
  hsplice b (icomp (strokeLane d q A .main) f)
    (icomp (strokeLane d q A .store) f)

/-- Scoring rotor contract. -/
structure Scoring {m} (D : Rotor S m) : Prop where
  valid : D.Valid t
  sized : D.Sized
  wide : (m:ℝˢ) ≤ 2*((std (d.N:ℝ) * t)*pencilWidth)
  k : D.k = hsplice b (markMany d q j ε f) (markMany d q 0 ε f)
  angle : hpFree D.strip (icomp (color d q) f)
  w : D.w = std (q.taxLog d)
  a : D.a = std (d.N:ℝ)⁻¹
  θ : D.θ = 1
  winds (d₀ : Dir) :
    ∃ r, hpFree D.strip r ∧ ∀ A : Card,
      (A.Sorted d₀ 0 → D.ordered r (strike d q f b A)) ∧
      ∀ h, strike d q f b (A.rank d₀ h) =
        strike d q f b A + std (2*h) • D.paint r

namespace Loom

variable (z : HP S lane) (bit : HP S (fixed Bool)) {m : ℕˢ}

@[internal] def scoring (p : m ∣ pencilWidthN) (o : hpOrth bit z) : Rotor S m :=
  ★[B := shearBase](badge d q j B ε p z bit o)

@[internal] def brush (D : Rotor S m) (A : Card) : Paint S :=
  ★[r := comb](D.rail.stripe r (σ d q z) A)

lemma strike_eq (p : m ∣ pencilWidthN) (o) (ht : ★[c := comb](Teeth m c)) (A : Card) :
    strike d q (hpGet z) (hpGet bit) A =
      brush d q z (scoring d q j ε z bit p o) A := by
  standardize with ht
  funext s
  simp only [badge,Rail.stripe,Loom.bit,Loom.wind _ _ _ _ _ _ _ ht,
    splice,Function.comp_apply,σ]
  cases bit.get s <;> rfl

@[internal] def route (d₀ : Dir) : Orders S :=
  ★(fun s => steer d₀ (σ d q z s))

lemma scoring_valid (hj : 0 < j) (hj' : j ≤ d.N) (ht : ★[c := comb](Teeth m c))
    (l : std (d.N:ℝ)*t*pencilWidth ≤ (m:ℝˢ)) (p : m ∣ pencilWidthN) (o) :
    (scoring d q j ε z bit p o).Valid t := by
  have big : (1:ℝˢ) ≤ Q 100000 := by trop
  standardize with ht l big
  simp only [badge]

  refine ⟨by simpa using big, ⟨by cash [d.casts],by cash [d.casts]⟩, ?_,
    ⟨tax_one d q,rail_gap d q j p z bit o hj hj'⟩,
    ht,k_affine d q j p z bit o _ _⟩
  rw [mul_one, le_inv_mul_iff₀ (by cash [d.casts]), ← mul_assoc]
  exact l

end Loom

open Loom

theorem scoring_exists
    (hj : 0 < j) (hj' : j ≤ d.N)
    (pe : 0 ≤ ε) (he : ε ≼ 1)
    (p : 0 < t) (l : t⁻¹ ≼ₐ[pasFuel] 1) (u : t ≺ 1)
    (z : HP S lane) (bit : HP S (fixed Bool)) (o : hpOrth bit z) :
    ∃ (m : ℕˢ) (D : Rotor S m), Scoring d q j ε t (hpGet z) (hpGet bit) D := by
  have dn : 0 < std (d.N:ℝ) := by standardize; exact lt_of_lt_of_le zero_lt_one d.casts
  obtain ⟨m,hm,mul,small,wide⟩ := chunk_size (mul_pos dn p) (by trop)
  have div : m ∣ pencilWidthN := hm.dvd (TwoSize.qn _) (by trop)
  have ht : ★[c := comb](Teeth m c) := by
    have hp := hm.pos
    standardize with hp mul; exact ⟨hp,mul⟩
  let D := scoring d q j ε z bit div o
  have k : D.k = hsplice (hpGet bit)
      (markMany d q j ε (hpGet z)) (markMany d q 0 ε (hpGet z)) := by
    standardize
    funext s; simp only [badge,Loom.k,splice,Function.comp_apply]
    cases bit.get s <;> rfl
  refine ⟨m,D, scoring_valid d q j ε t z bit hj hj' ht small _ _,?_,wide,k,?_,
    by standardize; rfl, by standardize; rfl, by standardize; rfl, ?_⟩
  · constructor
    · trop
    · rw [show hexp D.w = std (Real.exp (q.taxLog d)) by standardize; rfl]; trop
    · rw [k]
      intro s
      rw [hsplice_apply]
      split <;> exact markMany_loads _ _ _ pe he _ _
  · standardize; exact σ_free d q j div z bit o
  · intro d₀
    refine ⟨route d q z d₀, ?_, ?_⟩
    · standardize
      exact (σ_free d q j div z bit o).map (steer d₀)
    intro A
    constructor
    · intro hh; rw [strike_eq d q j ε z bit div o ht]
      standardize with ht
      exact Rail.stripe_ordered _ (fun _ => eSig_sign ..) ht hh
    · intro h; rw [strike_eq d q j ε z bit div o ht, strike_eq d q j ε z bit div o ht]
      standardize with ht
      funext s
      exact Rail.stripe_rank _ (fun _ => eSig_sign ..) ht A d₀ h s

end OAI.NumberTheory.RankCircuits.Prism
