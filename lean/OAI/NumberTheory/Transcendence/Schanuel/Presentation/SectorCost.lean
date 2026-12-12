module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Pinching

/-!
# The thermal prices of the sectors
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
namespace TensorBound.Cross

variable {X Y : Type}

abbrev led (g : Gen (X ⊕ Y)) := g.rows Sum.inl Sum.inl_injective
abbrev trail (g : Gen (X ⊕ Y)) := g.rows Sum.inr Sum.inr_injective

variable (g : Gen (X ⊕ Y)) (v : g.portLayout.port) (b : VolumeData)

lemma raw_price [Fintype X] [Nonempty X] (h : ℝ) :
    b.price.ρ (input g (b.hub h)) (vec (raw g)) = (led g).face b h := by
  let f (x : X × g.portLayout.port) : Seat g.portLayout X × Bool × g.portLayout.port :=
    ((some x.1,fun _ => false), false, x.2)
  rw [Gen.face_eq]
  have e : vec (led g).mat = vec (raw g) ∘ f := by
    ext; simp [vec,raw,f]; rfl
  rw [e]
  symm
  apply b.price.pull_eq
  · intro s _ _ r
    exact ⟨⟨fun h => congrArg some (r.1 h),fun _ _ => rfl⟩,fun _ => rfl,r.2⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩
    simp [f]
  · rintro ⟨⟨x,t⟩,c,i⟩ h
    cases x with
    | none => rfl
    | some x =>
      apply ite_eq_right
      rintro ⟨rfl,rfl⟩
      exact h ⟨(x,i),rfl⟩

variable [Fintype X]

lemma vac_price (p : Plane) : b.price.ρ (input g p) (vec (vac g v)) = 1 := by
  rw [show vec (vac g v) = Pi.single ((none,fun _ => true),true,v) 1 by
    ext ⟨u,w⟩; simp [vec,vac,Pi.single_apply]]
  simp [Thermal.single]

variable [Fintype Y] [Nonempty (X ⊕ Y)]

lemma remote_price [Nonempty Y] (p : Plane) (k : ℝ) :
    (trail g.shadow).face b k ≤ b.price.ρ (output g p (b.hub k)) (vec (remote g 0)) := by
  let f (y : Y × g.portLayout.port) : Seat g.portLayout X × (X ⊕ Y) × g.portLayout.port :=
    ((none,fun _ => true), .inr y.1,y.2)
  have e : vec (trail g.shadow).mat = vec (remote g 0) ∘ f := by
    ext; simp [vec,remote,f,bar,phase]; rfl
  rw [Gen.face_eq,e]
  apply b.price.pull_le
  · intro s _ _ r
    exact ⟨(seatL ..).refl s _,fun h => congrArg Sum.inr (r.1 h), r.2⟩
  · rintro ⟨y,i⟩ ⟨z,j⟩
    simp [f]

lemma signal_price [Nonempty X] (p q : Plane) :
    (Fintype.card X : ℝ) ^ (dist p q + b.t/2) ≤
    b.price.ρ (output g p q) (vec (signal g v)) := by
  let f (x : X × X) : Seat g.portLayout X × (X ⊕ Y) × g.portLayout.port :=
    ((some x.1,fun _ => false), .inl x.2,v)

  have w := b.price.diag_pair p q (fun _ : X => 1)
  have e : vec (diagonal (fun _ : X => (1 : ℂ))) = vec (signal g v) ∘ f := by
    ext; simp [vec,f,diagonal_apply,signal,eq_comm]
  rw [e] at w
  simp at w
  have := b.tpos
  rw [← w, Real.rpow_inv_rpow (b.price.nonneg ..) (by positivity)]
  apply b.price.pull_le
  · intro s _ _ r
    exact ⟨⟨fun h => congrArg some (r.1 h), fun _ _ => rfl⟩,
      fun h => congrArg Sum.inl (r.2 h),g.portLayout.bank.refl s _⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩
    simp [f]

open Tensor.Flat

lemma direct2 {t : ℝ} (P : Thermal t) {Z : Type} [Finite Z] [Nonempty Z]
    (L : Layout Plane Z) {s : Finset Plane} (hs : s.Nonempty) (hl : L.supp ⊆ s)
    (x y : Z → ℂ)
    (h : ∀ p ∈ s, ∀ i j, x i ≠ 0 → y j ≠ 0 → ¬ L.rel p i j) :
    P.ρ L (x+y) ^ (width s + t/2)⁻¹ =
      P.ρ L x ^ (width s + t/2)⁻¹ + P.ρ L y ^ (width s + t/2)⁻¹ := by
  have k : Profile.Block s L (fun b => bif b then x else y) := by
    intro p hp a b i j r hi hj
    cases a <;> cases b
    · rfl
    · exact (h p hp j i hj hi (L.symm r)).elim
    · exact (h p hp i j hi hj r).elim
    · rfl
  simpa using P.direct k hs hl

lemma split_price (p q : Plane) (c d : ℂ) :
    let w := (width (hall g.portLayout p q) + b.t/2)⁻¹
    let pay := b.price.ρ (output g p q)
    pay (c • vec (signal g v) + d • vec (remote g 0)) ^ w =
      pay (c • vec (signal g v)) ^ w + pay (d • vec (remote g 0)) ^ w := by
  apply direct2 _ _ (Finset.insert_nonempty ..) (output_supp ..)
  rintro s hs ⟨⟨x,t⟩,i,w⟩ ⟨u,j,v'⟩ hx hy r

  cases x <;> simp [vec,signal] at hx
  obtain ⟨rfl,rfl,rfl,_⟩ := hx
  cases j <;> simp [vec,remote,bar,phase] at hy
  obtain ⟨rfl,_⟩ := hy
  simp [lobby] at hs
  rcases hs with rfl|rfl|⟨y,hy,rfl⟩
  · cases r.2.1 rfl
  · cases r.1.1 rfl
  · cases r.1.2 ⟨y,hy⟩ rfl
