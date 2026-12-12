module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StepRoutes
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Trail
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Tariff
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StepRoutesProof

/-!
# Short trails before manufacture

For the rank-two payout and H-norm of *Arithmetic estimates*. `BoundedStepChain`:
a bounded-length trail in which the moves are

* permutations of labels, additive, preserving to within a tolerance;
* steps, in small disks, along an auxiliary low-price field.

No matrices yet! The vertices are the actual states in the D arena.
This file includes a construction of short trails from deck
monodromy, using the path itinerary technology of Stride.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
open Equiv Arena SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped UpperHalfPlane

variable {U : TopologicalSpace.Opens ℂ}

def Jump (p : ℍ → U) := SmallStep (fun z => ((), (p z).val))

theorem jump_of {T : Type} {t : T} {p : ℍ → U} {x y : ℍ}
    (h : SmallStep (fun z => (t,(p z).val)) x y) : Jump p x y := by
  obtain ⟨ne,f,c,right,hx,hy⟩ := h
  exact ⟨ne,f,c,fun _ hw => Prod.ext rfl (congrArg (@Prod.snd T ℂ) (right _ hw)),hx,hy⟩

structure Skip (D : ℝ) (p : ℍ → U) (x y : ℍ) : Prop where
  first : ‖(p x).val‖ ≤ D
  second : ‖(p y).val‖ ≤ D
  sep : Real.exp (-D) ≤ dist (p x).val (p y).val
  jump : Jump p x y ∨ Jump p y x

lemma Skip.mono {p : ℍ → U} {D D' : ℝ} {x y : ℍ} (h : Skip D p x y)
    (hd : D ≤ D') : Skip D' p x y :=
  ⟨h.first.trans hd, h.second.trans hd,
    (Real.exp_le_exp.mpr (neg_le_neg hd)).trans h.sep, h.jump⟩

lemma Skip.symm {p : ℍ → U} {D : ℝ} {x y : ℍ} (h : Skip D p x y) :
    Skip D p y x :=
  ⟨h.second, h.first, by rw [dist_comm]; exact h.sep, h.jump.symm⟩

open Filter

lemma skips {p : ℍ → U} (hp : Fleet .hyp p) (x y : ℍ) :
    ∃ (n : ℕ) (v : Fin (n+1) → ℍ) (D : ℝ), v 0 = x ∧ v (Fin.last n) = y ∧
      ∀ i : Fin n, Skip D p (v i.castSucc) (v i.succ) := by
  have hl : IsLocalHomeomorph (fun z => ((), (p z).val)) :=
    (Homeomorph.uniqueProd Unit ℂ).symm.isLocalHomeomorph.comp
      (U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hp.cover.isLocalHomeomorph)
  obtain ⟨n,_,v,hx,hy,-,-,s⟩ := strides hl dense_univ (x := x) (y := y) (t := ()) (by
    simpa using PathConnectedSpace.joined x y)
  suffices h : ∀ᶠ D in atTop, ∀ i : Fin n, Skip D p (v i.castSucc) (v i.succ) by
    obtain ⟨D,hD⟩ := h.exists
    exact ⟨n,v,D,hx,hy,hD⟩
  refine eventually_all.mpr fun i => ?_
  have hi := (s i).step rfl
  have h₁ := Real.tendsto_exp_neg_atTop_nhds_zero.eventually
    (ge_mem_nhds (dist_pos.mpr hi.1))
  filter_upwards [eventually_ge_atTop ‖(p (v i.castSucc)).val‖,
    eventually_ge_atTop ‖(p (v i.succ)).val‖, h₁] with _ a b c
  exact ⟨a,b,c,.inl hi⟩

variable [Digit] {A : Arena} {X : Type} [AddCommGroup X]

/-- Low-price field at k. -/
structure Oval (t : Therm) (k D ε : ℝ) (p : ℍ → U)
    (ρ : deck p →* Perm X) (f : ℍ → A X) : Prop where
  finite : (SetLike.coe U)ᶜ.Finite
  two : 2 ≤ (SetLike.coe U)ᶜ.ncard
  fleet : Fleet .hyp p
  sum (γ x y) : ρ γ (x+y) = ρ γ x + ρ γ y
  eqv (γ : deck p) (z) : f (γ.val z) = run (ρ γ) (f z)
  caps (z) : Caps t.l t.u (f z)
  lip : LipschitzWith (Real.exp (D*k)).toNNReal f
  price : A.price p f ≤ ε * (Real.log k / k)

structure Last (t : Therm) (D : ℝ) (x y : A X) (σ : Perm X) : Prop where
  capsX : Caps t.l t.u x
  capsY : Caps t.l t.u y
  sum (a b) : σ (a+b) = σ a + σ b
  dist_le : dist (run σ x) y ≤ D

inductive Step (t : Therm) (k D ε : ℝ) : A X → A X → Perm X → Prop where
  | last {x y σ} : Last t D x y σ → Step t k D ε x y σ
  | oval {U : TopologicalSpace.Opens ℂ} {p : ℍ → U}
      {ρ} {f : ℍ → A X} {x y : ℍ} :
      Oval t k D ε p ρ f → Skip D p x y → Step t k D ε (f x) (f y) 1

abbrev BoundedStepChain (t : Therm) (k D ε : ℝ) (n : ℕ) (x y : A X) (σ : Perm X) :=
  Trail (Step t k D ε) n x y σ

variable {t : Therm} {k D D' ε ε' : ℝ} {n : ℕ} {x y : A X} {σ : Perm X}

lemma Last.symm (h : Last t D x y σ) : Last t D y x σ⁻¹ := by
  refine ⟨h.capsY,h.capsX,(AddEquiv.mk _ h.sum).symm.map_add',?_⟩
  rw [dist_comm, ← dist_run σ]
  rw [show σ⁻¹ = (invG σ : X ⇝ X) from rfl, run_inv']
  exact h.dist_le

lemma Step.symm (h : Step t k D ε x y σ) : Step t k D ε y x σ⁻¹ := by
  cases h with
  | last h => exact .last h.symm
  | oval h s => rw [inv_one]; exact .oval h s.symm

lemma BoundedStepChain.reverse (h : BoundedStepChain t k D ε n x y σ) :
    BoundedStepChain t k D ε n y x σ⁻¹ := by
  induction h with
  | refl => rw [inv_one]; exact .refl ..
  | tail _ s ih => rw [mul_inv_rev]; exact ih.head s.symm

variable {p : ℍ → U} {ρ : deck p →* Perm X} {f : ℍ → A X}

lemma Oval.mono (h : Oval t k D ε p ρ f)
    (hk : 1 ≤ k) (hd : D ≤ D') (he : ε ≤ ε') :
    Oval t k D' ε' p ρ f :=
  let hk' := zero_le_one.trans hk
  let hl := Real.log_nonneg hk
  { h with
    lip := h.lip.weaken (by gcongr)
    price := h.price.trans (by gcongr) }

lemma BoundedStepChain.weaken (h : BoundedStepChain t k D ε n x y σ)
    (hk : 1 ≤ k) (hd : D ≤ D') (he : ε ≤ ε') :
    BoundedStepChain t k D' ε' n x y σ := by
  refine h.imp ?_
  intro _ _ _ s
  cases s with
  | last e => exact .last { e with dist_le := e.dist_le.trans hd }
  | oval e u => exact .oval (e.mono hk hd he) (u.mono hd)

lemma Oval.shortStepChain (h : Oval t k D ε p ρ f)
    {v : Fin (n+1) → ℍ} (hv : ∀ i : Fin n, Skip D p (v i.castSucc) (v i.succ)) :
    BoundedStepChain t k D ε n (f (v 0)) (f (v (Fin.last n))) 1 := by
  suffices ∀ j, BoundedStepChain t k D ε j.val (f (v 0)) (f (v j)) 1 from this (Fin.last n)
  refine Fin.induction (.refl ..) fun i s => ?_
  simpa using s.tail (Step.oval h (hv i))

theorem deck_shortStepChain (hp : Fleet .hyp p) (γ : deck p) (w : ℍ) {d : ℝ} :
    ∃ D : ℝ, ∃ n : ℕ,
      ∀ {A : Arena} {X : Type} [AddCommGroup X] {ρ} {f : ℍ → A X}
        {t : Therm} {k ε}, 1 ≤ k → Oval t k d ε p ρ f →
      BoundedStepChain t k D ε n (f w) (f w) (ρ γ) := by
  obtain ⟨n,v,e,h0,hl,hv⟩ := skips hp (γ.val w) w
  let D := max d (max e 0)
  have hD : 0 ≤ D := le_max_of_le_right (le_max_right ..)
  refine ⟨D,n+1,?_⟩
  intro A X _ ρ f t k ε hk hf
  have s := (hf.mono hk (le_max_left d _) le_rfl).shortStepChain
    (fun i => (hv i).mono (show e ≤ D from le_max_of_le_right (le_max_left ..)))
  rw [hl,h0] at s
  rw [← one_mul (ρ γ)]
  exact s.head (.last ⟨hf.caps _,hf.caps _,hf.sum γ,
    by rw [hf.eqv, dist_self]; exact hD⟩)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
