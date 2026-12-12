module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Representatives
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.EtaleCard
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Cost.Duality
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Convergence of Puiseux solutions

A rank bound on the number of solutions allows comparison with analytic branches.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux

open Function LaurentSeries
open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable [Module.Finite A B] [Algebra.Etale A B]

section Count
variable {K : Type} [Field K] (τ : A →+* K)

/-- Count using a domain quotient. -/
public lemma card_sol [IsAlgClosed K] (p : Ideal A) [p.IsPrime] (hp : p ≤ RingHom.ker τ) :
    Nat.card (Sol τ B) = Module.finrank (A ⧸ p) ((A ⧸ p) ⊗[A] B) := by
  let σ := Ideal.Quotient.lift p τ hp
  have e : τ = σ.comp (algebraMap A _) := RingHom.ext fun _ => rfl
  let := σ.toAlgebra
  rw [e, ← Nat.card_congr Sol.tensorEquiv]
  change Nat.card (Sol (algebraMap (A ⧸ p) K) _) = _
  rw [Nat.card_congr Sol.equivAlgHom]
  exact ReturnBounds.etale_card ..
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Cost.finite_sol

public lemma card_sol_le (p : Ideal A) [p.IsPrime] (hp : p ≤ RingHom.ker τ) :
    Nat.card (Sol τ B) ≤ Module.finrank (A ⧸ p) ((A ⧸ p) ⊗[A] B) := by
  let f := algebraMap K (AlgebraicClosure K)
  have hf : p ≤ RingHom.ker (f.comp τ) := by
    intro a ha
    rw [RingHom.mem_ker, RingHom.comp_apply, show τ a = 0 from hp ha, map_zero]
  rw [← card_sol (f.comp τ) p hf]
  exact Nat.card_le_card_of_injective (fun u => u.map f)
    fun _ _ e => Sol.ext fun b => f.injective (DFunLike.congr_fun e b)

end Count

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Cost.finite_sol

variable {s t : Setting A} {x y : A →+* ℂ}

lemma generic (hx : s.Reports x) : RingHom.ker s.float ≤ RingHom.ker x := by
  intro a ha
  have h := hx.sum a
  rw [show s.float a = 0 from ha] at h
  exact h.unique .zero

public lemma Conjugate.card {σ} (h : Conjugate s t σ) (hx : s.Reports x) (hy : t.Reports y) :
    Nat.card (Sol x B) = Nat.card (Sol y B) := by
  have le : RingHom.ker s.float ≤ RingHom.ker t.float := by
    intro a ha
    rw [RingHom.mem_ker, ← h, show s.float a = 0 from ha, map_zero]
  have := RingHom.ker_isPrime s.float
  rw [card_sol x _ (generic hx), card_sol y _ (le.trans (generic hy))]

variable {e : ℕ+} {f : B →+* ℂ⸨X⸩}

/-- Suppose one branch has been chosen through each ordinary solution.
Any branch matches one of those in Puiseux series. -/
lemma all {d} (hx : s.Reports x)
    (g : Sol x B → B →+* ℂ⸨X⸩)
    (bg : ∀ u, Branch s d (g u)) (eg : ∀ u, Emits s d (g u) u.toRingHom)
    (hf : Branch s e f) :
    ∃ u, Same e f d (g u) := by
  let base := deepen (e * d) s.float
  have le : RingHom.ker s.float ≤ RingHom.ker base := by
    intro a ha
    change expand (e*d) (s.float a) = 0
    rw [show s.float a = 0 from ha, map_zero]
  have card : Nat.card (Sol base B) ≤ Nat.card (Sol x B) := by
    have := RingHom.ker_isPrime s.float
    rw [card_sol x _ (generic hx)]
    exact card_sol_le base _ le
  let lift (u : Sol x B) : Sol base B :=
    ⟨deepen e (g u), (bg u).deepen e⟩
  have inj : Injective lift := by
    intro u v h
    have e : g u = g v := RingHom.ext fun b =>
      expand_injective e (DFunLike.congr_fun h b)
    have eq := (eg u).unique (e.symm ▸ eg v)
    ext b
    have := DFunLike.congr_fun eq b
    exact this
  have bb : Branch s (e * d) (deepen d f) := by
    rw [mul_comm]; exact hf.deepen d
  let l : Sol base B := ⟨_, bb⟩
  obtain ⟨u, h⟩ := (inj.bijective_of_nat_card_le card).surjective l
  exact ⟨u, fun b => DFunLike.congr_fun h.symm b⟩

/-- Every Puiseux solution over a converging series converges on
the corresponding root disk (punctured). -/
public lemma Branch.ready (hf : Branch s e f)
    {r} (hr : 0 < r) (h : Ready s.float r) : Ready f (rootRad r e) := by
  obtain ⟨z,hz⟩ := sector_nonempty hr
  let t := { s with z := z }
  let k : Ready t.float r := h
  have hx := k.reports t hz
  obtain ⟨d,l⟩ := exists_branch_disk (B := B) hx k hz
  choose g bg eg rg using l
  obtain ⟨u,hu⟩ := all hx g bg eg hf
  exact (rg u).move hr hu.symm

public lemma Branch.emits (hf : Branch s e f) (hx : s.Reports x) :
    ∃ u : Sol x B, Emits s e f u.toRingHom := by
  obtain ⟨r,hz,h⟩ := hx.interior
  obtain ⟨d,l⟩ := exists_branch_disk (B := B) hx h hz
  choose g bg eg rg using l
  obtain ⟨u,hu⟩ := all hx g bg eg hf
  exact ⟨u, (eg u).move hu.symm⟩

public lemma exists_branch (hx : s.Reports x) (u : Sol x B) :
    ∃ e f, Branch s e f ∧ Emits s e f u.toRingHom := by
  obtain ⟨_,hz,h⟩ := hx.interior
  obtain ⟨d,l⟩ := exists_branch_disk (B := B) hx h hz
  obtain ⟨f,hf,ef,_⟩ := l u
  exact ⟨_,_,hf,ef⟩

variable {u v : B →+* ℂ}

/-- Same ordinary solution iff same Puiseux series. -/
public lemma solution_eq_iff {d g} (hx : s.Reports x)
    (hf : Branch s e f) (ef : Emits s e f u)
    (hg : Branch s d g) (eg : Emits s d g v) :
    u = v ↔ Same e f d g := by
  refine ⟨?_, fun h => (ef.move h).unique eg⟩
  rintro rfl
  obtain ⟨_,hz,h⟩ := hx.interior
  obtain ⟨_,l⟩ := exists_branch_disk (B := B) hx h hz
  choose j bj ej rj using l
  obtain ⟨u₁,h₁⟩ := all hx j bj ej hf
  obtain ⟨u₂,h₂⟩ := all hx j bj ej hg
  have eq := ((ef.move h₁).unique (ej _)).symm.trans ((eg.move h₂).unique (ej _))
  have : u₁ = u₂ := by
    ext b
    have := DFunLike.congr_fun eq b
    exact this
  subst u₂
  exact h₁.trans h₂.symm

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux
