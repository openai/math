module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.FinSum
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Panels
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Portal

/-!
# Summing the leaks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

namespace RC

/-- All branches over a finite set of primes. -/
def branches (K : Type) [Field K] [NumberField K] (s : Finset Nat.Primes) :
    Finset (FinPlace K) := s.sigma (fun _ => Finset.univ)

@[simp] theorem mem_branches (s : Finset Nat.Primes) (v : FinPlace K) :
    v ∈ branches K s ↔ v.1 ∈ s := by
  simp [branches]

end RC
namespace Venue
variable (V : Venue K R) (weight : ∀ v, wt v = (Module.finrank ℚ K : ℝ)⁻¹)

def share (v : FinPlace K) {X : H.Obj} (U T : X.Sub) : G.R :=
  ((V.panel v X).image U).leak ((V.panel v X).image T)

include weight in
theorem st_share (v : FinPlace K) {X : H.Obj} {U T : X.Sub} {r : ℝ}
    (h : HasSt (V.leak v X U T) r) : HasSt (V.share v U T) (wt v * r) := by
  have g := (HasSt.ofReal G (wt v)).mul h
  rw [leak,← mul_assoc,weight] at g
  have z : (Module.finrank ℚ K : G.R) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [St.cast_inv, St.cast_natCast,inv_mul_cancel₀ z,one_mul,← weight v] at g
  exact g

variable {X : Nat.Primes → H.Obj}

theorem sum_share (s : Finset Nat.Primes) (U T : ∀ p, (X p).Sub) :
    ∑ v ∈ branches K s, V.share v (U v.1) (T v.1) =
    ∑ p ∈ s, (U p).leak (T p) := by
  rw [branches,Finset.sum_sigma]
  exact Finset.sum_congr rfl fun p _ => (V.panels p).sum_leak (U p) (T p)

include weight in
theorem st_sum_leak (s : Finset Nat.Primes) (U T : ∀ p, (X p).Sub) {r : FinPlace K → ℝ}
    (h : ∀ v ∈ branches K s, HasSt (V.leak v (X v.1) (U v.1) (T v.1)) (r v)) :
    HasSt (∑ p ∈ s, (U p).leak (T p)) (∑ v ∈ branches K s, wt v * r v) := by
  rw [← V.sum_share s]
  exact st_sum _ fun v hv => V.st_share weight v (h v hv)


/-- Partial sum estimate used for rebate under truncation at finite depth. -/
theorem le_sum_leak (s : Finset (FinPlace K)) (U T : ∀ p, (X p).Sub)
    {r : FinPlace K → ℝ}
    (h : ∀ v ∈ s, ∃ x : G.R, x ≤ V.share v (U v.1) (T v.1) ∧ HasSt x (wt v * r v)) :
    ∃ F : Finset Nat.Primes, G.ofReal (∑ v ∈ s, wt v * r v) ≤ₐ[2]
      ∑ p ∈ F, (U p).leak (T p) := by
  classical
  refine ⟨s.image Sigma.fst, ?_⟩
  choose! x le st using h
  have hx : ∑ v ∈ s, x v ≤ ∑ p ∈ s.image Sigma.fst, (U p).leak (T p) := by
    rw [← V.sum_share]
    refine (Finset.sum_le_sum le).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => HX.Obj.Sub.leak_nonneg ..))
    intro v hv
    exact (mem_branches ..).mpr (Finset.mem_image_of_mem _ hv)
  trop only [hx,st_sum s st]

end OAI.NumberTheory.ShaFiniteness.Venue
