module

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stencil
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import OAI.NumberTheory.Langlands.LatticeModifications.Value
public import OAI.NumberTheory.Langlands.Euler.Limit
public import OAI.NumberTheory.Langlands.Euler.Taylor
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

/-!
Recording horizontal measurement polynomials via all derivatives at
zero. We use this encoding for collapse coherence (the Ticket
comparison already tracks values of all eligible scripts).
-/
open _root_.Filter Topology Lab Euler
open scoped CoeffNorm

open MvPolynomial

namespace Film
variable {σ τ : Type} [Finite σ] [Finite τ]

lemma runeAt_apply (x l) (p : MvPolynomial σ ℂ) :
    runeAt x l p = eval x (Euler.diff (rune l) p) := by
  simp [runeAt]

lemma rune_zero {p : MvPolynomial σ ℂ}
    (h : ∀ l, runeAt 0 l p = 0) : p = 0 := by
  apply (orthant σ).determining_qpos
  rintro _ ⟨q,_,rfl⟩
  generalize qr q = x
  have k := congrArg (eval 0) (Euler.shiftBy_eq_sum (rc x) (p:=p) le_rfl)
  rw [Euler.eval_shiftBy, map_sum] at k
  simp only [add_zero] at k
  rw [k]
  refine Finset.sum_eq_zero fun n _ => ?_
  have e : eval 0 (Euler.diff (dir (rc x) ^ n) p) = 0 := by
    simpa [runeAt_apply, rune] using h (List.replicate n x)
  rw [Euler.eval_smul,e,smul_zero]

lemma rune_ext {p q : MvPolynomial σ ℂ}
    (h : ∀ l, runeAt 0 l p = runeAt 0 l q) : p = q :=
  sub_eq_zero.mp (rune_zero fun l => by rw [map_sub,h,sub_self])

def watch (r : Route σ τ) : MvPolynomial τ ℂ →ₗ[ℂ] MvPolynomial σ ℂ :=
  (Euler.pull 0 r.lin).toLinearMap

omit [Finite τ] in
lemma watch_degree (r : Route σ τ) (p) : (watch r p).totalDegree ≤ p.totalDegree :=
  totalDegree_pull_le ..

lemma runeAt_watch (r : Route σ τ) (x l p) :
    runeAt x l (watch r p) = runeAt (r.lin x) (l.map r.vec) p := by
  rw [runeAt_apply,runeAt_apply,watch,AlgHom.toLinearMap_apply,diff_pull,eval_pull,zero_add]
  have : pushDir r.lin (rune l) = rune (l.map r.vec) := by
    simp [rune,map_list_prod,List.map_map,Function.comp_def,pushDir_dir,r.real]
  rw [this]

abbrev Reel (σ : Type) := List (σ → ℝ) → ℂ

/-- Bounded-degree polynomial reconstructed from finitely many derivatives. -/
lemma projector (σ : Type) [Finite σ] (D : ℕ) :
    ∃ g : Reel σ →L[ℂ] MvPolynomial σ ℂ,
      (∀ a, (g a).totalDegree ≤ D) ∧
      ∀ p, p.totalDegree ≤ D → g (fun l => runeAt 0 l p) = p := by
  let m := restrictTotalDegree σ ℂ D
  let f l := (runeAt 0 l).comp m.subtype
  obtain ⟨S,j,h⟩ := Euler.finite_frames f (fun p hp => Subtype.ext (rune_zero hp))
  let k : Reel σ →L[ℂ] (S → ℂ) :=
    ⟨LinearMap.pi (fun l => LinearMap.proj l.val),continuous_pi (fun _ => continuous_apply _)⟩
  refine ⟨(LinearMap.toContinuousLinearMap (m.subtype.comp j)).comp k,
    fun a => (mem_restrictTotalDegree ..).mp (j (k a)).property,
    fun p hp => congrArg m.subtype (h ⟨p,(mem_restrictTotalDegree ..).mpr hp⟩)⟩

def spool (D : ℕ) : Reel σ →L[ℂ] MvPolynomial σ ℂ := (projector σ D).choose

lemma degree (D : ℕ) (a : Reel σ) : (spool D a).totalDegree ≤ D :=
  (projector σ D).choose_spec.1 a

lemma runes {p : MvPolynomial σ ℂ} {D} (h : p.totalDegree ≤ D) :
    spool D (fun l => runeAt 0 l p) = p :=
  (projector σ D).choose_spec.2 p h

variable {I : Type*} {u : Filter I} {P : I → MvPolynomial σ ℂ} {D : ℕ}
    {a : Reel σ}

lemma tendsto_spool (d : ∀ᶠ i in u, (P i).totalDegree ≤ D)
    (h : ∀ l, Tendsto (fun i => runeAt 0 l (P i)) u (𝓝 (a l))) :
    Tendsto P u (𝓝 (spool D a)) :=
  have t : Tendsto (fun i l => runeAt 0 l (P i)) u (𝓝 a) := tendsto_pi_nhds.mpr h
  (((spool D).continuous.tendsto a).comp t).congr' (d.mono fun _ => runes)

lemma rune_spool [u.NeBot] (d : ∀ᶠ i in u, (P i).totalDegree ≤ D)
    (h : ∀ l, Tendsto (fun i => runeAt 0 l (P i)) u (𝓝 (a l))) (l) :
    runeAt 0 l (spool D a) = a l :=
  tendsto_nhds_unique
    (tendsto_linear_degree (A := runeAt 0 l) (L := fun _ => runeAt 0 l)
      d (tendsto_spool d h) (fun _ => tendsto_const_nhds))
    (h l)

end Film
end OAI.NumberTheory.Langlands.LatticeModifications
