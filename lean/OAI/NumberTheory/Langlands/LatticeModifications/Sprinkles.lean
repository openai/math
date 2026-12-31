module

public import OAI.NumberTheory.Langlands.LatticeModifications.Garland
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Air

/-!
# Rational tuning of the unary exposures
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Topology

namespace Pie

variable {A : Type}

def Exact (y : A → ℝ) : Prop := ∀ i, ∃ q : ℚ, y i = q

lemma dense_exact : Dense {y : A → ℝ | Exact y} := by
  have h : DenseRange (fun x : A → ℚ => fun i => (x i : ℝ)) :=
    DenseRange.piMap (fun i => Rat.denseRange_cast)
  exact h.mono (by rintro _ ⟨x,rfl⟩; exact fun i => ⟨_,rfl⟩)

end Pie
namespace FieldSetup.Garland
open Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {ss : Finset Bool} {ι : Type} [Fintype ι]
    {G : Garland a ss ι} {p : Nat.Primes}

lemma Good.tune (h : G.Good p) {U : Set (G.Socket → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, Exact (G.hope p y) := by
  have ho : IsOpenMap (G.hope p) :=
    (G.hope p).isOpenMap_of_finiteDimensional h.hope_onto
  obtain ⟨_, ⟨y,hy,rfl⟩,h⟩ := dense_exact.inter_open_nonempty _ (ho U hU) (hne.image _)
  exact ⟨y,hy,h⟩

end FieldSetup.Garland

namespace Pie

section
variable {A : Type} [Fintype A] {x : A → ℝ}

private def walls (z : A → ℝ) (t : ℝ) : Option A → A → ℝ
  | none => z
  | some i => z + t • point i

private def inside (z : A → ℝ) (t : ℝ) (y : A → ℝ) : Prop :=
  (∀ i, z i < y i) ∧ ∑ i, (y i - z i) < t

private lemma interpolate {z : A → ℝ} (hz : Exact z)
    (t : ℚ) (ht : 0 < (t:ℝ)) {y : A → ℝ} (hy : Exact y)
    (e : inside z t y) :
    ∃ j : Option A → ℝ, (∀ i, 0 < j i) ∧ Exact j ∧ ∑ i, j i = 1 ∧
      ∑ i, j i • walls z t i = y := by
  classical
  let f := fun i => (y i - z i) / (t:ℝ)
  have hf : Exact f := by
    intro i; obtain ⟨p,hp⟩ := hz i; obtain ⟨q,hq⟩ := hy i
    exact ⟨(q-p)/t, by simp [f,hp,hq]⟩
  refine ⟨fun i => i.elim (1 - ∑ i, f i) f, ?_, ?_, by simp, ?_⟩
  · rintro (_|i)
    · simpa [f, ← Finset.sum_div, div_lt_one ht] using e.2
    · exact div_pos (sub_pos.mpr (e.1 _)) ht
  · rintro (_|i)
    · choose q hq using hf
      exact ⟨1 - ∑ i, q i, by simp [hq]⟩
    · exact hf i
  · rw [Fintype.sum_option]
    change (1 - ∑ i, f i) • z + ∑ i, f i • (z + _) = y
    simp only [smul_add, Finset.sum_add_distrib]
    rw [← add_assoc, ← Finset.sum_smul, ← add_smul, sub_add_cancel, one_smul]
    ext i
    simp [f, smul_smul, point_eq, Pi.single_apply, Finset.sum_apply, ht.ne']

lemma simplex_mem {U : Set (A → ℝ)} (h : U ∈ 𝓝 x) :
    ∃ χ : Option A → A → ℝ, (∀ i, χ i ∈ U) ∧ (∀ i, Exact (χ i)) ∧
      ∀ᶠ y in 𝓝 x, Exact y → ∃ j : Option A → ℝ,
        (∀ i, 0 < j i) ∧ Exact j ∧ ∑ i, j i = 1 ∧ ∑ i, j i • χ i = y := by
  classical
  obtain ⟨U', hs, ho, hx⟩ := mem_nhds_iff.mp h
  have mov : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, walls x t i ∈ U' := by
    rw [eventually_all]
    rintro (_|i)
    · exact Eventually.of_forall (fun _ => hx)
    exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
      (ho.mem_nhds (by simpa using hx))
  obtain ⟨d, hd, in_m⟩ := Metric.eventually_nhds_iff.mp mov
  obtain ⟨t,ht,htd⟩ := exists_rat_btwn hd
  have good := in_m (show dist (t:ℝ) 0 < d by rwa [Real.dist_eq, sub_zero, abs_of_pos ht])
  have base : ∀ᶠ z in 𝓝 x, (∀ i, walls z t i ∈ U') ∧ ∑ i, (x i - z i) < (t:ℝ) := by
    refine Eventually.and ?_
      ((show ContinuousAt (fun z => ∑ i, (x i - z i)) x by apply Continuous.continuousAt; fun_prop).eventually
        (gt_mem_nhds (by simpa using ht)))
    rw [eventually_all]
    intro i
    have hcont : ContinuousAt (fun z => walls z t i) x := by
      cases i <;> simp only [walls] <;> fun_prop
    exact hcont.eventually (ho.mem_nhds (good i))
  obtain ⟨r,hr,inside_r⟩ := Metric.eventually_nhds_iff.mp base
  choose q qm qp using (fun i => exists_rat_btwn (sub_lt_self (x i) hr))
  let z := fun i => (q i : ℝ)
  have hz : Exact z := fun i => ⟨_,rfl⟩
  have near : dist z x < r := by
    rw [dist_pi_lt_iff hr]
    intro i; rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (qp _)),
      sub_lt_comm]; exact qm _
  obtain ⟨mem,l⟩ := inside_r near
  refine ⟨walls z t, fun i => hs (mem i), ?_, ?_⟩
  · rintro (_|i)
    · exact hz
    intro a
    exact ⟨q a + t * (if a = i then 1 else 0), by by_cases e : a = i <;> simp [e,z,walls,point_eq]⟩
  refine Eventually.mono (show ∀ᶠ y in 𝓝 x, inside z t y from ?_)
    (fun y e hy => interpolate hz t ht hy e)
  refine Eventually.and ?_
    ((show ContinuousAt (fun y => ∑ i, (y i - z i)) x by apply Continuous.continuousAt; fun_prop).eventually
      (gt_mem_nhds l))
  rw [eventually_all]
  intro i
  exact (continuous_apply i).continuousAt.eventually (lt_mem_nhds (qp i))

end
end Pie
end OAI.NumberTheory.Langlands.LatticeModifications

