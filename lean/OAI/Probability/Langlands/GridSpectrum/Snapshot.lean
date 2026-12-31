module

public import OAI.Probability.Langlands.GridSpectrum.Features
public import OAI.Probability.Langlands.GridSpectrum.Selection

/-!
# Snapshot and readout principle

A snapshot on the label space consists of a projected vector and frames on
blocks of vectors. Any observation which agrees on matched blocks is read
from bits, uniformly for all choices of blocks.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

namespace OAI.Probability.Langlands.GridSpectrum

open scoped RealInnerProductSpace
open InnerProductSpace

open scoped Analysis.Langlands.RealOrth Rep

lemma ball_nonempty (n : ℕ) : Nonempty (Ball n) := ⟨⟨0,by simp⟩⟩

attribute [local instance] ball_nonempty

def Rep.Ok (r : Rep) (x : ℕ → Label) : Prop := Empirical r.Q (r.F ∘ x)

structure Snapshot (r : Rep) where
  n : ℕ
  coord : Label → Ball n
  frame : (ℕ → Label) → Orth n
  mc : Measurable coord
  mf : Measurable frame
  rotate {x y : ℕ → Label} (hx : r.Ok x) (g : Orth n)
      (e : ∀ i, g • coord (x i) = coord (y i)) :
    frame y * g = frame x
  matchable {ι : Type} {x y : ι → Label} {k : ℕ → ι}
      (hx : r.Ok (x ∘ k)) (hy : r.Ok (y ∘ k))
      (e : ∀ i j, ⟪r.F (x i),r.F (x j)⟫ = ⟪r.F (y i),r.F (y j)⟫) :
    ∃ g : Orth n, ∀ i, g • coord (x i) = coord (y i)

attribute [fun_prop] Snapshot.mc Snapshot.mf

def Snapshot.Varies {r : Rep} (t : Snapshot r) : Prop :=
  ∀ ⦃i j : ℕ⦄, i ≠ j → ¬ ∀ᵐ s ∂r.P, t.coord (X i s) = t.coord (X j s)

namespace Rep

/-- Frames for one mode. No requirement that it detect variation across rows. -/
lemma snapshot_eig (r : Rep) {c : ℝ} (hc : c ≠ 0) :
    ∃ (t : Snapshot r) (e : eig r.Q c ≃ₗᵢ[ℝ] Vec t.n), ∀ x,
      (t.coord x).val = e ((eig r.Q c).orthogonalProjectionOnto (r.F x)) := by
  let E := eig r.Q c
  have fd : FiniteDimensional ℝ (eig r.Q c) :=
    ContinuousLinearMap.finite_dimensional_eigenspace r.compact_Q c hc
  let n := Module.finrank ℝ E
  let u : E ≃ₗᵢ[ℝ] Vec n := (stdOrthonormalBasis ℝ E).repr
  let P := E.orthogonalProjectionOnto
  let f (x : Label) : Ball n := ⟨u (P (r.F x)), by
    rw [Metric.mem_closedBall, dist_zero_right, u.norm_map]
    exact (E.norm_orthogonalProjectionOnto_apply_le _).trans (r.norm_F _)⟩
  have mf : Measurable f := ((u.continuous.comp P.continuous).measurable.comp r.mF).subtype_mk
  have sep {x : ℕ → Label} (hx : r.Ok x) (a b : Orth n)
      (eq : a • (f ∘ x) = b • (f ∘ x)) : a = b := by
    refine LinearIsometryEquiv.symm_bijective.injective (LinearIsometryEquiv.ext fun z ↦ ?_)
    refine u.symm.injective (Empirical.separates hx hc _ _ fun i ↦ ?_)
    have e : a (u (P (r.F (x i)))) = b (u (P (r.F (x i)))) :=
      congrArg Subtype.val (congrFun eq i)
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
        ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ ((r.F ∘ x) i),
        ← u.inner_map_eq_flip, ← u.inner_map_eq_flip,
        ← a.inner_map_eq_flip, ← b.inner_map_eq_flip]
    exact congrArg (fun t ↦ ⟪t,z⟫) e
  obtain ⟨g,mg,eg⟩ := framing (Orth n) (ℕ → Ball n)
  refine ⟨⟨n,f,fun x ↦ g (f ∘ x),mf,mg.comp (by fun_prop),?_,?_⟩,u,fun _ ↦ rfl⟩
  · intro x y hx a e
    apply sep hx
    rw [mul_smul, ← show a • (f ∘ x) = f ∘ y from funext e]
    exact eg _ _
  · intro ι x y k hx hy e
    obtain ⟨a,ha⟩ := Empirical.match_projects (x := r.F ∘ x) (y := r.F ∘ y) (r := k)
      hx hy hc e
    refine ⟨u.symm.trans (a.trans u), fun i ↦ Subtype.ext ?_⟩
    change u (a (u.symm (u _))) = u _
    rw [u.symm_apply_apply]
    exact congrArg u (ha i)

lemma snapshot (r : Rep) (hv : 0 < r.law {b | b 0 0 ≠ b 1 0}) :
    ∃ t : Snapshot r, t.Varies := by
  obtain ⟨c,hc,v,mv,ne⟩ := r.mode hv
  obtain ⟨t,u,hu⟩ := r.snapshot_eig hc
  refine ⟨t,?_⟩
  intro i j h ae
  apply ne
  rw [← r.ae_pair h (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  filter_upwards [ae] with s eq
  have e := congrArg Subtype.val eq
  rw [hu, hu] at e
  let w : eig r.Q c := ⟨v,mv⟩
  change ⟪(w.val),r.row i s⟫ = ⟪(w.val),r.row j s⟫
  rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left w (r.row j s)]
  exact congrArg (inner ℝ w) (u.injective e)

lemma mOk (r : Rep) : MeasurableSet {x | r.Ok x} := by
  borelize (r.H →L[ℝ] r.H)
  have m (n : ℕ) : Continuous
      (fun x : ℕ → r.H ↦ (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, outer (x i)) := by fun_prop
  unfold Ok Empirical
  refine measurableSet_tendsto _ fun n ↦ (m n).measurable.comp ?_
  fun_prop

end Rep

lemma Snapshot.readout {r : Rep} (t : Snapshot r)
    {ι κ : Type} [Countable ι] [Countable κ] [Nonempty κ]
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (block : κ → ℕ → ι) (F : (ι → Label) → Z) (mF : Measurable F)
    (inv : ∀ x y, ∀ g : Orth t.n, (∀ i, g • t.coord (x i) = t.coord (y i)) →
      (∀ j, t.frame (y ∘ block j) * g = t.frame (x ∘ block j)) → F x = F y) :
    ∃ a : (ι → ℕ → Bool) → Z, Measurable a ∧
      ∀ (row : ι → ℕ) (col : ℕ ↪ ℕ), (∀ j, Function.Injective (row ∘ block j)) →
        ∀ᵐ s ∂r.P, a (fun i k ↦ bitsOf r.b s (row i) (col k)) = F (fun i ↦ X (row i) s) := by
  let good := {z : (ι → ℕ → Bool) × (ι → Label) |
    (∀ i j, Reads (z.1 i) (z.1 j) ⟪r.F (z.2 i),r.F (z.2 j)⟫) ∧
    (∀ j, r.Ok (z.2 ∘ block j))}
  have m : MeasurableSet good := by
    simp only [good,ofPred_and,ofPred_forall]
    refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      mReads (by fun_prop) (by fun_prop) (by fun_prop)).inter
      (MeasurableSet.iInter fun j ↦ r.mOk.preimage (by fun_prop))
  have h : ∀ z ∈ good, ∀ w ∈ good, z.1 = w.1 → F z.2 = F w.2 := by
    rintro ⟨b,x⟩ ⟨rx,ox⟩ ⟨b',y⟩ ⟨ry,oy⟩ e
    change b = b' at e
    subst b'
    obtain ⟨j⟩ := ‹Nonempty κ›
    obtain ⟨g,hg⟩ := t.matchable (ox j) (oy j)
      (fun i j ↦ tendsto_nhds_unique (rx i j) (ry i j))
    exact inv x y g hg fun j ↦ t.rotate (ox j) g fun _ ↦ hg _
  obtain ⟨a,ma,ha⟩ := factor_on m measurable_fst (mF.comp measurable_snd) h
  refine ⟨a,ma,fun row col inj ↦ ?_⟩
  filter_upwards [
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ r.reads col (row i) (row j),
    ae_all_iff.mpr fun j ↦ r.empirical ⟨_,inj j⟩] with s rs es
  exact ha ((fun i k ↦ bitsOf r.b s (row i) (col k)),(fun i ↦ X (row i) s)) ⟨rs,es⟩

end OAI.Probability.Langlands.GridSpectrum
