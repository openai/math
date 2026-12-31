module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.FeeExact
public import OAI.NumberTheory.Langlands.CubeGap

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.VisibleFee
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World
import OAI.NumberTheory.Langlands.UFrame.Diagonal

/-! Saturation for countably many subobject tests in a wheel with a fixed nilpotence bound (no length bound required). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Pulse Filter
open scoped Topology ENNReal

variable {I : Type} {g : Fog I}

private lemma compact_image (U : UFrame I) [U.CI] {K : Type} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [FirstCountableTopology K]
    {A : I → Type} {B : Type} (f : B → K)
    (cut : ((i : I) → A i) → B) (sur : Function.Surjective cut)
    (raw : (i : I) → A i → K)
    (lim : ∀ x, Tendsto (fun i => raw i (x i)) U.f (𝓝 (f (cut x))))
    {J : Type} (V : Ultrafilter J) (b : J → B) :
    ∃ c : B, Tendsto (fun j => f (b j)) V (𝓝 (f c)) := by
  choose a ha using fun j => sur (b j)

  have h : ∃ y : K, Tendsto (fun j => f (b j)) V (𝓝 y) :=
    ⟨_, (V.map fun j => f (b j)).le_nhds_lim⟩
  obtain ⟨y,hy⟩ := h
  obtain ⟨s,op,base⟩ := (nhds_basis_opens y).exists_antitone_subbasis
  have e (n : ℕ) : ∀ᶠ j in (V : Filter J), ∀ᶠ i in U.f, raw i (a j i) ∈ s n := by
    filter_upwards [hy ((op n).2.mem_nhds (op n).1)] with j hj
    exact lim (a j) ((op n).2.mem_nhds (by rw [ha]; exact hj))
  obtain ⟨r,hr⟩ := U.diagonal_countable _ _ e
  let x := fun i => a (r i) i
  exact ⟨cut x, (tendsto_nhds_unique (lim x)
    (base.tendsto_right_iff.mpr fun n _ => hr n)).symm ▸ hy⟩

variable [Serre.Available.{0}]

/-- A directed gap, allowing infinite length. -/
def deltaGap (g : Fog I) {X : g.world} (S T : Sb X) :=
  fee g (S.defect T)

private lemma seam_lim {X : g.world} {x : ∀ i, g.C i} (a : g.fuse.Seam x X)
    {n} (h : AOut g n x) (S T : ∀ i, Sb (x i)) :
    Tendsto (fun i => ENNReal.ofReal (worth g i (S i) (T i))) g.U.f
      (𝓝 (deltaGap g (a.cut S) (a.cut T))) := by
  have h' : AOut g n (fun i => (S i).defect (T i)) := by
    change ∀ᶠ i in g.U.f, Out (g.p i).τ n ((S i).defect (T i))
    filter_upwards [h] with i hi
    exact (hi.quot (T i).proj_epic).sub (Sb.incl_monic _)
  obtain ⟨e⟩ := (a.cut_cut S).defect_iso (a.cut_cut T)
  unfold deltaGap
  rw [← fee_iso g e]
  change Tendsto _ _ (𝓝 (fee g (g.F _)))
  rw [fee_F g h']
  simp only [worth_defect]
  exact price_limit _ _

private lemma seam_surj {X : g.world} {x : ∀ i, g.C i} (a : g.fuse.Seam x X) :
    Function.Surjective a.cut := by
  intro S
  obtain ⟨s,h⟩ := g.cut_surjective x (a.iso.hom.pull S)
  refine ⟨s,?_⟩
  change a.iso.hom.push (g.fuse.cut s) = S
  rw [h, Mor.push_pull, a.iso.hom_epic.range, inf_top_eq]

lemma saturate [g.U.CI] {X : g.world} {n} (h : Out g.τ n X)
    {K : Type} [Countable K] (T : K → Sb X)
    {J : Type} (V : Ultrafilter J) (B : J → Sb X) :
    ∃ S : Sb X, ∀ k,
      Tendsto (fun j => deltaGap g (T k) (B j)) V (𝓝 (deltaGap g (T k) S)) ∧
      Tendsto (fun j => deltaGap g (B j) (T k)) V (𝓝 (deltaGap g S (T k))) := by
  obtain ⟨x,h',⟨e⟩⟩ := repr_out g h
  let a : g.fuse.Seam x X := ⟨e⟩
  choose t ht using fun k => seam_surj a (T k)
  let f : Sb X → K → ℝ≥0∞ × ℝ≥0∞ := fun S k =>
    (deltaGap g (T k) S, deltaGap g S (T k))
  let raw := fun i (s : Sb (x i)) k =>
    (ENNReal.ofReal (worth g i (t k i) s), ENNReal.ofReal (worth g i s (t k i)))
  have ht' (s) : Tendsto (fun i => raw i (s i)) g.U.f (𝓝 (f (a.cut s))) := by
    apply tendsto_pi_nhds.mpr
    intro k
    dsimp only [f]
    rw [← ht]
    exact (seam_lim a (aOut_of_out g h') (t k) s).prodMk_nhds
      (seam_lim _ (aOut_of_out g h') _ _)
  obtain ⟨S,hS⟩ := compact_image g.U f _ (seam_surj a) raw ht' V B
  refine ⟨S,fun k => ?_⟩
  have hk := tendsto_pi_nhds.mp hS k
  have h1 := (continuous_fst.tendsto _).comp hk
  have h2 := (continuous_snd.tendsto _).comp hk
  exact ⟨h1,h2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
