module

public import OAI.NumberTheory.Langlands.LatticeModifications.Amplify.Rich
public import OAI.NumberTheory.Langlands.LatticeModifications.Amplify.Paste
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.QC.Spans
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
import OAI.NumberTheory.Langlands.AG.AffineLocus
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # From componentwise ampleness to ampleness

This is for universally closed and qc separated charted schemes --
intended for use on probes in the portrait construction. We do **not** assume that
the whole probe splits into disjoint pieces, or admits a finite type model.
We make a high power *rich* (all sections over reduced closed subspaces
extend) on each component, by passing to models of the ample components
and using Serre vanishing at high root stages. See 'Rich', 'Root', 'Ordinary'.
Extend over the union using proper descent, then construct sections with
small nonvanishing locus, starting from arbitrary closed points.
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Amplify

open AG Space QC Filter
open Set TopologicalSpace

variable {k : Type} [Field k] [ChartDimAPI k] [ProperDescent k]
  {X : Space k} (hc : Charted X) {L : Line X}

include hc

lemma union {C : Set (Set X.Pt)} (fin : C.Finite)
    (rich : ∀ T ∈ C, IsClosed T ∧ Rich (L.pull (X.red T).ι))
    {S : Set X.Pt} (hS : IsClosed S) (cover : S ∪ ⋃₀ C = univ) :
    Extends (X.red S).ι L := by
  induction C, fin using Set.Finite.induction_on generalizing S with
  | empty =>
    rw [sUnion_empty, union_empty] at cover
    have := (hc.red_closed hS).isIso_of_reduced hc.reduced
      (range_eq_univ.mp ((range_red S).trans cover))
    exact .iso _ _
  | @insert T C _ _ ih =>
    obtain ⟨hT, ht⟩ := rich T (mem_insert ..)
    rw [sUnion_insert, ← union_assoc] at cover
    intro s
    obtain ⟨t, et⟩ : ∃ t : On L T, res inter_subset_right t = res (S := S ∩ T) inter_subset_left s :=
      ht (closed_inc hc inter_subset_right (hS.inter hT) hT) (reduced_red _) _
    obtain ⟨u, eu, -⟩ := paste hc hS hT s t (by intros; rw [et])
    obtain ⟨v, rfl⟩ := ih (fun _ h => rich _ (.inr h)) (hS.union hT) cover u
    exact ⟨v, eu⟩

lemma cut (exts : ∀ S : Set X.Pt, IsClosed S → Extends (X.red S).ι L)
    {U : Set X.Pt} (hu : AffineLocus U) {x : X.Pt} (hx : x ∈ U) (hcl : IsClosed {x}) :
    ∃ s : L.sheaf.Sec, x ∈ s.nonvanishing ∧ s.nonvanishing ⊆ U := by
  let i := (X.red {x}).ι
  have ha : IsAffine (X.red {x}).space :=
    AffineLocus.univ.mp (by
      have e : ptMap i ⁻¹' U = univ :=
        preimage_eq_univ_iff.mpr ((range_red _).subset.trans (singleton_subset_iff.mpr hx))
      rw [← e]; exact hu.preimage (hc.red_closed hcl).affine)
  obtain ⟨y, ey⟩ : x ∈ range (ptMap i) := (range_red _).symm.subset rfl
  obtain ⟨s, hs⟩ := (L.pull i).generated_iff.mp (generated_affine ha _) y
  have hC := hu.isOpen.isClosed_compl
  obtain ⟨u, e₁, e₂⟩ := paste (L := L) hc hcl hC s 0 (by
    rintro A hA ⟨z, hz⟩
    have := hA.isDomain
    obtain ⟨hz, hn⟩ := (mem_red_iff z).mp hz ⊥
    exact (hn ((singleton_subset_iff.mpr hx) hz)).elim)
  obtain ⟨t, rfl⟩ := exts _ (hcl.union hC) u
  refine ⟨t, ?_, ?_⟩
  · rw [← ey, ← mem_preimage, ← t.nonvanishing_pull L.isLine.isBundle,
      show t.pull i = s from e₁]
    exact hs
  · intro z hz
    by_contra hn
    obtain ⟨z, rfl⟩ := (range_red Uᶜ).symm.subset hn
    rw [← mem_preimage, ← t.nonvanishing_pull L.isLine.isBundle,
      show t.pull (X.red Uᶜ).ι = 0 from e₂, Sec.nonvanishing_zero] at hz
    exact hz

variable [HigherAPI] [SerreAPI] [AmpleAPI] [PerfectAmpleAPI]
  [AffineLimitLaw] [TargetLocal (k := k) Affine]

public lemma componentwise [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [PerfectRing k p]
    [QcSepScheme X] (hp : UniversallyClosed (toPt X))
    (ha : ∀ T ∈ irreducibleComponents X.Pt, Ample (L.pull (X.red T).ι)) : Ample L := by
  have := hc.noetherian
  have fin : (irreducibleComponents X.Pt).Finite :=
    NoetherianSpace.finite_irreducibleComponents
  have : ∀ᶠ n : ℕ in atTop, ∀ T ∈ irreducibleComponents X.Pt,
      IsClosed T ∧ Rich ((L.pow (p ^ n)).pull (X.red T).ι) := by
    rw [eventually_all_finite fin]
    intro T ht
    have hT := isClosed_of_mem_irreducibleComponents _ ht
    have hp' : UniversallyClosed (toPt (X.red T).space) := by
      rw [Subsingleton.elim (toPt _) ((X.red T).ι ≫ toPt X)]
      exact (hc.red_closed hT).universallyClosed.comp hp
    filter_upwards [rich_eventually p (hc.red hT.isLocallyClosed) hp' (ha T ht)] with n hn
    exact ⟨hT, hn.cls (by rw [Line.cls_pow, ← Pic.pull_cls (L := L.pow _), Line.cls_pow,
      map_zsmul, Pic.pull_cls])⟩
  obtain ⟨n, hn⟩ := this.exists
  have pos : 0 < (p : ℤ)^n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  obtain ⟨y, hy⟩ := hc.exists_ratPt isClosed_closure.isLocallyClosed
    ⟨x, subset_closure (mem_singleton x)⟩
  obtain ⟨c, hcy⟩ := Chart.cover (ratPt y)
  have hc' := AffineLocus.chart c
  obtain ⟨s, hs, hs'⟩ := cut hc
    (fun S hS => union hc fin hn hS (by rw [sUnion_irreducibleComponents, union_univ]))
    hc' hcy (hc.isClosed_ratPt y)
  have pc : L.cls.PCut s.nonvanishing := Pic.pCut_cls.mpr ⟨_, s, pos, rfl⟩
  have loc := pc.affine_of_subset hc' hs'
  exact ⟨_, s, pos, (specializes_iff_mem_closure.mpr hy).mem_open loc.isOpen hs, loc.affine⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Amplify
