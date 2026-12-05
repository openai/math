module
public import OAI.Yamabe.Cohomology.Prism
public import Mathlib.Topology.UnitInterval
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Topology.LocallyConstant.Basic

namespace OAI

/-!
# Slant product with the unit interval

We integrate the prism homotopy over "infinitesimal" intervals in the unit
interval. For the integral we use an algebraic extension of the functional
`(fun (s,t) ↦ f t - f s) ↦ f 1 - f 0` on germs along the diagonal.
-/

open unitInterval Filter Topology

noncomputable section

namespace Yamabe.Cohomology.AlexanderSpanier.TupleCochain

private def locallyZero : Submodule ℚ (I × I → ℚ) where
  carrier := { h | ∀ s, ∀ᶠ t in 𝓝 s, h (s,t) = 0 }
  zero_mem' _ := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro f g hf hg s
    exact ((hf s).and (hg s)).mono fun t ⟨h₁,h₂⟩ => by simp [h₁,h₂]
  smul_mem' := by
    intro c f hf s
    exact (hf s).mono fun t h => by simp [h]

private lemma factor {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module ℚ X] [Module ℚ Y]
    (e : X →ₗ[ℚ] Y) (f : X →ₗ[ℚ] ℚ) (h : e.ker ≤ f.ker) :
    ∃ g : Y →ₗ[ℚ] ℚ, ∀ x, g (e x) = f x := by
  obtain ⟨g, hg⟩ := ((e.ker.liftQ f h).comp
    e.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨g, fun x => ?_⟩
  have := DFunLike.congr_fun hg (e.quotKerEquivRange (e.ker.mkQ x))
  simpa using this

private lemma integral_exists :
    ∃ L : (I × I → ℚ) →ₗ[ℚ] ℚ, locallyZero ≤ L.ker ∧
      ∀ f : I → ℚ, L (fun p => f p.2 - f p.1) = f 1 - f 0 := by
  let ev (s:I) : (I → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj s
  let diff : (I → ℚ) →ₗ[ℚ] (I × I → ℚ) :=
    LinearMap.pi fun p => ev p.2 - ev p.1
  let delta : (I → ℚ) →ₗ[ℚ] ℚ := ev 1 - ev 0
  have h : (locallyZero.mkQ.comp diff).ker ≤ delta.ker := by
    intro f hf
    have hd : diff f ∈ locallyZero := (Submodule.Quotient.mk_eq_zero _).mp hf
    have hc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq _).mpr
      fun s => (hd s).mono fun t h => sub_eq_zero.mp h
    exact sub_eq_zero.mpr (hc.apply_eq_of_preconnectedSpace 1 0)
  obtain ⟨g,hg⟩ := factor _ _ h
  refine ⟨g.comp locallyZero.mkQ, ?_, hg⟩
  intro f hf
  have : locallyZero.mkQ f = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hf
  rw [LinearMap.mem_ker, LinearMap.comp_apply, this, map_zero]

private def intervalIntegral : (I × I → ℚ) →ₗ[ℚ] ℚ := integral_exists.choose

variable {X Y : Type*}

private def liftIntegral : (I × I → TupleCochain X) →ₗ[ℚ] TupleCochain X where
  toFun a := ⟨fun x l => intervalIntegral fun q => (a q).run x l⟩
  map_add' a b := by
    ext x l
    exact intervalIntegral.map_add (fun q => (a q).run x l) (fun q => (b q).run x l)
  map_smul' r a := by
    ext x l
    exact intervalIntegral.map_smul r (fun q => (a q).run x l)

private lemma L_S (a : I × I → TupleCochain X) (x) :
    liftIntegral (fun q => prepend x (a q)) = prepend x (liftIntegral a) := rfl

private lemma L_smul_one (f : I × I → ℚ) :
    liftIntegral (fun q => f q • (1 : TupleCochain X)) = intervalIntegral f • 1 := by
  ext x l
  change intervalIntegral (fun q => f q * run (1 : TupleCochain X) x l) = _
  rw [smul_run, one_run]
  split
  · simp
  · simp
    exact intervalIntegral.map_zero

private lemma L_sub (a b : I × I → TupleCochain X) :
    liftIntegral (fun q => a q - b q) = liftIntegral a - liftIntegral b := map_sub _ a b

private lemma L_d (a : I × I → TupleCochain X) :
    liftIntegral (fun q => d (a q)) = d (liftIntegral a) := by
  ext x l
  induction l generalizing x a with
  | nil =>
    rw [d_nil]
    change intervalIntegral (fun q => (d (a q)).run x []) = 0
    simp_rw [d_nil]
    exact intervalIntegral.map_zero
  | cons y l ih =>
    rw [run_cons, run_cons, ← L_S]
    simp_rw [S_d]
    rw [L_sub, L_sub, L_smul_one]
    simp only [sub_run, ih, L_S]
    rfl

private lemma L_p (a : I × I → TupleCochain X) (i : ℤ) :
    liftIntegral (fun q => p i (a q)) = p i (liftIntegral a) := by
  ext x l
  change intervalIntegral (fun q => (p i (a q)).run x l) = _
  simp_rw [p_run]
  split
  · rfl
  · exact intervalIntegral.map_zero

public section

def slant : TupleCochain (I × X) →ₗ[ℚ] TupleCochain X :=
  liftIntegral.comp (LinearMap.pi fun q : I × I => prism (Prod.mk q.1) (Prod.mk q.2))

private lemma slant_eq (a : TupleCochain (I × X)) :
    slant a = liftIntegral (fun q => prism (Prod.mk q.1) (Prod.mk q.2) a) := rfl

theorem d_slant (a : TupleCochain (I × X)) :
    d (slant a) + slant (d a) = pull (Prod.mk 1) a - pull (Prod.mk 0) a := by
  rw [slant_eq, slant_eq, ← L_d, ← map_add]
  have h : (fun q : I × I => d (prism (Prod.mk q.1) (Prod.mk q.2) a)) +
      (fun q : I × I => prism (Prod.mk q.1) (Prod.mk q.2) (d a)) =
      fun q => pull (Prod.mk q.2) a - pull (Prod.mk q.1) a := by
    funext q; exact d_prism _ _ _
  rw [h]
  ext x l
  exact integral_exists.choose_spec.2 fun s => (pull (Prod.mk s) a).run x l

theorem slant_p (i : ℤ) (a : TupleCochain (I × X)) :
    slant (p i a) = p (i-1) (slant a) := by simp [slant_eq, prism_p, L_p]

theorem pull_slant (f : X → Y) (a : TupleCochain (I × Y)) :
    pull f (slant a) = slant (pull (Prod.map id f) a) := by
  simp [slant_eq, prism_pull]
  change liftIntegral (fun q => pull f (prism (Prod.mk q.1) (Prod.mk q.2) a)) = _
  simp_rw [pull_prism]
  rfl

theorem slant_pull_snd (a : TupleCochain X) : slant (pull Prod.snd a) = 0 := by
  rw [slant_eq]
  simp_rw [prism_pull]
  change liftIntegral (fun q => prism id id a) = 0
  rw [prism_self]
  exact liftIntegral.map_zero

theorem vanish_slant_nhds [TopologicalSpace X] {a : TupleCochain (I × X)} {x : X}
    (h : ∀ t, ∃ U ∈ 𝓝 (t,x), a.vanish U) : ∃ U ∈ 𝓝 x, (slant a).vanish U := by
  have hbox (t : I) :
      ∃ V : Set I, ∃ W : Set X,
        IsOpen V ∧ t ∈ V ∧ W ∈ 𝓝 x ∧ a.vanish (V ×ˢ W) := by
    obtain ⟨U,hU,ha⟩ := h t
    rw [nhds_prod_eq] at hU
    obtain ⟨V,hV,W,hW,hsub⟩ := mem_prod_iff.mp hU
    have hsub' : interior V ×ˢ W ⊆ U :=
      (Set.prod_mono interior_subset Set.Subset.rfl).trans hsub
    exact ⟨_, _, isOpen_interior, mem_interior_iff_mem_nhds.mpr hV, hW,
      fun x hx l hl => ha x (hsub' hx) l fun y hy => hsub' (hl y hy)⟩
  choose V W hv using hbox
  obtain ⟨s,-,cover⟩ := isCompact_univ.elim_nhds_subcover V
    (fun t _ => (hv t).1.mem_nhds (hv t).2.1)
  let U := ⋂ t ∈ s, W t
  refine ⟨U, (biInter_finset_mem _).mpr (fun t _ => (hv t).2.2.1), ?_⟩
  intro y hy l hl
  rw [slant_eq]
  change intervalIntegral (fun q => (prism (Prod.mk q.1) (Prod.mk q.2) a).run y l) = 0
  refine integral_exists.choose_spec.1 ?_
  intro r
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (cover (Set.mem_univ r))
  obtain ⟨ht, hr⟩ := Set.mem_iUnion.mp ht
  refine mem_of_superset ((hv t).1.mem_nhds hr) ?_
  intro r' hr'
  have maps (r : I) (hr : r ∈ V t) : Set.MapsTo (Prod.mk r) U (V t ×ˢ W t) :=
    fun _ hy => ⟨hr, (Set.mem_iInter₂.mp hy t ht)⟩
  exact vanish_prism (maps r hr) (maps r' hr') (hv t).2.2.2 y hy l hl

end

end Yamabe.Cohomology.AlexanderSpanier.TupleCochain

end

end OAI
