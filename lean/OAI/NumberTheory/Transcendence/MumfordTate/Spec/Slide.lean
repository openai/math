module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Still
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Sliding through Hodge filtrations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
open Groups Curves H.VHS Filter Topology Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {n m : Type} [Fintype n] [Fintype m] {z : E}

/-- Vectors at the point which lift horizontally (to first order). -/
def risers (F : E → Fil (n → ℂ)) (z : E) (p : ℤ) : Submodule ℂ (n → ℂ) where
  carrier :=
    {v | ∃ s, IsSection F z p s ∧ s z = v ∧ ∀ a, fderiv ℂ s z a ∈ F z (p-1)}
  zero_mem' := ⟨fun _ => 0, ⟨analyticAt_const, .of_forall fun _ => zero_mem _⟩,
    rfl, by simp⟩
  add_mem' := by
    rintro _ _ ⟨s,hs,rfl,h⟩ ⟨t,ht,rfl,k⟩
    refine ⟨s+t, ⟨hs.hol.add ht.hol, hs.mem.mp (ht.mem.mono fun _ ht hs => add_mem hs ht)⟩,
      rfl, fun a => ?_⟩
    rw [fderiv_add hs.hol.differentiableAt ht.hol.differentiableAt]
    exact add_mem (h a) (k a)
  smul_mem' := by
    rintro c _ ⟨s,hs,rfl,h⟩
    refine ⟨c • s, ⟨hs.hol.const_smul, hs.mem.mono fun _ hs => Submodule.smul_mem _ c hs⟩, rfl, ?_⟩

    intro a
    rw [fderiv_const_smul hs.hol.differentiableAt]
    exact Submodule.smul_mem _ c (h a)


variable {F : E → Fil (n → ℂ)} {G : E → Fil (m → ℂ)}

def Slide (F : E → Fil (n → ℂ)) (z : E) : Prop :=
  ∀ p, F z p ≤ risers F z p

lemma slide_of_horizontal (h : Horizontal F z) : Slide F z := h.lift


lemma Slide.shift (h : Slide F z) (L : (n → ℂ) →ₗ[ℂ] (m → ℂ)) (w : ℤ) :
    Slide (fun y p => (F y (p+w)).map L) z := by
  rintro p _ ⟨v,hv,rfl⟩
  obtain ⟨s,hs,rfl,k⟩ := h _ hv
  refine ⟨L.toContinuousLinearMap ∘ s, ⟨(L.toContinuousLinearMap.analyticAt _).comp hs.hol,
    hs.mem.mono fun _ hs => Submodule.mem_map_of_mem hs⟩, rfl, fun a => ?_⟩
  beta_reduce
  rw [fderiv_comp _ (L.toContinuousLinearMap.differentiableAt)
      hs.hol.differentiableAt, L.toContinuousLinearMap.fderiv, sub_add_eq_add_sub]
  exact ⟨_, k a, rfl⟩


lemma Slide.bilin {l : Type} [Fintype l]
    (h : Slide F z) (h' : Slide G z) (B : (n → ℂ) →ₗ[ℂ] (m → ℂ) →ₗ[ℂ] (l → ℂ)) :
    Slide (fun y => convSub B (F y) (G y)) z := by
  intro p
  apply convSub_le
  rintro i j rfl
  refine Submodule.map₂_le.mpr fun x hx y hy => ?_
  obtain ⟨s,hs,rfl,k⟩ := h _ hx
  obtain ⟨t,ht,rfl,q⟩ := h' _ hy
  let A := (LinearMap.toContinuousLinearMap.toLinearMap.comp B).toContinuousLinearMap
  refine ⟨fun v => (A ∘ s) v (t v), ⟨(A.analyticAt_bilinear _).comp (hs.hol.prod ht.hol),
    (hs.mem.and ht.mem).mono fun v h => apply_mem_convSub B h.1 h.2⟩, rfl, fun a => ?_⟩
  beta_reduce
  rw [fderiv_clm_apply (A.differentiableAt.comp _ hs.hol.differentiableAt)
    ht.hol.differentiableAt, fderiv_comp _ A.differentiableAt hs.hol.differentiableAt, A.fderiv,
    _root_.add_apply]
  apply add_mem
  · rw [add_sub_assoc]
    exact apply_mem_convSub B hx (q a)
  · rw [← sub_add_eq_add_sub]
    exact apply_mem_convSub B (k a) hy


open Module

omit [NormedSpace ℂ E] in
private lemma rank_lsc (V : E → Submodule ℂ (n → ℂ))
    (h : ∀ x ∈ V z, ∃ s, ContinuousAt s z ∧ s z = x ∧ ∀ᶠ y in 𝓝 z, s y ∈ V y) :
    ∀ᶠ y in 𝓝 z, finrank ℂ (V z) ≤ finrank ℂ (V y) := by
  let b := finBasis ℂ (V z)
  choose s hc he hm using fun i => h _ (b i).prop
  have hli : ∀ᶠ y in 𝓝 z, LinearIndependent ℂ (fun i => s i y) :=
    (continuousAt_pi.mpr hc).eventually
      (isOpen_setOfPred_linearIndependent.mem_nhds
        (show LinearIndependent ℂ (fun i => s i z) by
          simp_rw [he]
          exact b.linearIndependent.map' (V z).subtype (V z).ker_subtype))
  filter_upwards [hli, eventually_all.mpr hm] with y hli hm
  have : LinearIndependent ℂ (fun i => (⟨_, hm i⟩ : V y)) :=
    LinearIndependent.of_comp (V y).subtype hli
  simpa using this.fintype_card_le_finrank

lemma Slide.lsc (h : Slide F z) (p : ℤ) :
    ∀ᶠ y in 𝓝 z, finrank ℂ (F z p) ≤ finrank ℂ (F y p) :=
  rank_lsc (fun y => F y p) fun _ hx => by
    obtain ⟨s,hs,rfl,-⟩ := h p hx
    exact ⟨s,hs.hol.continuousAt,rfl,hs.mem⟩

lemma Slide.horizontal (h : Slide F z) (w : ℤ)
    (hop : ∀ᶠ y in 𝓝 z, ∀ p, IsCompl (F y p) (conjSub (F y (w + 1 - p)))) :
    Horizontal F z where
  lift := h
  rank p := by
    have hm := rank_lsc (z := z) (fun y => conjSub (F y (w + 1 - p))) (by
      intro v hv
      obtain ⟨s,hs,he,-⟩ := h _ ((mem_conjSub (F z (w + 1 - p)) v).mp hv)
      refine ⟨_, hs.hol.continuousAt.star, by rw [he, star_star], ?_⟩
      simpa [mem_conjSub] using hs.mem)
    filter_upwards [hop, hm] with y hy hm
    have := Submodule.finrank_add_eq_of_isCompl (hop.self_of_nhds p)
    have := Submodule.finrank_add_eq_of_isCompl (hy p)
    omega


variable {r : ℕ} {f : MvPolynomial (Fin r) ℂ} {a : DOpen f} {V : View f a}
variable [DecidableEq n]

lemma dOpen : IsOpen (DOpen f) := isOpen_ne_fun f.continuous_eval continuous_const


lemma horizontal_of_slide {X : V.Pan n} {w B}
    (h : ∀ x γ, Still (frame X (x := x) γ) w B)
    (hs : Branchwise (fun x γ => X.F (.hod x γ)) Slide) :
    Branchwise (fun x γ => X.F (.hod x γ)) Horizontal := by
  have := (dOpen (f := f)).locallyPathConnectedSpace
  intro x γ
  obtain ⟨F,U,hU,hF,hq⟩ := hs x γ
  refine ⟨F,U,hU,hF.horizontal w ?_,hq⟩
  filter_upwards [dOpen.isOpenMap_subtype_val.image_mem_nhds (pathComponentIn_mem_nhds hU)]
  rintro _ ⟨y, ⟨q,hq'⟩, rfl⟩ p
  rw [← hq y q (Set.range_subset_iff.mpr hq')]
  exact (h y _).compl p

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
