module
public import OAI.Yamabe.Uhlenbeck.CovariantJets
import OAI.Yamabe.Uhlenbeck.RadialFlat
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative

namespace OAI

/-! Basic operations and chain rule for gauge-covariant coordinate derivatives. -/

public section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Uhlenbeck.RadialGauge

open Manifolds Set Filter Topology
open scoped ContDiff Yamabe.NormedInstances

variable
  {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {P : Bundle E4 G} {A : Connection E4 G} {s t : Set E4} {x : E4}
  {ρ : G →G (V ≃L[ℝ] V)} {v v' : E4 → V}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

open Calculus

/-! ### Locality -/

theorem RegularConnection.mono (hn : RegularConnection P A s) (ht : IsOpen t) (h : t ⊆ s) :
    RegularConnection P A t :=
  ⟨ht, hn.pb.mono h, fun _ hx =>
    (hn.conn _ (h hx)).mono hx (ud ht) (ud hn.op) h ((hn.pb _ (h hx)).of_le le_top)⟩

omit [LieGroup G] [CompleteSpace V] in
theorem SmoothSection.mono (hv : SmoothSection P ρ v s) (h : t ⊆ s) :
    SmoothSection P ρ v t :=
  fun _ hx => (hv _ (h hx)).mono h

omit [LieGroup G] [CompleteSpace V] in
theorem SmoothSection.congr (hv : SmoothSection P ρ v s) (he : EqOn v' v s) :
    SmoothSection P ρ v' s :=
  fun x hx => (hv x hx).congr_of_mem (fun _ hy => he hy) hx

section
variable (P A ρ)

theorem covariantDeriv_congr_of_eventuallyEq (he : v =ᶠ[𝓝 x] v') (a : E4) :
    covariantDeriv P A ρ a v x = covariantDeriv P A ρ a v' x := by
  have he' : v =ᶠ[𝓝[univ] x] v' := by simpa only [nhdsWithin_univ]
  unfold covariantDeriv Bundle.covariantDerivative
  rw [Bundle.covariantDerivativeWithin_congr (mem_univ _) rfl he']

theorem covariantDeriv_congr (hs : IsOpen s) (he : EqOn v v' s) (hx : x ∈ s) (a : E4) :
    covariantDeriv P A ρ a v x = covariantDeriv P A ρ a v' x :=
  covariantDeriv_congr_of_eventuallyEq P A ρ ((hs.eventually_mem hx).mono fun _ hy => he hy) a

theorem covariantJet_congr (hs : IsOpen s) (he : EqOn v v' s)
    (hx : x ∈ s) (w : List (Fin 4)) :
    covariantJet P A ρ w v x = covariantJet P A ρ w v' x := by
  induction w generalizing x with
  | nil => exact he hx
  | cons i w ih =>
    rw [covariantJet_cons, covariantJet_cons]
    exact covariantDeriv_congr P A ρ hs (fun {_} => ih) hx _

/-! ### Linearity in direction -/

theorem covariantDeriv_zero_left (v : E4 → V) (x : E4) :
    covariantDeriv P A ρ 0 v x = 0 := by
  unfold covariantDeriv
  rw [map_zero]

theorem covariantDeriv_add_left (a b : E4) (v : E4 → V) (x : E4) :
    covariantDeriv P A ρ (a + b) v x = covariantDeriv P A ρ a v x + covariantDeriv P A ρ b v x := by
  unfold covariantDeriv
  rw [map_add]

theorem covariantDeriv_sub_left (a b : E4) (v : E4 → V) (x : E4) :
    covariantDeriv P A ρ (a - b) v x = covariantDeriv P A ρ a v x - covariantDeriv P A ρ b v x := by
  unfold covariantDeriv
  rw [map_sub]

theorem covariantDeriv_neg_left (a : E4) (v : E4 → V) (x : E4) :
    covariantDeriv P A ρ (-a) v x = - covariantDeriv P A ρ a v x := by
  unfold covariantDeriv
  rw [map_neg]

theorem covariantDeriv_smul_left (r : ℝ) (a : E4) (v : E4 → V) (x : E4) :
    covariantDeriv P A ρ (r • a) v x = r • covariantDeriv P A ρ a v x := by
  unfold covariantDeriv
  rw [map_smul]

theorem covariantDeriv_sum_left {ι : Type} (S : Finset ι) (a : ι → E4) (v : E4 → V) (x : E4) :
    covariantDeriv P A ρ (∑ i ∈ S, a i) v x = ∑ i ∈ S, covariantDeriv P A ρ (a i) v x := by
  unfold covariantDeriv
  rw [map_sum]

theorem covariantDeriv_eq_sum (a : E4) (v : E4 → V) (x : E4) :
    covariantDeriv P A ρ a v x = ∑ j, a j • dv P A ρ j v x := by
  unfold dv covariantDeriv
  simp_rw [← map_smul, ← map_sum, E4.sum_smul_basis]

end

/-! ### In frames -/

section
variable {g : E4 → G}

theorem RegularConnection.pot_smooth (hn : RegularConnection P A s) (hg : P.SmoothFrameOn ⊤ g s) :
    ContDiffOn ℝ ∞ (P.potential g A) s := by
  apply SmoothOn.contDiffOn
  intro y hy
  have h := (smoothConnectionWithin_univ hn hy).potentialWithin (mem_univ _) univ_ud
    ((bundle_regularWithin_univ hn hy).of_le le_top) ((frame_smoothWithin_univ hn.op hg hy).of_le le_top)
  rw [tb] at h
  exact h.mono (subset_univ _)

omit [CompleteSpace V] in
theorem SmoothSection.framed_smooth (hv : SmoothSection P ρ v s) (_hn : RegularConnection P A s)
    (hg : P.SmoothFrameOn ⊤ g s) :
    ContDiffOn ℝ ∞ (fun x => ρ ((g x)⁻¹) (v x)) s := by
  simp only [map_inv]
  exact SmoothOn.contDiffOn (Bundle.SmoothSectionOn.coord hv (hg.push ρ))

theorem covariantDeriv_framed (hn : RegularConnection P A s) (hv : SmoothSection P ρ v s)
    (hg : P.SmoothFrameOn ⊤ g s) (hx : x ∈ s) (a : E4) :
    ρ ((g x)⁻¹) (covariantDeriv P A ρ a v x) =
      fderiv ℝ (fun y => ρ ((g y)⁻¹) (v y)) x a
      + ρ.dLie (P.potential g A x a) (ρ ((g x)⁻¹) (v x)) := by
  have hu : (P.push ρ).SmoothSectionWithin 1 v univ x :=
    ((hv x hx).of_le le_top).smoothSectionAt (hn.op.mem_nhds hx)
  have hf : P.SmoothFrameWithin 1 g univ x := (frame_smoothWithin_univ hn.op hg hx).of_le le_top
  have h := Bundle.covariantDerivativeWithin_potentialWithin (A := Connection.push ρ A) (g := ρ ∘ g)
    (mem_univ x) univ_ud ((hn.pb.push ρ).self hx) (hf.push ρ) hu
  rw [Bundle.one_covariantDerivativeWithin, diffWithin_selfModel, fderivWithin_univ,
    Bundle.potentialWithin_push ρ (mem_univ x) univ_ud hf] at h
  simp only [map_inv]
  exact DFunLike.congr_fun h.symm a

end

theorem RegularConnection.normal_frame (hn : RegularConnection P A s) (hx : x ∈ s) :
    ∃ t ⊆ s, IsOpen t ∧ x ∈ t ∧
      ∃ g, P.SmoothFrameOn ⊤ g t ∧ g x = 1 ∧ P.potential g A x = 0 := by
  obtain ⟨g, hg, hxg, ha⟩ := P.normal_frame ⊤ (mem_univ x) univ_ud (hn.pb.self hx) A
  obtain ⟨u, hu, hgu⟩ := Bundle.SmoothFrameAt.exists_smoothFrameOn hg (bundle_regularWithin_univ hn hx)
  obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.mp (inter_mem (hn.op.mem_nhds hx) hu)
  exact ⟨t, hts.trans inter_subset_left, ht, hxt, g,
    hgu.mono (hts.trans inter_subset_right), hxg, ha⟩

/-! ### Smoothness -/

theorem SmoothSection.covariantDeriv_field_sec (hv : SmoothSection P ρ v s)
    (hn : RegularConnection P A s)
    {X : E4 → E4} (hX : ContDiffOn ℝ ∞ X s) :
    SmoothSection P ρ (fun x => covariantDeriv P A ρ (X x) v x) s := by
  intro x hx
  obtain ⟨t, hts, ht, hxt, g, hg, _⟩ := hn.normal_frame hx
  have hnt := hn.mono ht hts
  have hvt := hv.mono hts
  have hXt := hX.mono hts
  have ha := hnt.pot_smooth hg
  have hw := hvt.framed_smooth hnt hg
  have hR : ContDiff ℝ ∞ (fun ξ => (ρ.dLie ξ : V →L[ℝ] V)) := ρ.dLie.contDiff
  apply vw_of_frame ht hg hxt
  exact (((hw.fderiv_of_isOpen ht (by simp)).clm_apply hXt).add
    ((hR.comp_contDiffOn (ha.clm_apply hXt)).clm_apply hw)).congr
    (fun _ hy => covariantDeriv_framed hnt hvt hg hy _)

theorem SmoothSection.covariantDeriv_sec (hv : SmoothSection P ρ v s)
    (hn : RegularConnection P A s) (a : E4) :
    SmoothSection P ρ (covariantDeriv P A ρ a v) s :=
  hv.covariantDeriv_field_sec hn (X := fun _ => a) contDiffOn_const

theorem SmoothSection.dv_sec (hv : SmoothSection P ρ v s) (hn : RegularConnection P A s)
    (i : Fin 4) :
    SmoothSection P ρ (dv P A ρ i v) s :=
  hv.covariantDeriv_sec hn (E4.basis i)

theorem SmoothSection.covariantJet_sec (hv : SmoothSection P ρ v s)
    (hn : RegularConnection P A s) (w : List (Fin 4)) :
    SmoothSection P ρ (covariantJet P A ρ w v) s := by
  induction w with
  | nil => exact hv
  | cons i _ ih => exact ih.dv_sec hn i

/-! ### Equivariant maps -/

omit [LieGroup G] [CompleteSpace V] [CompleteSpace W] in
theorem fderiv_equiv (hs : IsOpen s) (ρ : G →G (V ≃L[ℝ] V))
    (σ : G →G (W ≃L[ℝ] W)) (F : E4 × V → W)
    (hm : ∀ x ∈ s, ∀ u, ContDiffAt ℝ ∞ F (x, u))
    (he : ∀ x ∈ s, ∀ g u, F (x, ρ g u) = σ g (F (x, u)))
    (hx : x ∈ s) (g : G) (u : V) (a : E4) (w : V) :
    fderiv ℝ F (x, ρ g u) (a, ρ g w) = σ g (fderiv ℝ F (x, u) (a, w)) := by
  let R : E4 × V →L[ℝ] E4 × V := .prodMap (.id ℝ E4) (ρ g).toContinuousLinearMap
  have d (b : V) := ((hm x hx b).differentiableAt (by simp)).hasFDerivAt
  have e : F ∘ R =ᶠ[𝓝 (x, u)] (σ g) ∘ F := by
    filter_upwards [continuousAt_fst (hs.mem_nhds hx)] with y hy
    exact he y.1 hy g y.2
  have h := HasFDerivAt.unique ((d (ρ g u)).comp (x, u) R.hasFDerivAt)
    (((σ g).hasFDerivAt.comp (x, u) (d u)).congr_of_eventuallyEq e)
  exact DFunLike.congr_fun h (a, w)

omit [LieGroup G] [CompleteSpace V] [CompleteSpace W] in
theorem SmoothSection.comp (hv : SmoothSection P ρ v s) (hs : IsOpen s)
    (σ : G →G (W ≃L[ℝ] W)) (F : E4 × V → W)
    (hm : ∀ x ∈ s, ∀ u, ContDiffAt ℝ ∞ F (x, u))
    (he : ∀ x ∈ s, ∀ g u, F (x, ρ g u) = σ g (F (x, u))) :
    SmoothSection P σ (fun x => F (x, v x)) s := by
  have hF : SmoothOn ⊤ F (s ×ˢ univ) :=
    (smoothOn_iff_contDiffOn (hs.prod isOpen_univ)).mpr
      (fun y hy => (hm y.1 hy.1 y.2).contDiffWithinAt)
  refine sec_iff.mpr fun x hx => ?_
  have hu := smoothWithin_id.prodMk (sec_iff.mp hv x hx)
  exact ((hF _ ⟨hx, trivial⟩).comp hu (fun _ hy => ⟨hy, trivial⟩)).congr_of_mem
    (fun y hy => (he y hy _ _).symm) hx

theorem covariantDeriv_comp (hn : RegularConnection P A s) (hv : SmoothSection P ρ v s)
    (σ : G →G (W ≃L[ℝ] W)) (F : E4 × V → W)
    (hm : ∀ x ∈ s, ∀ u, ContDiffAt ℝ ∞ F (x, u))
    (he : ∀ x ∈ s, ∀ g u, F (x, ρ g u) = σ g (F (x, u)))
    (hx : x ∈ s) (a : E4) :
    covariantDeriv P A σ a (fun x => F (x, v x)) x =
      fderiv ℝ F (x, v x) (a, covariantDeriv P A ρ a v x) := by
  obtain ⟨t, hts, ht, hxt, g, hg, hxg, ha⟩ := hn.normal_frame hx
  have hnt := hn.mono ht hts
  have hvt := hv.mono hts
  have hFt := (hv.comp hn.op σ F hm he).mono hts
  have dv := covariantDeriv_framed hnt hvt hg hxt a
  have dFv := covariantDeriv_framed hnt hFt hg hxt a
  rw [ha, zero_apply, map_zero, zero_apply, add_zero, hxg, inv_one, map_one] at dv dFv
  let u (y : E4) := ρ ((g y)⁻¹) (v y)
  have hu : u x = v x := by dsimp [u]; rw [hxg, inv_one, map_one]; rfl
  have du : HasFDerivAt u (fderiv ℝ u x) x :=
    (((hvt.framed_smooth hnt hg).contDiffAt
      (ht.mem_nhds hxt)).differentiableAt (by simp)).hasFDerivAt
  have e : (fun y => σ ((g y)⁻¹) (F (y, v y))) =ᶠ[𝓝 x] F ∘ fun y => (y, u y) :=
    (hn.op.eventually_mem hx).mono fun y hy => (he y hy _ _).symm
  have dF := ((hm x hx (u x)).differentiableAt (by simp)).hasFDerivAt
  have d := (dF.comp x ((hasFDerivAt_id x).prodMk du)).congr_of_eventuallyEq e
  change covariantDeriv P A ρ a v x = fderiv ℝ u x a at dv
  refine dFv.trans ?_
  rw [dv, d.fderiv]
  change fderiv ℝ F (x, u x) (a, fderiv ℝ u x a) = _
  rw [hu]

omit [LieGroup G] [CompleteSpace V] [CompleteSpace W] in
theorem SmoothSection.linear (hv : SmoothSection P ρ v s)
    (σ : G →G (W ≃L[ℝ] W)) (L : V →L[ℝ] W)
    (he : ∀ g u, L (ρ g u) = σ g (L u)) :
    SmoothSection P σ (fun x => L (v x)) s := by
  refine sec_iff.mpr fun x hx => ?_
  simp_rw [← he]
  exact smoothWithin_const.clm_apply (sec_iff.mp hv x hx)

theorem covariantDeriv_linear (hn : RegularConnection P A s) (hv : SmoothSection P ρ v s)
    (σ : G →G (W ≃L[ℝ] W)) (L : V →L[ℝ] W)
    (he : ∀ g u, L (ρ g u) = σ g (L u))
    (hx : x ∈ s) (a : E4) :
    covariantDeriv P A σ a (fun x => L (v x)) x = L (covariantDeriv P A ρ a v x) := by
  let F : E4 × V →L[ℝ] W := L.comp (.snd ..)
  refine (covariantDeriv_comp hn hv σ F (fun _ _ _ => F.contDiff.contDiffAt)
    (fun _ _ => he) hx a).trans ?_
  rw [F.hasFDerivAt.fderiv]
  rfl

theorem covariantJet_linear (hn : RegularConnection P A s) (hv : SmoothSection P ρ v s)
    (σ : G →G (W ≃L[ℝ] W)) (L : V →L[ℝ] W)
    (he : ∀ g u, L (ρ g u) = σ g (L u))
    (hx : x ∈ s) (w : List (Fin 4)) :
    covariantJet P A σ w (fun x => L (v x)) x = L (covariantJet P A ρ w v x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [covariantJet_cons, covariantJet_cons]
    unfold dv
    rw [← covariantDeriv_linear hn (hv.covariantJet_sec hn w) σ L he hx]
    exact covariantDeriv_congr _ _ _ hn.op (fun {_} => ih) hx _

end Yamabe.Uhlenbeck.RadialGauge

end

end OAI
