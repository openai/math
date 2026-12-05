module
public import OAI.Yamabe.Uhlenbeck.JetCalculus
public import OAI.Yamabe.Manifolds.SmoothGroupHom.Representation
import OAI.Yamabe.Uhlenbeck.RadialFlat
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative

namespace OAI

/-! Operations on gauge fields. -/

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
  {σ : G →G (W ≃L[ℝ] W)} {w : E4 → W}

/-! ### Changing connection and pushing forward -/

section
variable {H : Type} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
variable (P)

theorem covariantDeriv_add_conn (A B : Connection E4 G) (ρ : G →G (V ≃L[ℝ] V))
    (a : E4) (v : E4 → V) (x : E4) :
    covariantDeriv P (A + B) ρ a v x = covariantDeriv P A ρ a v x + ρ.dLie (B x a) (v x) := by
  unfold covariantDeriv Bundle.covariantDerivative
  rw [Connection.push_add, Bundle.covariantDerivativeWithin_add_conn]
  rfl

theorem covariantDeriv_push (A : Connection E4 G) (φ : G →G H) (σ : H →G (W ≃L[ℝ] W))
    (a : E4) (w : E4 → W) :
    covariantDeriv (P.push φ) (Connection.push φ A) σ a w = covariantDeriv P A (σ.comp φ) a w := by
  unfold covariantDeriv
  rw [Connection.push_comp]
  rfl

end

/-! ### Products -/

omit [LieGroup G] [CompleteSpace V] [CompleteSpace W] in
theorem SmoothSection.prodMk (hv : SmoothSection P ρ v s) (hw : SmoothSection P σ w s) :
    SmoothSection P (ρ.prodGL σ) (fun x => (v x, w x)) s :=
  Calculus.sec_iff.mpr fun y hy =>
    (Calculus.sec_iff.mp hv y hy).prodMk (Calculus.sec_iff.mp hw y hy)

section
variable {u : E4 → V × W}

omit [LieGroup G] [CompleteSpace V] [CompleteSpace W] in
theorem SmoothSection.fst (hu : SmoothSection P (ρ.prodGL σ) u s) :
    SmoothSection P ρ (fun x => (u x).1) s :=
  hu.linear ρ (.fst ℝ V W) (fun _ _ => rfl)

omit [LieGroup G] [CompleteSpace V] [CompleteSpace W] in
theorem SmoothSection.snd (hu : SmoothSection P (ρ.prodGL σ) u s) :
    SmoothSection P σ (fun x => (u x).2) s :=
  hu.linear σ (.snd ℝ V W) (fun _ _ => rfl)

theorem covariantDeriv_fst (hn : RegularConnection P A s) (hu : SmoothSection P (ρ.prodGL σ) u s)
    (hx : x ∈ s) (a : E4) :
    covariantDeriv P A ρ a (fun x => (u x).1) x = (covariantDeriv P A (ρ.prodGL σ) a u x).1 :=
  covariantDeriv_linear hn hu ρ (.fst ℝ V W) (fun _ _ => rfl) hx a

theorem covariantDeriv_snd (hn : RegularConnection P A s) (hu : SmoothSection P (ρ.prodGL σ) u s)
    (hx : x ∈ s) (a : E4) :
    covariantDeriv P A σ a (fun x => (u x).2) x = (covariantDeriv P A (ρ.prodGL σ) a u x).2 :=
  covariantDeriv_linear hn hu σ (.snd ℝ V W) (fun _ _ => rfl) hx a

end

theorem covariantDeriv_prodMk (hn : RegularConnection P A s) (hv : SmoothSection P ρ v s)
    (hw : SmoothSection P σ w s)
    (hx : x ∈ s) (a : E4) :
    covariantDeriv P A (ρ.prodGL σ) a (fun x => (v x, w x)) x =
      (covariantDeriv P A ρ a v x, covariantDeriv P A σ a w x) :=
  Prod.ext (covariantDeriv_fst hn (hv.prodMk hw) hx a).symm
    (covariantDeriv_snd hn (hv.prodMk hw) hx a).symm

/-! ### Additivity -/

omit [LieGroup G] [CompleteSpace V] in
theorem SmoothSection.zero (P : Bundle E4 G) (ρ : G →G (V ≃L[ℝ] V)) (s : Set E4) :
    SmoothSection P ρ (fun _ => 0) s := Bundle.smoothSectionOn_zero

theorem covariantDeriv_zero (P : Bundle E4 G) (A : Connection E4 G) (ρ : G →G (V ≃L[ℝ] V))
    (a : E4) (x : E4) :
    covariantDeriv P A ρ a (fun _ => 0) x = 0 := by
  unfold covariantDeriv Bundle.covariantDerivative
  rw [show (fun _ : E4 => (0 : V)) = 0 from rfl, Bundle.covariantDerivativeWithin_zero]
  rfl

omit [LieGroup G] [CompleteSpace V] in
theorem SmoothSection.neg (hv : SmoothSection P ρ v s) :
    SmoothSection P ρ (fun x => - v x) s := Bundle.SmoothSectionOn.neg hv

theorem covariantDeriv_neg (_hn : RegularConnection P A s) (_hv : SmoothSection P ρ v s)
    (_hx : x ∈ s) (a : E4) :
    covariantDeriv P A ρ a (fun x => - v x) x = - covariantDeriv P A ρ a v x := by
  unfold covariantDeriv Bundle.covariantDerivative
  rw [show (fun x => - v x) = -v from rfl, Bundle.covariantDerivativeWithin_neg (mem_univ _) Calculus.univ_ud]
  rfl

omit [LieGroup G] [CompleteSpace V] in
theorem SmoothSection.add (hv : SmoothSection P ρ v s) (hv' : SmoothSection P ρ v' s) :
    SmoothSection P ρ (fun x => v x + v' x) s := Bundle.SmoothSectionOn.add hv hv'

omit [CompleteSpace V] in
private theorem SmoothSection.at_one (hv : SmoothSection P ρ v s) (hn : RegularConnection P A s)
    (hx : x ∈ s) :
    (P.push ρ).SmoothSectionWithin 1 v univ x :=
  (Bundle.SmoothSectionOn.smoothSectionAt hv (hn.op.mem_nhds hx)).of_le le_top

theorem covariantDeriv_add (hn : RegularConnection P A s) (hv : SmoothSection P ρ v s)
    (hv' : SmoothSection P ρ v' s)
    (hx : x ∈ s) (a : E4) :
    covariantDeriv P A ρ a (fun x => v x + v' x) x = covariantDeriv P A ρ a v x + covariantDeriv P A ρ a v' x := by
  unfold covariantDeriv Bundle.covariantDerivative
  rw [show (fun x => v x + v' x) = v + v' from rfl,
    Bundle.covariantDerivativeWithin_add (mem_univ _) Calculus.univ_ud (hv.at_one hn hx) (hv'.at_one hn hx)]
  rfl

omit [LieGroup G] [CompleteSpace V] in
theorem SmoothSection.sub (hv : SmoothSection P ρ v s) (hv' : SmoothSection P ρ v' s) :
    SmoothSection P ρ (fun x => v x - v' x) s := Bundle.SmoothSectionOn.sub hv hv'

theorem covariantDeriv_sub (hn : RegularConnection P A s) (hv : SmoothSection P ρ v s)
    (hv' : SmoothSection P ρ v' s)
    (hx : x ∈ s) (a : E4) :
    covariantDeriv P A ρ a (fun x => v x - v' x) x = covariantDeriv P A ρ a v x - covariantDeriv P A ρ a v' x := by
  simp only [sub_eq_add_neg, covariantDeriv_add hn hv hv'.neg hx, covariantDeriv_neg hn hv' hx]

section
variable {ι : Type} {S : Finset ι} {f : ι → E4 → V}

omit [LieGroup G] [CompleteSpace V] in
theorem SmoothSection.sum (hf : ∀ i ∈ S, SmoothSection P ρ (f i) s) :
    SmoothSection P ρ (fun x => ∑ i ∈ S, f i x) s := Bundle.smoothSectionOn_sum hf

theorem covariantDeriv_sum (hn : RegularConnection P A s)
    (hf : ∀ i ∈ S, SmoothSection P ρ (f i) s)
    (hx : x ∈ s) (a : E4) :
    covariantDeriv P A ρ a (fun x => ∑ i ∈ S, f i x) x =
      ∑ i ∈ S, covariantDeriv P A ρ a (f i) x := by
  unfold covariantDeriv Bundle.covariantDerivative
  simp_rw [← Finset.sum_apply (g := f)]
  rw [Bundle.covariantDerivativeWithin_sum (mem_univ _) Calculus.univ_ud (fun i hi => (hf i hi).at_one hn hx),
    sum_apply]

variable [Fintype ι]

omit [LieGroup G] [CompleteSpace V] in
theorem SmoothSection.sum' (hf : ∀ i, SmoothSection P ρ (f i) s) :
    SmoothSection P ρ (fun x => ∑ i, f i x) s := SmoothSection.sum fun i _ => hf i

theorem covariantDeriv_sum' (hn : RegularConnection P A s) (hf : ∀ i, SmoothSection P ρ (f i) s)
    (hx : x ∈ s) (a : E4) :
    covariantDeriv P A ρ a (fun x => ∑ i, f i x) x =
      ∑ i, covariantDeriv P A ρ a (f i) x := covariantDeriv_sum hn (fun i _ => hf i) hx a

end

/-! ### Bilinear operations -/

section
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]

omit [LieGroup G] [CompleteSpace V] [CompleteSpace W] [CompleteSpace T] in
theorem SmoothSection.bilinear (hv : SmoothSection P ρ v s) (hw : SmoothSection P σ w s)
    (τ : G →G (T ≃L[ℝ] T)) (B : V →L[ℝ] W →L[ℝ] T)
    (he : ∀ g u z, B (ρ g u) (σ g z) = τ g (B u z)) :
    SmoothSection P τ (fun x => B (v x) (w x)) s := by
  refine Calculus.sec_iff.mpr fun y hy => ?_
  simp only [← he]
  exact ((Calculus.sec_iff.mp hv y hy).clm B).clm_apply (Calculus.sec_iff.mp hw y hy)

theorem covariantDeriv_bilinear (hn : RegularConnection P A s) (hv : SmoothSection P ρ v s)
    (hw : SmoothSection P σ w s)
    (τ : G →G (T ≃L[ℝ] T)) (B : V →L[ℝ] W →L[ℝ] T)
    (he : ∀ g u z, B (ρ g u) (σ g z) = τ g (B u z))
    (hx : x ∈ s) (a : E4) :
    covariantDeriv P A τ a (fun x => B (v x) (w x)) x =
      B (covariantDeriv P A ρ a v x) (w x) + B (v x) (covariantDeriv P A σ a w x) := by
  let p := ContinuousLinearMap.snd ℝ E4 (V × W)
  let L := B ∘L (.fst ℝ V W) ∘L p
  let R := ContinuousLinearMap.snd ℝ V W ∘L p
  refine (covariantDeriv_comp hn (hv.prodMk hw) τ (fun q => L q (R q))
    (fun _ _ _ => L.contDiff.contDiffAt.clm_apply R.contDiff.contDiffAt)
    (fun _ _ g u => he g u.1 u.2) hx a).trans ?_
  rw [(L.hasFDerivAt.clm_apply R.hasFDerivAt).fderiv, covariantDeriv_prodMk hn hv hw hx]
  exact add_comm _ _

end

section
variable {f : E4 → V →L[ℝ] W}

omit [LieGroup G] [CompleteSpace V] [CompleteSpace W] in
private theorem eval_equiv (g : G) (B : V →L[ℝ] W) (u : V) :
    (ρ.arrowGL σ) g B (ρ g u) = σ g (B u) := by
  rw [SmoothGroupHom.arrowGL_apply_apply, ContinuousLinearEquiv.symm_apply_apply]

omit [LieGroup G] [CompleteSpace V] [CompleteSpace W] in
theorem SmoothSection.clm_apply (hf : SmoothSection P (ρ.arrowGL σ) f s)
    (hv : SmoothSection P ρ v s) :
    SmoothSection P σ (fun x => f x (v x)) s :=
  hf.bilinear hv σ (.id ℝ _) eval_equiv

theorem covariantDeriv_clm_apply (hn : RegularConnection P A s)
    (hf : SmoothSection P (ρ.arrowGL σ) f s)
    (hv : SmoothSection P ρ v s) (hx : x ∈ s) (a : E4) :
    covariantDeriv P A σ a (fun x => f x (v x)) x =
      covariantDeriv P A (ρ.arrowGL σ) a f x (v x) + f x (covariantDeriv P A ρ a v x) :=
  covariantDeriv_bilinear hn hf hv σ (.id ℝ _) eval_equiv hx a

end

/-! ### Trivial representations and scalars -/

omit [LieGroup G] [CompleteSpace V] in
theorem sec_trivial_iff :
    SmoothSection P (SmoothGroupHom.trivialGL G V) v s ↔ SmoothOn ⊤ v s := Iff.rfl

omit [LieGroup G] [CompleteSpace V] in
theorem sec_trivial_iff_of_isOpen (hs : IsOpen s) :
    SmoothSection P (SmoothGroupHom.trivialGL G V) v s ↔ ContDiffOn ℝ ∞ v s :=
  sec_trivial_iff.trans (smoothOn_iff_contDiffOn hs)

theorem covariantDeriv_trivial (P : Bundle E4 G) (A : Connection E4 G) (a : E4)
    (v : E4 → V) (x : E4) :
    covariantDeriv P A (SmoothGroupHom.trivialGL G V) a v x = fderiv ℝ v x a := by
  have h : Connection.push (SmoothGroupHom.trivialGL G V) A = 0 := by
    funext y
    rw [Connection.push_apply, show SmoothGroupHom.trivialGL G V = 1 from rfl, SmoothGroupHom.dLie_one]
    rfl
  unfold covariantDeriv Bundle.covariantDerivative
  rw [h, show P.push (SmoothGroupHom.trivialGL G V) = 1 from rfl, Bundle.one_covariantDerivativeWithin_zero_conn]
  exact congrArg (fun L : E4 →L[ℝ] V => L a) (diff_selfModel ..)

omit [LieGroup G] [CompleteSpace V] in
theorem SmoothSection.smul (hv : SmoothSection P ρ v s) (hs : IsOpen s)
    {f : E4 → ℝ} (hf : ContDiffOn ℝ ∞ f s) :
    SmoothSection P ρ (fun x => f x • v x) s :=
  Bundle.SmoothSectionOn.smul ((smoothOn_iff_contDiffOn hs).mpr hf) hv

theorem covariantDeriv_smul (hn : RegularConnection P A s)
    {f : E4 → ℝ} (hf : ContDiffOn ℝ ∞ f s)
    (hv : SmoothSection P ρ v s) (hx : x ∈ s) (a : E4) :
    covariantDeriv P A ρ a (fun x => f x • v x) x =
      fderiv ℝ f x a • v x + f x • covariantDeriv P A ρ a v x := by
  rw [← covariantDeriv_trivial P A]
  exact covariantDeriv_bilinear hn ((sec_trivial_iff_of_isOpen hn.op).mpr hf) hv ρ
    (.lsmul ℝ ℝ) (fun g r u => (map_smul (ρ g) r u).symm) hx a

omit [LieGroup G] [CompleteSpace V] in
theorem SmoothSection.const_smul (hv : SmoothSection P ρ v s) (r : ℝ) :
    SmoothSection P ρ (fun x => r • v x) s := Bundle.SmoothSectionOn.const_smul hv r

theorem covariantDeriv_const_smul (hn : RegularConnection P A s) (hv : SmoothSection P ρ v s)
    (r : ℝ) (hx : x ∈ s) (a : E4) :
    covariantDeriv P A ρ a (fun x => r • v x) x = r • covariantDeriv P A ρ a v x := by
  rw [covariantDeriv_smul hn contDiffOn_const hv hx, fderiv_fun_const,
    Pi.zero_apply, zero_apply, zero_smul, zero_add]

/-! ### Metric gauge representations -/

omit [LieGroup G] [CompleteSpace V] in
theorem SmoothSection.continuousOn_norm (hv : SmoothSection P ρ v s) (he : ∀ g u, ‖ρ g u‖ = ‖u‖) :
    ContinuousOn (fun x => ‖v x‖) s := by
  intro y hy
  simpa only [he] using (Calculus.sec_iff.mp hv y hy).continuousWithinAt.norm

section
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {π' : G →G (E ≃L[ℝ] E)} {u u' : E4 → E}

omit [LieGroup G] [CompleteSpace E] in
private theorem inner_equiv (he : ∀ g z, ‖π' g z‖ = ‖z‖) (g : G) (z z' : E) :
    ⟪π' g z, π' g z'⟫ = ⟪z, z'⟫ :=
  LinearIsometry.inner_map_map (𝕜 := ℝ) ⟨(π' g).toLinearMap, he g⟩ z z'

omit [LieGroup G] [CompleteSpace E] in
theorem SmoothSection.contDiffOn_inner (hu : SmoothSection P π' u s)
    (hu' : SmoothSection P π' u' s)
    (he : ∀ g z, ‖π' g z‖ = ‖z‖) :
    ContDiffOn ℝ ∞ (fun x => ⟪u x, u' x⟫) s :=
  (sec_trivial_iff.mp
    (hu.bilinear hu' (SmoothGroupHom.trivialGL G ℝ) (innerSL ℝ) (inner_equiv he))).contDiffOn

omit [LieGroup G] [CompleteSpace E] in
theorem SmoothSection.contDiffOn_norm_sq (hu : SmoothSection P π' u s)
    (he : ∀ g z, ‖π' g z‖ = ‖z‖) :
    ContDiffOn ℝ ∞ (fun x => ‖u x‖ ^ 2) s := by
  simpa only [real_inner_self_eq_norm_sq] using hu.contDiffOn_inner hu he

theorem covariantDeriv_fderiv_inner (hn : RegularConnection P A s)
    (hu : SmoothSection P π' u s) (hu' : SmoothSection P π' u' s)
    (he : ∀ g z, ‖π' g z‖ = ‖z‖) (hx : x ∈ s) (a : E4) :
    fderiv ℝ (fun x => ⟪u x, u' x⟫) x a =
      ⟪covariantDeriv P A π' a u x, u' x⟫ + ⟪u x, covariantDeriv P A π' a u' x⟫ := by
  rw [← covariantDeriv_trivial P A]
  exact covariantDeriv_bilinear hn hu hu' (SmoothGroupHom.trivialGL G ℝ) (innerSL ℝ) (inner_equiv he) hx a

theorem covariantDeriv_fderiv_norm_sq (hn : RegularConnection P A s) (hu : SmoothSection P π' u s)
    (he : ∀ g z, ‖π' g z‖ = ‖z‖) (hx : x ∈ s) (a : E4) :
    fderiv ℝ (fun x => ‖u x‖ ^ 2) x a =
      2 * ⟪u x, covariantDeriv P A π' a u x⟫ := by
  simp only [← real_inner_self_eq_norm_sq]
  rw [covariantDeriv_fderiv_inner hn hu hu he hx, two_mul, real_inner_comm]

end

end Yamabe.Uhlenbeck.RadialGauge

end

end OAI
