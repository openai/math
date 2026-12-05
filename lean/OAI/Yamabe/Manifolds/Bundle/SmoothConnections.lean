module

public import OAI.Yamabe.Manifolds.Bundle.ConnectionFamilies
public import OAI.Yamabe.NormedInstances.Basic
import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Smooth.LinearMaps

namespace OAI

/-!
# Families of connections: basic operations

Potential coefficients in a fixed frame. Smoothness of the family,
reparametrization, affine operations, and extension of structure group.
-/

public section
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Bundle
open Set Filter Topology
open scoped Yamabe.NormedInstances

variable {X T : Type*} [TopologicalSpace X] [Space X] [TopologicalSpace T] [Space T]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {n m : ℕ∞} {s : Set X} {p : T} {x : X}

variable {P : Bundle X G}

section Coeff
variable {A B : Connection X G} {y : X}

/-- Coefficients of the potential in the local frame based at `x`.
These are also useful to characterize Sobolev regularity. -/
@[expose] noncomputable def connectionCoefficient (P : Bundle X G) (x : X) (A : Connection X G) (s : Set X) (y : X) :
    E →L[ℝ] Lie G :=
  P.potentialWithin (P.frame x) A s y ∘L ((tangentBundle X).frame x y).toContinuousLinearMap

theorem connectionCoefficient_congr (h : A y = B y) :
    P.connectionCoefficient x A s y = P.connectionCoefficient x B s y := by
  unfold connectionCoefficient
  rw [potentialWithin_congr_right h]

theorem connectionCoefficient_sub_connectionCoefficient :
    P.connectionCoefficient x A s y - P.connectionCoefficient x B s y =
      (((tangentBundle X).hom P.ad).frame x y).symm (A y - B y) := by
  unfold connectionCoefficient
  rw [← ContinuousLinearMap.sub_comp, potentialWithin_sub_potentialWithin, map_inv]
  rfl

theorem connectionCoefficient_add :
    P.connectionCoefficient x (A + B) s y =
      P.connectionCoefficient x A s y + (((tangentBundle X).hom P.ad).frame x y).symm (B y) := by
  rw [← sub_eq_iff_eq_add', connectionCoefficient_sub_connectionCoefficient, Pi.add_apply, add_sub_cancel_left]

theorem smoothConnectionWithin_iff_connectionCoefficient :
    P.SmoothConnectionWithin n A s x ↔ SmoothWithin n (P.connectionCoefficient x A s) s x :=
  Iff.rfl

end Coeff

variable {A B : T → Connection X G}

theorem connectionFamilyWithin_iff_connectionCoefficient :
    P.ConnectionFamilyWithin n A s p x ↔
      SmoothWithin n (fun z => P.connectionCoefficient x (A z.1) s z.2) (Prod.snd ⁻¹' s) (p,x) :=
  Iff.rfl

theorem ConnectionFamilyWithin.coeff (h : P.ConnectionFamilyWithin n A s p x) :
    SmoothWithin n (fun z => P.connectionCoefficient x (A z.1) s z.2) (Prod.snd ⁻¹' s) (p,x) :=
  connectionFamilyWithin_iff_connectionCoefficient.mp h

theorem ConnectionFamilyWithin.of_le (h : P.ConnectionFamilyWithin n A s p x) (hm : m ≤ n) :
    P.ConnectionFamilyWithin m A s p x :=
  connectionFamilyWithin_iff_connectionCoefficient.mpr <| h.coeff.of_le hm

theorem ConnectionFamilyWithin.congr_of_eventuallyEq (h : P.ConnectionFamilyWithin n A s p x)
    (hx : x ∈ s)
    (he : ∀ᶠ z in 𝓝[Prod.snd ⁻¹' s] (p,x), B z.1 z.2 = A z.1 z.2) :
    P.ConnectionFamilyWithin n B s p x := by
  refine connectionFamilyWithin_iff_connectionCoefficient.mpr (h.coeff.congr_of_eventuallyEq_of_mem ?_ hx)
  filter_upwards [he] with z hz
  exact connectionCoefficient_congr hz

/-- A slice of a smooth family is smooth. -/
theorem ConnectionFamilyWithin.smoothConnectionWithin (h : P.ConnectionFamilyWithin n A s p x) :
    P.SmoothConnectionWithin n (A p) s x :=
  smoothConnectionWithin_iff_connectionCoefficient.mpr <|
    h.coeff.comp (f := Prod.mk p) (smoothWithin_const.prodMk smoothWithin_id) (fun _ h => h)

theorem SmoothConnectionWithin.connectionFamilyWithin {a : Connection X G}
    (h : P.SmoothConnectionWithin n a s x) :
    P.ConnectionFamilyWithin n (fun _ => a) s p x :=
  connectionFamilyWithin_iff_connectionCoefficient.mpr <|
    (smoothConnectionWithin_iff_connectionCoefficient.mp h).comp_of_eq smoothWithin_id.snd (fun _ h => h) rfl

theorem ConnectionFamilyWithin.const {a : Connection X G} (h : P.SmoothConnectionWithin n a s x) :
    P.ConnectionFamilyWithin n (fun _ => a) s p x :=
  h.connectionFamilyWithin

/-- Reparametrization. -/
theorem ConnectionFamilyWithin.comp {U : Type*} [TopologicalSpace U] [Space U] {f : U → T} {q : U}
    (h : P.ConnectionFamilyWithin n A s (f q) x) (hf : SmoothAt n f q) :
    P.ConnectionFamilyWithin n (fun t => A (f t)) s q x :=
  connectionFamilyWithin_iff_connectionCoefficient.mpr <|
    h.coeff.comp (f := fun z : U × X => (f z.1, z.2)) (x := (q,x))
      ((SmoothWithin.comp_of_eq hf smoothWithin_id.fst (fun _ _ => trivial) rfl).prodMk smoothWithin_id.snd) (fun _ h => h)

theorem connectionFamilyWithin_one_iff :
    (1 : Bundle X G).ConnectionFamilyWithin n A s p x ↔
      (((tangentBundle X).hom 1).pull Prod.snd).SmoothSectionWithin n (fun z => A z.1 z.2) (Prod.snd ⁻¹' s) (p,x) := by
  unfold ConnectionFamilyWithin
  have h : (1 : Bundle X G).frame x = 1 := rfl
  simp only [h, one_potentialWithin_one]

theorem ConnectionFamilyWithin.sub (h : P.ConnectionFamilyWithin n A s p x)
    (h' : P.ConnectionFamilyWithin n B s p x) :
    (((tangentBundle X).hom P.ad).pull Prod.snd).SmoothSectionWithin n (fun z => A z.1 z.2 - B z.1 z.2)
      (Prod.snd ⁻¹' s) (p,x) := by
  unfold SmoothSectionWithin
  refine (h.coeff.sub h'.coeff).congr_of_insert fun _ _ => ?_
  symm
  exact connectionCoefficient_sub_connectionCoefficient

theorem ConnectionFamilyWithin.add (h : P.ConnectionFamilyWithin n A s p x)
    (h' : (((tangentBundle X).hom P.ad).pull Prod.snd).SmoothSectionWithin n
      (fun z => B z.1 z.2) (Prod.snd ⁻¹' s) (p,x)) :
    P.ConnectionFamilyWithin n (fun t => A t + B t) s p x := by
  unfold SmoothSectionWithin at h'
  exact connectionFamilyWithin_iff_connectionCoefficient.mpr <|
    (h.coeff.add h').congr_of_insert fun _ _ => connectionCoefficient_add

theorem ConnectionFamilyWithin.of_sub (h : P.ConnectionFamilyWithin n A s p x)
    (h' : (((tangentBundle X).hom P.ad).pull Prod.snd).SmoothSectionWithin n
      (fun z => B z.1 z.2 - A z.1 z.2) (Prod.snd ⁻¹' s) (p,x)) :
    P.ConnectionFamilyWithin n B s p x := by
  simpa only [add_sub_cancel] using h.add (B := fun t => B t - A t) h'

variable [RegularModel X 1]

theorem tendsto_snd_famW {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    {s : Set X} (p : T) {x : X} :
    Tendsto Prod.snd (𝓝[Prod.snd ⁻¹' s] (p,x)) (𝓝[s] x) :=
  continuous_snd.continuousAt.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h)

theorem ConnectionFamilyWithin.mono_of_mem_nhdsWithin (h : P.ConnectionFamilyWithin n A s p x)
    {r : Set X} (hx : x ∈ r) (hr : UniqueDiffOnLeaves r) (hs : UniqueDiffOnLeaves s) (hrs : s ∈ 𝓝[r] x)
    (hP : P.RegularWithin 1 s x) :
    P.ConnectionFamilyWithin n A r p x := by
  refine connectionFamilyWithin_iff_connectionCoefficient.mpr ?_
  refine (h.coeff.mono_of_mem_nhdsWithin (tendsto_snd_famW p hrs))
    |>.congr_of_eventuallyEq_of_mem ?_ hx
  have he : ∀ᶠ y in 𝓝[r] x, P.SmoothFrameWithin 1 (P.frame x) s y :=
    hP.eventually_frame.filter_mono (nhdsWithin_le_of_mem hrs)
  have hm : ∀ᶠ y in 𝓝[r] x, s ∈ 𝓝[r] y :=
    eventually_eventually_nhdsWithin.mpr hrs
  filter_upwards [eventually_mem_nhdsWithin,
      (tendsto_snd_famW p).eventually he, (tendsto_snd_famW p).eventually hm] with z hz hg hm
  unfold connectionCoefficient
  rw [potentialWithin_mono_of_mem_nhdsWithin (show z.2 ∈ r from hz) hr hs hm hg]

theorem ConnectionFamilyWithin.mono (h : P.ConnectionFamilyWithin n A s p x)
    {r : Set X} (hx : x ∈ r) (hr : UniqueDiffOnLeaves r) (hs : UniqueDiffOnLeaves s) (hrs : r ⊆ s)
    (hP : P.RegularWithin 1 s x) :
    P.ConnectionFamilyWithin n A r p x :=
  h.mono_of_mem_nhdsWithin hx hr hs
    (mem_of_superset self_mem_nhdsWithin hrs) hP

/-! ### Change of structure group -/

variable {H : Type*} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]

/-- Change of group acts linearly on the coefficients, locally. -/
theorem connectionCoefficient_push (ρ : G →G H) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 1 s x) :
    ∀ᶠ y in 𝓝[s] x, ∀ a,
      (P.push ρ).connectionCoefficient x (Connection.push ρ a) s y =
        ρ.dLie ∘L P.connectionCoefficient x a s y := by
  filter_upwards [eventually_mem_nhdsWithin, hP.eventually_frame] with y hy hg a
  unfold connectionCoefficient
  have : (P.push ρ).frame x = ρ ∘ P.frame x := rfl
  rw [this, potentialWithin_push ρ hy hs hg]
  rfl

theorem ConnectionFamilyWithin.push (h : P.ConnectionFamilyWithin n A s p x) (ρ : G →G H)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) :
    (P.push ρ).ConnectionFamilyWithin n (fun t => Connection.push ρ (A t)) s p x := by
  refine connectionFamilyWithin_iff_connectionCoefficient.mpr ?_
  refine ((smoothWithin_const (y := ρ.dLie)).clm_comp h.coeff)
    |>.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [(tendsto_snd_famW p).eventually (connectionCoefficient_push ρ hs hP)] with z hz using hz _

theorem ConnectionFamilyWithin.ad (h : P.ConnectionFamilyWithin n A s p x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) :
    P.ad.ConnectionFamilyWithin n (fun t => Connection.ad G (A t)) s p x :=
  h.push (Lie.Ad G) hx hs hP

theorem ConnectionFamilyWithin.of_push₂
    {J : Type*} [Group J] [TopologicalSpace J] [Space J] [LieGroup J]
    (ρ : G →G H) (σ : G →G J) (l : Lie H × Lie J →L[ℝ] Lie G)
    (hl : ∀ v, l (ρ.dLie v, σ.dLie v) = v)
    (h₁ : (P.push ρ).ConnectionFamilyWithin n (fun t => Connection.push ρ (A t)) s p x)
    (h₂ : (P.push σ).ConnectionFamilyWithin n (fun t => Connection.push σ (A t)) s p x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) :
    P.ConnectionFamilyWithin n A s p x := by
  refine connectionFamilyWithin_iff_connectionCoefficient.mpr ?_
  refine ((smoothWithin_const (y := l)).clm_comp (h₁.coeff.clm_prod h₂.coeff))
    |>.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [(tendsto_snd_famW p).eventually (connectionCoefficient_push ρ hs hP),
      (tendsto_snd_famW p).eventually (connectionCoefficient_push σ hs hP)] with z h₁ h₂
  rw [h₁, h₂]
  apply ContinuousLinearMap.ext
  exact fun _ => (hl _).symm

theorem ConnectionFamilyWithin.of_push (ρ : G →G H) (l : Lie H →L[ℝ] Lie G)
    (hl : ∀ v, l (ρ.dLie v) = v)
    (h : (P.push ρ).ConnectionFamilyWithin n (fun t => Connection.push ρ (A t)) s p x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) :
    P.ConnectionFamilyWithin n A s p x :=
  ConnectionFamilyWithin.of_push₂ ρ ρ (l ∘L ContinuousLinearMap.fst ℝ _ _) hl h h hx hs hP

/-! ### Gauge change in coefficients

The corresponding family regularity results are in the Gauge module.
-/

variable {Q : Bundle X G}

/-- Coefficient formula for gauge transformations. -/
theorem connectionCoefficient_gaugeWithin {y : X} (hy : y ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 1 s y) (hQ : Q.RegularWithin 1 s y)
    (hPf : P.SmoothFrameWithin 1 (P.frame x) s y) (hQf : Q.SmoothFrameWithin 1 (Q.frame x) s y)
    {u : X → G} (hu : P.SmoothBundleMapWithin Q 1 u s y) (A : Connection X G) :
    let g := (Q.frame x)⁻¹ * u * P.frame x
    Q.connectionCoefficient x (P.gaugeWithin Q u A s) s y =
      (Lie.Ad G (g y)).toContinuousLinearMap ∘L P.connectionCoefficient x A s y +
      Lie.logDerivativeWithin g⁻¹ s y ∘L ((tangentBundle X).frame x y).toContinuousLinearMap := by
  dsimp only
  unfold connectionCoefficient
  have h : Q.SmoothFrameWithin 1 (u * P.frame x) s y := hu.act hPf
  rw [potentialWithin_change hy hs hQ h hQf, one_gaugeWithin,
    potentialWithin_gaugeWithin hy hs hP hQ hu hPf, ← mul_assoc, ContinuousLinearMap.add_comp]
  rfl

end Yamabe.Manifolds.Bundle

end

end OAI
