module

public import OAI.Yamabe.Manifolds.Bundle.LocalFrames
public import OAI.Yamabe.Manifolds.Lie.Structure
public import OAI.Yamabe.Manifolds.SmoothBumps
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Lie.Exponential
import OAI.Yamabe.Manifolds.Smooth.Operations

namespace OAI

/-!
Implementation of principal bundle rigidity by patch upgrades.
-/

open Set Filter Topology

namespace Yamabe.Manifolds.Bundle.LocalRigidity

/-- On a compactum K, suppose that for each point one can locally
add goodness to any admissible candidate (preserving its goodness locus).
Then get a solution over K. Points where goodness already holds at the
starting candidate can be skipped (assuming localness there). -/
private theorem patch {X M : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K)
    (Admissible : M → Prop) (Regular : M → X → Prop)
    {v : M} (hv : Admissible v)
    (hstep : ∀ x ∈ K,
      (∀ᶠ y in 𝓝 x, Regular v y) ∨
      (∃ D ∈ 𝓝 x, ∀ u, Admissible u → ∃ w, Admissible w ∧ ∀ y, Regular u y ∨ y ∈ D → Regular w y)) :
    ∃ u, Admissible u ∧ ∀ x ∈ K, Regular u x := by
  have h : ∀ u, Admissible u → (∀ y, Regular v y → Regular u y) →
      ∃ w, Admissible w ∧ ∀ y, Regular u y ∨ y ∈ K → Regular w y := by
    refine hK.induction_on ?_ ?_ ?_ ?_
    · exact fun u hu _ => ⟨u, hu, fun _ hy => hy.elim id False.elim⟩
    · intro D E hsub hE u hu hvu
      obtain ⟨w, hw, he⟩ := hE u hu hvu
      exact ⟨w, hw, fun y hy => he y (hy.imp_right fun h => hsub h)⟩
    · intro D E hD hE u hu hvu
      obtain ⟨w, hw, hd⟩ := hD u hu hvu
      obtain ⟨z, hz, he⟩ := hE w hw (fun y hy => hd y (.inl (hvu y hy)))
      refine ⟨z, hz, fun y hy => he y ?_⟩
      exact ((or_assoc.mpr (show Regular u y ∨ y ∈ D ∨ y ∈ E from hy)).imp_left (hd y))
    · intro x hx
      rcases hstep x hx with h | ⟨D, hD, h⟩
      · exact ⟨{y | Regular v y}, nhdsWithin_le_nhds h,
          fun u hu hvu => ⟨u, hu, fun y hy => hy.elim id (hvu y)⟩⟩
      · exact ⟨D, nhdsWithin_le_nhds hD, fun u hu _ => h u hu⟩
  obtain ⟨w, hw, he⟩ := h v hv (fun _ => id)
  exact ⟨w, hw, fun y hy => he y (.inr hy)⟩

section Mixing

variable {G H : Type*}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [Group H] [TopologicalSpace H] [Space H] [LieGroup H]

private theorem map_log_near (ρ : G →G H) :
    ∀ᶠ g in 𝓝 1, ρ.dLie (Lie.log G g) = Lie.log H (ρ g) := by
  have hd : Tendsto (fun g => ρ.dLie (Lie.log G g)) (𝓝 1) (𝓝 0) := by
    have hc : ContinuousAt (fun g => ρ.dLie (Lie.log G g)) 1 :=
      ρ.dLie.continuous.continuousAt.comp (Lie.smoothAt_log G).continuousAt
    simpa [ContinuousAt] using hc
  filter_upwards [hd.eventually (Lie.log_exp_ee H), Lie.exp_log_ee G] with g hg hg'
  rw [← ρ.map_exp, hg'] at hg
  exact hg.symm

/-- Total endpoint-preserving interpolation to 1. Smoothness only
needed at inputs (r, 1). The global kernel and endpoint properties make
it usable to correct an existing partial stabilization, even though it
may be wild away from the slice. -/
private theorem mixing (ρ : G →G H) :
    ∃ m : ℝ × G → G,
      (∀ r, SmoothAt ⊤ m (r, 1)) ∧
      (∀ r, m (r, 1) = 1) ∧
      (∀ g, m (0, g) = g) ∧
      (∀ g, m (1, g) = 1) ∧
      (∀ r g, ρ g = 1 → ρ (m (r, g)) = 1) := by
  classical
  let ok (g : G) := Lie.exp G (Lie.log G g) = g ∧
    ρ.dLie (Lie.log G g) = Lie.log H (ρ g)
  let f (p : ℝ × G) := Lie.exp G ((1 - p.1) • Lie.log G p.2)
  let m (p : ℝ × G) := if ok p.2 then f p else if p.1 = 1 then 1 else p.2
  have hok : ∀ᶠ g in 𝓝 1, ok g := (Lie.exp_log_ee G).and (map_log_near ρ)
  refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    have hf : SmoothAt ⊤ f (r, 1) :=
      (Lie.smooth_exp G).smoothAt.comp
        ((smoothAt_const.sub smoothAt_id.fst).smul ((Lie.smoothAt_log G).comp (f := Prod.snd) (x := (r, 1)) smoothAt_id.snd))
    apply hf.congr_of_eventuallyEq
    filter_upwards [((continuous_snd.tendsto (r, 1)).eventually hok)] with p hp
    exact ite_eq_left hp
  · intro r
    simp [m, hok.self_of_nhds, f]
  · intro g
    by_cases h : ok g
    · simpa [m, h, f] using h.1
    · simp [m, h]
  · intro g
    simp [m, f]
  · intro r g hg
    by_cases h : ok g
    · simp [m, h, f, ρ.map_exp, h.2, hg]
    · by_cases hr : r = 1 <;> simp [m, h, hr, hg]

end Mixing

variable {X T G H : Type*} [TopologicalSpace X] [Space X] [TopologicalSpace T] [Space T]
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
  {n : ℕ∞} [HasSmoothBumps n X] {K L : Set X} {ρ : G →G H} {t₀ : T}
  {B : Bundle (T × X) G} {R : Bundle X H}

public theorem stable_over_rel {v : T × X → G}
    (hK : IsCompact K)
    (hB : ∀ x ∈ K, B.RegularAt n (t₀, x))
    (hproj : B.push ρ = R.pull Prod.snd)
    (hL : IsClosed L)
    (hv : ∀ x ∈ K ∩ L, B.SmoothBundleMapAt ((B.pull (Prod.mk t₀)).pull Prod.snd) n v (t₀, x))
    (hv₀ : ∀ x, v (t₀, x) = 1)
    (hvρ : ∀ p, ρ (v p) = 1) :
    ∃ u : T × X → G,
      (∀ x ∈ K, B.SmoothBundleMapAt ((B.pull (Prod.mk t₀)).pull Prod.snd) n u (t₀, x)) ∧
      (∀ x, u (t₀, x) = 1) ∧
      (∀ p, ρ (u p) = 1) ∧
      ∀ x ∈ L, ∀ᶠ y in 𝓝 x, ∀ t, u (t, y) = v (t, y) := by
  obtain ⟨m, msm, mfix, mstart, mend, mker⟩ := mixing ρ
  let r (p : T × X) := (t₀, p.2)
  have sr : Smooth n r := smooth_const.prodMk smooth_id.snd
  let B₀ := B.pull r
  let Admissible (u : T × X → G) :=
    (∀ x, u (t₀, x) = 1) ∧
    (∀ p, ρ (u p) = 1) ∧
    ∀ x ∈ L, ∀ᶠ y in 𝓝 x, ∀ t, u (t, y) = v (t, y)
  have av : Admissible v := ⟨hv₀, hvρ, fun _ _ => .of_forall fun _ _ => rfl⟩
  let Regular (u : T × X → G) (x : X) := B.SmoothBundleMapAt B₀ n u (t₀, x)
  refine (patch hK Admissible Regular av ?_).imp (fun u hu => ⟨hu.2, hu.1⟩)
  intro x hx
  have gb := hB x hx
  have hx0 : Tendsto (Prod.mk t₀) (𝓝 x) (𝓝 (t₀, x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  by_cases hl : x ∈ L
  · have gb₀ : B₀.RegularAt n (t₀, x) := gb.pull (a := r) (y := (t₀, x)) sr.smoothAt
    have h : B.SmoothBundleMapAt B₀ n v (t₀, x) := hv x ⟨hx, hl⟩
    exact Or.inl (hx0.eventually (h.eventually gb gb₀))
  right

  -- Choose a patch and a cutoff χ.
  let f := B.frame (t₀, x)
  let U := {y | y ∉ L ∧ B.SmoothFrameAt n f (t₀, y)}
  have hu : U ∈ 𝓝 x :=
    (hL.isOpen_compl.eventually_mem hl).and (hx0.eventually gb.eventually_frame)
  obtain ⟨χ, sχ, χsupp, χx, -⟩ := HasSmoothBumps.bump (n := n) hu
  let D := {y | y ∈ U ∧ χ =ᶠ[𝓝 y] (fun _ => 1)}
  refine ⟨D, inter_mem hu χx.eventually_nhds, ?_⟩

  -- Given u, interpolate to the identity iso in these frames.
  rintro u ⟨fix, ker, rel⟩
  let g := f ∘ r
  let d p := (g p)⁻¹ * u p * f p
  let md (p : T × X) := m (χ p.2, d p)
  let w p := g p * md p * (f p)⁻¹
  have dfix (y) : d (t₀, y) = 1 := by simp [d, g, r, fix]
  have same {y} (hy : y ∉ U) : ∀ᶠ z in 𝓝 y, ∀ t, w (t, z) = u (t, z) := by
    have : y ∉ tsupport χ := fun h => hy (χsupp h)
    have hh : χ =ᶠ[𝓝 y] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp this
    exact hh.mono fun z h t => by simp [w, md, h, mstart, d, mul_assoc]

  refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro y
    simp [w, md, dfix, mfix, g, r]
  · intro p
    have hfr (q) : ρ (f q) = R.frame x q.2 :=
      congrArg (fun Z => Bundle.frame Z (t₀, x) q) hproj
    have hgrp : ρ (g p) = ρ (f p) := (hfr (r p)).trans (hfr p).symm
    have dk : ρ (d p) = 1 := by simp [d, ker, hgrp]
    have mk : ρ (md p) = 1 := mker _ _ dk
    simp [w, mk, hgrp]
  · intro y hy
    have hy' : y ∉ U := fun h => h.1 hy
    filter_upwards [same hy', rel y hy] with z e e' using fun t => (e t).trans (e' t)
  · intro y hy
    change B.SmoothBundleMapAt B₀ n w (t₀, y)
    have hy0 : Tendsto Prod.snd (𝓝 (t₀, y)) (𝓝 y) := continuous_snd.tendsto _
    by_cases hyu : y ∈ U
    · have hf := hyu.2
      have hg : B₀.SmoothFrameAt n g (t₀, y) := hf.pull (a := r) (y := (t₀, y)) sr.smoothAt
      have hm : SmoothAt n md (t₀, y) := by
        rcases hy with h | h
        · -- Wherever u is good on our patch
          have sd : SmoothAt n d (t₀, y) := SmoothBundleMapAt.coord h hg hf
          exact ((msm (χ y)).of_le le_top).comp_of_eq
            ((sχ.smoothAt.comp smoothAt_id.snd).prodMk sd) (Prod.ext rfl (dfix y))
        · -- On subpatch D, χ is locally one
          have eo : md =ᶠ[𝓝 (t₀, y)] (fun _ => 1) :=
            (hy0.eventually h.2).mono fun p ep => by simp [md, ep, mend]
          exact smoothAt_const.congr_of_eventuallyEq eo
      exact (hg.mul hm).mul_inv hf
    · have h : B.SmoothBundleMapAt B₀ n u (t₀, y) := hy.resolve_right (fun h => hyu h.1)
      exact h.congr_of_eventuallyEq ((hy0.eventually (same hyu)).mono fun p hp => hp p.1)

public theorem stable_over
    (hK : IsCompact K)
    (hB : ∀ x ∈ K, B.RegularAt n (t₀, x))
    (hproj : B.push ρ = R.pull Prod.snd) :
    ∃ u : T × X → G,
      (∀ x ∈ K, B.SmoothBundleMapAt ((B.pull (Prod.mk t₀)).pull Prod.snd) n u (t₀, x)) ∧
      (∀ x, u (t₀, x) = 1) ∧
      ∀ p, ρ (u p) = 1 := by
  obtain ⟨u, h, k, l, _⟩ := stable_over_rel (v := fun _ => 1)
    hK hB hproj isClosed_empty (fun _ h => h.2.elim)
    (fun _ => rfl) (fun _ => map_one _)
  exact ⟨u, h, k, l⟩

public theorem stable_rel {v : T × X → G}
    (hK : IsCompact K)
    (hB : ∀ x ∈ K, B.RegularAt n (t₀, x))
    (hL : IsClosed L)
    (hv : ∀ x ∈ K ∩ L, B.SmoothBundleMapAt ((B.pull (Prod.mk t₀)).pull Prod.snd) n v (t₀, x))
    (hv₀ : ∀ x, v (t₀, x) = 1) :
    ∃ u : T × X → G,
      (∀ x ∈ K, B.SmoothBundleMapAt ((B.pull (Prod.mk t₀)).pull Prod.snd) n u (t₀, x)) ∧
      (∀ x, u (t₀, x) = 1) ∧
      ∀ x ∈ L, ∀ᶠ y in 𝓝 x, ∀ t, u (t, y) = v (t, y) := by
  let π : G →G G := 1
  have hproj : B.push π = (1 : Bundle X G).pull Prod.snd := by ext; rfl
  obtain ⟨u, h, k, _, l⟩ := stable_over_rel hK hB hproj hL hv hv₀ (fun _ => rfl)
  exact ⟨u, h, k, l⟩

public theorem stable
    (hK : IsCompact K)
    (hB : ∀ x ∈ K, B.RegularAt n (t₀, x)) :
    ∃ u : T × X → G,
      (∀ x ∈ K, B.SmoothBundleMapAt ((B.pull (Prod.mk t₀)).pull Prod.snd) n u (t₀, x)) ∧
      ∀ x, u (t₀, x) = 1 := by
  obtain ⟨u, h, k, _⟩ := stable_rel (v := fun _ => 1)
    hK hB isClosed_empty (fun _ h => h.2.elim) (fun _ => rfl)
  exact ⟨u, h, k⟩

end Yamabe.Manifolds.Bundle.LocalRigidity

end OAI

namespace OAI

/-!
# Local rigidity of a family of principal bundles

 Near `{t₀}×K`, K compact, a principal bundle family
admits a stabilization: an iso to its `t₀` slice which restricts to the
identity there. For bundles projecting to a fixed bundle along a structure-group
homomorphism we obtain an iso trivial on the projection factor. The stabilization
can be arranged to agree near a relative set with prescribed data.
-/

public section

open Set Filter Topology

namespace Yamabe.Manifolds.Bundle

variable {X T G H : Type*} [TopologicalSpace X] [Space X] [TopologicalSpace T] [Space T]
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
  {n : ℕ∞} [HasSmoothBumps n X] {K L : Set X} {ρ : G →G H} {t₀ : T}
  {B : Bundle (T × X) G} {R : Bundle X H}

theorem stable_over_rel {v : T × X → G}
    (hK : IsCompact K)
    (hB : ∀ x ∈ K, B.RegularAt n (t₀, x))
    (hproj : B.push ρ = R.pull Prod.snd)
    (hL : IsClosed L)
    (hv : ∀ x ∈ K ∩ L, B.SmoothBundleMapAt ((B.pull (Prod.mk t₀)).pull Prod.snd) n v (t₀, x))
    (hv₀ : ∀ x, v (t₀, x) = 1)
    (hvρ : ∀ p, ρ (v p) = 1) :
    ∃ u : T × X → G,
      (∀ x ∈ K, B.SmoothBundleMapAt ((B.pull (Prod.mk t₀)).pull Prod.snd) n u (t₀, x)) ∧
      (∀ x, u (t₀, x) = 1) ∧
      (∀ p, ρ (u p) = 1) ∧
      ∀ x ∈ L, ∀ᶠ y in 𝓝 x, ∀ t, u (t, y) = v (t, y) :=
  LocalRigidity.stable_over_rel hK hB hproj hL hv hv₀ hvρ

theorem stable_over
    (hK : IsCompact K)
    (hB : ∀ x ∈ K, B.RegularAt n (t₀, x))
    (hproj : B.push ρ = R.pull Prod.snd) :
    ∃ u : T × X → G,
      (∀ x ∈ K, B.SmoothBundleMapAt ((B.pull (Prod.mk t₀)).pull Prod.snd) n u (t₀, x)) ∧
      (∀ x, u (t₀, x) = 1) ∧
      ∀ p, ρ (u p) = 1 :=
  LocalRigidity.stable_over hK hB hproj

theorem stable_rel {v : T × X → G}
    (hK : IsCompact K)
    (hB : ∀ x ∈ K, B.RegularAt n (t₀, x))
    (hL : IsClosed L)
    (hv : ∀ x ∈ K ∩ L, B.SmoothBundleMapAt ((B.pull (Prod.mk t₀)).pull Prod.snd) n v (t₀, x))
    (hv₀ : ∀ x, v (t₀, x) = 1) :
    ∃ u : T × X → G,
      (∀ x ∈ K, B.SmoothBundleMapAt ((B.pull (Prod.mk t₀)).pull Prod.snd) n u (t₀, x)) ∧
      (∀ x, u (t₀, x) = 1) ∧
      ∀ x ∈ L, ∀ᶠ y in 𝓝 x, ∀ t, u (t, y) = v (t, y) :=
  LocalRigidity.stable_rel hK hB hL hv hv₀

theorem stable
    (hK : IsCompact K)
    (hB : ∀ x ∈ K, B.RegularAt n (t₀, x)) :
    ∃ u : T × X → G,
      (∀ x ∈ K, B.SmoothBundleMapAt ((B.pull (Prod.mk t₀)).pull Prod.snd) n u (t₀, x)) ∧
      ∀ x, u (t₀, x) = 1 :=
  LocalRigidity.stable hK hB

end Yamabe.Manifolds.Bundle

end

end OAI
