module

public import OAI.Yamabe.Manifolds.Bundle.TransportExistence
import Mathlib.Tactic.Group

namespace OAI

public section

noncomputable section
set_option maxSynthPendingDepth 8

open Set Filter Topology
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Bundle

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

variable [RegularModel X 1]
  {P Q : Bundle X G} {A B : Connection X G} {γ : ℝ → X}
  {I : Set ℝ} {a b c : ℝ} {f : ℝ → G}

namespace AdmissiblePath

theorem parallelTransportAlong_eq (h : P.AdmissiblePath A γ I) (hf : P.Horizontal A γ f I)
    (hc : Convex ℝ I) (hu : UniqueDiffOnLeaves I) (ha : a ∈ I) (hb : b ∈ I) :
    P.parallelTransportAlong A γ a b = f b * (f a)⁻¹ := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  have hs := hc.ordConnected.uIcc_subset ha hb
  exact parallelTransportAlong_of_horizontal (h.mono hs).regular (hf.mono hu h.smooth_path (uniqueDiffOnLeaves_seg hab) hs)

/-- The differential equation of parallel transport. -/
theorem horizontal (h : P.AdmissiblePath A γ I)
    (hc : Convex ℝ I) (hu : UniqueDiffOnLeaves I) (ha : a ∈ I) :
    P.Horizontal A γ (P.parallelTransportAlong A γ a) I := by
  obtain ⟨f,hf,hfa⟩ := h.exists_horizontal hc hu ha 1
  refine Parallel.congr hf (fun t ht => ?_) (fun _ _ => rfl)
  simpa only [hfa,inv_one,mul_one] using h.parallelTransportAlong_eq hf hc hu ha ht

end AdmissiblePath

theorem uniqueDiffOnLeaves_interval (hc : Convex ℝ I) (h : I.Nontrivial) : UniqueDiffOnLeaves I := by
  rw [uniqueDiffOnLeaves_selfModel]
  intro x hx
  obtain ⟨y,hy,e⟩ := h.exists_ne x
  exact (uniqueDiffOn_uIcc e x right_mem_uIcc).mono (hc.ordConnected.uIcc_subset hy hx)

omit [RegularModel X 1] in
theorem parallelTransportAlong_zero (γ : ℝ → X) (a b : ℝ) :
    (1 : Bundle X G).parallelTransportAlong 0 γ a b = 1 := by
  have hf : (1 : Bundle X G).Horizontal 0 γ 1 (uIcc a b) := by
    unfold Horizontal
    rw [pull_one, Connection.pullWithin_zero]
    exact ⟨fun _ _ => smoothFrameWithin_one.mpr smoothWithin_const, fun t _ => by rw [one_potentialWithin_one]; rfl⟩
  exact (parallelTransportAlong_of_horizontal regularOn_one hf).trans (mul_inv_cancel _)

omit [RegularModel X 1] in
theorem parallelTransportAlong_const (x : X) (h : P.frame x x = 1) (A : Connection X G) (a b : ℝ) :
    P.parallelTransportAlong A (fun _ => x) a b = 1 := by
  refine Eq.trans ?_ (parallelTransportAlong_zero (G := G) (fun _ => x) a b)
  refine parallelTransportAlong_congr_aux (fun _ _ _ _ => h) (fun t _ => ?_)
  rw [Connection.pullWithin_apply, diffWithin_const, Connection.pullWithin_zero]
  simp

namespace AdmissiblePath

theorem parallelTransportAlong_trans (h : P.AdmissiblePath A γ I) (hI : Convex ℝ I)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) :
    P.parallelTransportAlong A γ b c * P.parallelTransportAlong A γ a b = P.parallelTransportAlong A γ a c := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  have hu := uniqueDiffOnLeaves_interval hI ⟨_,ha,_,hb,hab⟩
  rw [h.parallelTransportAlong_eq (h.horizontal hI hu ha) hI hu hb hc]
  group

theorem parallelTransportAlong_symm (h : P.AdmissiblePath A γ I) (hI : Convex ℝ I)
    (ha : a ∈ I) (hb : b ∈ I) :
    P.parallelTransportAlong A γ b a = (P.parallelTransportAlong A γ a b)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, h.parallelTransportAlong_trans hI ha hb ha, parallelTransportAlong_self]

theorem parallelTransportAlong_comp (h : P.AdmissiblePath A γ I) (hI : Convex ℝ I)
    {r : ℝ → ℝ} (hr : SmoothOn 1 r (uIcc a b)) (hm : MapsTo r (uIcc a b) I) :
    P.parallelTransportAlong A (γ ∘ r) a b = P.parallelTransportAlong A γ (r a) (r b) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  have ha : r a ∈ I := hm left_mem_uIcc
  have hb : r b ∈ I := hm right_mem_uIcc
  rcases Set.subsingleton_or_nontrivial I with hs | hn

  · have e : EqOn (γ ∘ r) (fun _ => γ (r a)) (uIcc a b) :=
      fun _ ht => congrArg γ (hs (hm ht) ha)
    rw [parallelTransportAlong_congr e (B := A) (fun _ _ => rfl),
        parallelTransportAlong_const (P := P) (γ (r a)) (h.regular _ ha).1, hs hb ha, parallelTransportAlong_self]
  · have hu := uniqueDiffOnLeaves_interval hI hn
    obtain ⟨f,hf,-⟩ := h.exists_horizontal hI hu ha 1
    rw [h.parallelTransportAlong_eq hf hI hu ha hb]
    exact parallelTransportAlong_of_horizontal (h.comp hr hm).regular (hf.comp hu h.smooth_path (uniqueDiffOnLeaves_seg hab) hr hm)

theorem parallelTransportAlong_push (h : P.AdmissiblePath A γ I) (hI : Convex ℝ I)
    (ha : a ∈ I) (hb : b ∈ I)
    {H : Type*} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    (ρ : G →G H) :
    (P.push ρ).parallelTransportAlong (Connection.push ρ A) γ a b = ρ (P.parallelTransportAlong A γ a b) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  have h' := h.mono (hI.ordConnected.uIcc_subset ha hb)
  obtain ⟨f,hf,-⟩ := h'.exists_horizontal (convex_uIcc ..) (uniqueDiffOnLeaves_seg hab) left_mem_uIcc 1
  have hg : (P.push ρ).Horizontal (Connection.push ρ A) γ (ρ ∘ f) (uIcc a b) := by
    unfold Horizontal
    rw [Connection.pullWithin_push]
    exact Parallel.push hf ρ (uniqueDiffOnLeaves_seg hab)
  have hg' : ((P.push ρ).pull γ).RegularOn 1 (uIcc a b) := h'.regular.push ρ
  rw [parallelTransportAlong_of_horizontal hg' hg, parallelTransportAlong_of_horizontal h'.regular hf, map_mul, map_inv]
  rfl

end AdmissiblePath

variable {s : Set X} {n : ℕ∞}

theorem parallelTransportAlong_gaugeWithin
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn 1 s) (hQ : Q.RegularOn 1 s)
    (hA : P.SmoothConnectionOn n A s)
    {u : X → G} (hu : P.SmoothBundleMapOn Q 1 u s)
    (he : EqOn B (P.gaugeWithin Q u A s) s)
    (hγ : SmoothOn 1 γ (uIcc a b)) (hm : MapsTo γ (uIcc a b) s) :
    Q.parallelTransportAlong B γ a b = u (γ b) * P.parallelTransportAlong A γ a b * (u (γ a))⁻¹ := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  have hd := uniqueDiffOnLeaves_seg hab
  have h := hA.admissiblePath hs hP hγ hm
  obtain ⟨f,hf,-⟩ := h.exists_horizontal (convex_uIcc ..) hd left_mem_uIcc 1
  have hQ' := hQ.pull hγ hm
  have hg : Q.Horizontal B γ (fun t => u (γ t) * f t) (uIcc a b) := by
    refine (Parallel.gaugeWithin hf hd h.regular hQ' (hu.pull hγ hm)).congr
      (fun _ _ => rfl) (fun t ht => ?_)
    rw [gaugeWithin_pullWithin ht hd hs (hγ t ht) hm (hu _ (hm ht)),
        Connection.pullWithin_apply, Connection.pullWithin_apply, he (hm ht)]
  rw [parallelTransportAlong_of_horizontal hQ' hg, parallelTransportAlong_of_horizontal h.regular hf]
  group

theorem parallelTransport_gaugeWithin
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn 1 s) (hQ : Q.RegularOn 1 s)
    (hA : P.SmoothConnectionOn n A s)
    {u : X → G} (hu : P.SmoothBundleMapOn Q 1 u s)
    (he : EqOn B (P.gaugeWithin Q u A s) s)
    (hγ : SmoothOn 1 γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) s) :
    Q.parallelTransport B γ = u (γ 1) * P.parallelTransport A γ * (u (γ 0))⁻¹ :=
  parallelTransportAlong_gaugeWithin hs hP hQ hA hu he
    (by rwa [uIcc_of_le zero_le_one]) (by rwa [uIcc_of_le zero_le_one])

theorem parallelTransport_gauge
    (hP : P.Regular 1) (hQ : Q.Regular 1) (hA : P.SmoothConnection n A)
    {u : X → G} (hu : P.SmoothBundleMap Q 1 u)
    (hγ : SmoothOn 1 γ (Icc 0 1)) :
    Q.parallelTransport (P.gauge Q u A) γ = u (γ 1) * P.parallelTransport A γ * (u (γ 0))⁻¹ :=
  parallelTransport_gaugeWithin (n := n) uniqueDiffOnLeaves_univ (fun x _ => hP x) (fun x _ => hQ x)
    (fun x _ => hA x) (fun x _ => hu x) (fun _ _ => rfl) hγ (mapsTo_univ ..)

omit [RegularModel X 1] in
theorem parallelTransport_congr {δ : ℝ → X}
    (he : EqOn γ δ (Icc 0 1)) (ha : ∀ t ∈ Icc 0 1, A (γ t) = B (γ t)) :
    P.parallelTransport A γ = P.parallelTransport B δ :=
  parallelTransportAlong_congr (by rwa [uIcc_of_le zero_le_one]) (by rwa [uIcc_of_le zero_le_one])

theorem parallelTransport_pullWithin
    {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel Y 1]
    {s : Set Y} {j : Y → X} {δ : ℝ → Y}
    (hs : UniqueDiffOnLeaves s) (hj : SmoothOn 1 j s)
    (hδ : SmoothOn 1 δ (Icc 0 1)) (hm : MapsTo δ (Icc 0 1) s) :
    (P.pull j).parallelTransport (Connection.pullWithin j s A) δ = P.parallelTransport A (j ∘ δ) :=
  parallelTransportAlong_pullWithin hs hj (by rwa [uIcc_of_le zero_le_one]) (by rwa [uIcc_of_le zero_le_one])

namespace AdmissiblePath

theorem parallelTransport_push (h : P.AdmissiblePath A γ (Icc 0 1))
    {H : Type*} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    (ρ : G →G H) :
    (P.push ρ).parallelTransport (Connection.push ρ A) γ = ρ (P.parallelTransport A γ) :=
  h.parallelTransportAlong_push (convex_Icc ..) (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) ρ

theorem parallelTransport_comp (h : P.AdmissiblePath A γ I) (hI : Convex ℝ I)
    {r : ℝ → ℝ} (hr : SmoothOn 1 r (Icc 0 1)) (hm : MapsTo r (Icc 0 1) I) :
    P.parallelTransport A (γ ∘ r) = P.parallelTransportAlong A γ (r 0) (r 1) :=
  h.parallelTransportAlong_comp hI (by rwa [uIcc_of_le zero_le_one]) (by rwa [uIcc_of_le zero_le_one])

end AdmissiblePath
end Yamabe.Manifolds.Bundle

end

end

end OAI
