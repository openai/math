module

public import OAI.Yamabe.Gauge.ProblemEmbedding
public import OAI.Yamabe.TorusCap.Cigar.KernelElimination
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import OAI.Yamabe.Gauge.ActionDifferential

/-!
Elimination of a decoupled cap with an isolated regular reference orbit preserves absolute
degree.
-/

namespace OAI

noncomputable section
open Function Filter
open scoped Topology ContDiff
open Yamabe.Manifolds Yamabe.Gauge

namespace Yamabe.TorusCap.Cigar.KernelElimination

/-! ## Isolation -/

section Orbit

variable {G X Y W T : Type}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]

private lemma locally_injective {f : X → Y} {z : X} {D : X →L[ℝ] Y}
    (hd : HasStrictFDerivAt f D z) (hb : Bijective D) :
    ∃ U ∈ 𝓝 z, Set.InjOn f U := by
  have hi : D.ker = ⊥ := LinearMap.ker_eq_bot.mpr hb.1
  have hs : D.range = ⊤ := LinearMap.range_eq_top.mpr hb.2
  rw [← ContinuousLinearEquiv.coe_ofBijective D hi hs] at hd
  let e := hd.toOpenPartialHomeomorph f
  exact ⟨e.source, e.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source, e.injOn⟩

/-- Isolation modulo Dirichlet gauge from local invertibility of two augmented problems.
Here `o` parametrizes a piece of the gauge orbit. -/
private lemma locally_orbit {f : X → Y} {o : G → X} {z : X}
    {D : X →L[ℝ] Y} {L : G →L[ℝ] X}
    {tg : G →L[ℝ] T} {r : X →L[ℝ] W}
    (hz : o 0 = z) (orb : ∀ g, tg g = 0 → f (o g) = 0)
    (hd : HasStrictFDerivAt f D z) (hl : HasStrictFDerivAt o L 0)
    (aug : Bijective (D.prod r)) (dir : Bijective ((r ∘L L).prod tg)) :
    ∀ᶠ x in 𝓝 z, f x = 0 → ∃ g, tg g = 0 ∧ o g = x := by
  obtain ⟨U, hzU, hU⟩ := locally_injective (hd.prodMk r.hasStrictFDerivAt) aug
  have h : Tendsto o (𝓝 0) (𝓝 z) := hz ▸ hl.continuousAt
  -- Can match any nearby value of r by a small orbit parameter with tg = 0
  have surj : map (fun g => (r (o g), tg g)) (𝓝 0) = 𝓝 (r z, 0) := by
    have hbl := (r.hasStrictFDerivAt.comp 0 hl).prodMk tg.hasStrictFDerivAt
    simpa only [comp_apply, hz, map_zero] using
      hbl.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr dir.2)
  have sm : ∀ᶠ w in 𝓝 (r z, (0 : T)), ∃ g, o g ∈ U ∧ (r (o g), tg g) = w := by
    rw [← surj, eventually_map]
    exact (h.eventually hzU).mono fun g hg => ⟨g, hg, rfl⟩
  -- Thus for x near z we can match r x; when f x = 0, injectivity gives actual match
  have tend : Tendsto (fun x => (r x, (0 : T))) (𝓝 z) (𝓝 (r z, 0)) :=
    (r.continuous.prodMk continuous_const).tendsto z
  filter_upwards [tend.eventually sm, hzU] with x hg hx hx0
  obtain ⟨g, hgU, hg⟩ := hg
  have ht : tg g = 0 := congrArg Prod.snd hg
  exact ⟨g, ht, hU hgU hx (Prod.ext ((orb _ ht).trans hx0.symm) (congrArg Prod.fst hg))⟩

end Orbit

variable {p : BoundaryAction} {w : BoundarySubgroup p} {c : InteriorProblem p}
    {req : BoundaryTarget w} {row : p.TraceSpace → req.Target} {z : c.Configurations}

public lemma smooth (hc : c.IsEquivariantProblem) (hr : req.Valid row) :
    ContDiff ℝ ∞ (c.equationWithTrace row) :=
  hc.contDiff_f.prodMk (hr.contDiff.comp hc.contDiff_tr)

lemma near (hz : KernelElimination c req row z) (hc : c.IsEquivariantProblem) (hr : req.Valid row) :
    ∀ᶠ y in 𝓝 z, c.equationWithTrace row y = 0 → ∃ g, c.gaugeTrace g = 1 ∧ c.action.act g z = y := by
  obtain ⟨ac⟩ := hz.acyclic
  let o (ξ : Lie c.GaugeGroup) := c.action.act (Lie.exp c.GaugeGroup ξ) z
  have ho : o 0 = z := by simp only [o, Lie.exp_zero, AffineAction.one_act]
  have ht (ξ : Lie c.GaugeGroup) (hξ : c.gaugeTrace.dLie ξ = 0) :
      c.gaugeTrace (Lie.exp c.GaugeGroup ξ) = 1 := by rw [c.gaugeTrace.map_exp, hξ, Lie.exp_zero]
  have orb : ∀ ξ, c.gaugeTrace.dLie ξ = 0 → c.equationWithTrace row (o ξ) = 0 := by
    intro ξ hξ
    apply Prod.ext
    · change c.equation (c.action.act _ _) = 0
      have hf : c.equation z = 0 := congrArg Prod.fst hz.zero
      rw [hc.f_action, hf, map_zero]
    · change row (c.traceMap (c.action.act _ _)) = 0
      rw [hc.tr_action, ht ξ hξ, AffineAction.one_act]
      exact congrArg Prod.snd hz.zero
  have hd := (smooth hc hr).contDiffAt (x := z) |>.hasStrictFDerivAt (by simp)
  have h : ContDiff ℝ ∞ o :=
    (c.action.smooth_act.comp ((Lie.smooth_exp c.GaugeGroup).prodMk smooth_const)).contDiff
  have hl : HasStrictFDerivAt o (c.action.velocity z) 0 :=
    h.contDiffAt.hasStrictFDerivAt (by simp)
  filter_upwards [locally_orbit ho orb hd hl ac.aug ac.dir] with y hy h0
  obtain ⟨ξ, hξ, he⟩ := hy h0
  exact ⟨_, ht _ hξ, he⟩

/-! ## Inserting a cap

The gauge map extends by the chosen homomorphism ψ. The configuration map
adds the reference solution z; the equation map adds zeros.
-/

section Extension

variable {ψ : w.GroupType →G c.GaugeGroup}
    (tgψ : ∀ k, c.gaugeTrace (ψ k) = w.traceHom k)
    (fixψ : ∀ k, c.action.act (ψ k) z = z)
    {e : InteriorProblem p} {re : BoundaryTarget w} {rowe : p.TraceSpace → re.Target}

local notation "t" => e.prod c
local notation "rt" => re.diagProd req
local notation "rowt" => Prod.map rowe row

local notation "G" => e.Group w
local notation "H" => InteriorProblem.Group (e.prod c) w.diag
local notation "a" => e.constrainedAction w
local notation "a'" => InteriorProblem.constrainedAction (e.prod c) w.diag
local notation "b" => e.constrainedRepresentation re
local notation "b'" => InteriorProblem.constrainedRepresentation (e.prod c) (re.diagProd req)
local notation "f" => e.equationWithTrace rowe
local notation "f'" => InteriorProblem.equationWithTrace (e.prod c) (Prod.map rowe row)

section

variable (e) in
@[expose] public def rho : G →G H :=
  LiePullback.lift
    ((e.gi w).prod (ψ.comp (e.gw w)))
    (e.gw w)
    (fun g => Prod.ext g.cond (tgψ _))

variable (z e) in
@[expose] public def inc : e.Configurations →ᴬ[ℝ] (e.prod c).Configurations :=
  (ContinuousAffineMap.id ℝ e.Configurations).prod (.const ℝ _ z)

variable (c req e re)

@[expose] public def zeroExtension : e.EquationSpace × re.Target →L[ℝ] (e.prod c).EquationSpace × (re.diagProd req).Target :=
  (ContinuousLinearMap.inl ℝ _ _).prodMap (.inl ℝ _ _)

def proj : (e.prod c).EquationSpace × (re.diagProd req).Target →L[ℝ] c.EquationSpace × req.Target :=
  (ContinuousLinearMap.snd ℝ _ _).prodMap (.snd ℝ _ _)

end

local notation "ρ" => rho tgψ e
local notation "i" => inc z e
local notation "j" => zeroExtension c req e re
local notation "π" => proj c req e re

def forgetAuxiliary (h : H) : G :=
  LiePullback.mk h.fst.1 h.snd (congrArg Prod.fst h.cond)

include fixψ in
lemma cfg (g x) : i ((a).act g x) = (a').act (ρ g) (i x) :=
  Prod.ext rfl (fixψ g.snd).symm

lemma rep (h : H) (y) : (b').lin h (j y) = j ((b).lin (forgetAuxiliary h) y) :=
  Prod.ext
    (Prod.ext rfl (map_zero (c.representation.lin h.fst.2)))
    (Prod.ext rfl (map_zero (req.representation.lin h.snd)))

lemma equation (hz : c.equationWithTrace row z = 0) (x) :
    f' (i x) = j (f x) := by
  have h₁ := congrArg Prod.fst hz
  have h₂ := congrArg Prod.snd hz
  exact Prod.ext (Prod.ext rfl h₁) (Prod.ext rfl h₂)

lemma injective_j : Injective j :=
  fun _ _ hy => congrArg (fun s => (s.1.1, s.2.1)) hy

lemma range_j (y) : y ∈ Set.range j ↔ π y = 0 := by
  constructor
  · rintro ⟨_, rfl⟩; rfl
  · intro h
    exact ⟨(y.1.1, y.2.1), Prod.ext (Prod.ext rfl (congrArg Prod.fst h).symm)
      (Prod.ext rfl (congrArg Prod.snd h).symm)⟩

variable (ac : Acyclic c row z)

variable (e) in
@[expose] public def extra : (e.prod c).Configurations →L[ℝ] ac.W :=
  ac.r ∘L .snd ℝ _ _

local notation "r" => extra e ac

lemma kill (v) : r ((i).contLinear v) = 0 :=
  map_zero ac.r

/-! ## The additional gauge -/

public lemma drho (ξ : Lie G) :
    ((ρ).dLie ξ).1 = ((ξ.1.1, ψ.dLie ξ.1.2), ξ.1.2) := by
  rw [rho, LiePullback.dLie_lift, SmoothGroupHom.dLie_prod, SmoothGroupHom.dLie_comp]
  change (((e.gi w).dLie ξ, ψ.dLie ((e.gw w).dLie ξ)), (e.gw w).dLie ξ) = _
  rw [InteriorProblem.gi, InteriorProblem.gw, LiePullback.dLie_fstG, LiePullback.dLie_sndG]

lemma injective_h : Injective (ρ).dLie := by
  intro ξ η h
  have he := congrArg Subtype.val h
  rw [drho, drho] at he
  exact Subtype.ext (congrArg (fun u => (u.1.1, u.2)) he)

/-- Lie algebra membership in coordinates. -/
public lemma mem (u : (Lie e.GaugeGroup × Lie c.GaugeGroup) × Lie w.GroupType) :
    u ∈ LiePullback.lieSub (e.prod c).gaugeTrace w.diag.traceHom ↔
      e.gaugeTrace.dLie u.1.1 = w.traceHom.dLie u.2 ∧ c.gaugeTrace.dLie u.1.2 = w.traceHom.dLie u.2 := by
  change (e.gaugeTrace.prodMap c.gaugeTrace).dLie u.1 = (w.traceHom.prod w.traceHom).dLie u.2 ↔ _
  rw [SmoothGroupHom.dLie_prodMap, SmoothGroupHom.dLie_prod]
  exact Prod.ext_iff

lemma r_velocity (x) (ξ : Lie H) :
    r ((a').velocity (i x) ξ) = ac.r (c.action.velocity z ξ.1.1.2) := by
  let cap := (SmoothGroupHom.snd e.GaugeGroup c.GaugeGroup).comp ((e.prod c).gi w.diag)
  have hcap : cap.dLie ξ = ξ.1.1.2 := by
    unfold cap
    rw [SmoothGroupHom.dLie_comp, SmoothGroupHom.dLie_snd,
      ContinuousLinearMap.comp_apply, InteriorProblem.gi, LiePullback.dLie_fstG]
    rfl
  let pn := (ContinuousLinearMap.snd ℝ e.Configurations c.Configurations).toContinuousAffineMap
  have h := Degree.EquationEmbedding.vel («a» := a') («a'» := c.action) («i» := pn) («ρ» := cap)
    (fun _ _ => rfl) (i x) ξ
  rw [hcap] at h
  exact congrArg ac.r h.symm

lemma gauge_surjective (x) (v : ac.W) : ∃ ξ : Lie H, r ((a').velocity (i x) ξ) = v := by
  obtain ⟨η, hη⟩ := ac.dir.2 (v, 0)
  have ht : c.gaugeTrace.dLie η = 0 := congrArg Prod.snd hη
  have h : ((0, η), 0) ∈ LiePullback.lieSub (e.prod c).gaugeTrace w.diag.traceHom :=
    (mem _).mpr (by simp only [map_zero, ht, and_self])
  exact ⟨⟨_, h⟩, (r_velocity ac _ _).trans (congrArg Prod.fst hη)⟩

include fixψ in
lemma gauge_injective (x) (ξ : Lie H) (h : r ((a').velocity (i x) ξ) = 0) :
    ξ ∈ Set.range (ρ).dLie := by
  -- Retain exterior gauge and boundary gauge
  obtain ⟨he, hc⟩ := (mem _).mp ξ.2
  let η : Lie G := ⟨(ξ.1.1.1, ξ.1.2), he⟩
  refine ⟨η, ?_⟩
  -- Lifting it back, only need to check cap component
  let ξ' := (ρ).dLie η
  have hd := congrArg Prod.snd (drho tgψ η)
  change ξ'.1.2 = ξ.1.2 at hd
  apply Subtype.ext
  refine Prod.ext (Prod.ext ?_ ?_) hd
  · have hf := congrArg (fun u => u.1.1) (drho tgψ η)
    exact hf
  change ξ'.1.1.2 = ξ.1.1.2
  -- Test by orbit r and boundary TG
  apply ac.dir.1
  apply Prod.ext
  · change ac.r (c.action.velocity z _) = ac.r (c.action.velocity z _)
    rw [← r_velocity ac x, ← r_velocity ac x, h]
    dsimp only [ξ']
    rw [Degree.EquationEmbedding.vel (cfg tgψ fixψ), kill]
  · change c.gaugeTrace.dLie _ = c.gaugeTrace.dLie _
    rw [((mem _).mp ξ'.2).2, hd, hc]

/-! ## The additional equation -/

variable {m : ℤ}
    (ht : Degree.FredholmEquation ((e.prod c).constrainedAction w.diag) ((e.prod c).constrainedRepresentation (re.diagProd req))
      ((e.prod c).equationWithTrace (Prod.map rowe row)) m)
    (hd : ContDiff ℝ ∞ (c.equationWithTrace row))

include ht hd in
lemma targetProjection (x v) :
    π (fderiv ℝ f' (i x) v) = fderiv ℝ (c.equationWithTrace row) z v.2 := by
  have hs : π ∘ f' = (c.equationWithTrace row) ∘ (ContinuousLinearMap.snd ℝ e.Configurations c.Configurations) := rfl
  have h₁ := (π).hasFDerivAt.comp (i x) (ht.sm.differentiable (by simp) _).hasFDerivAt
  rw [hs] at h₁
  have h₂ := (hd.differentiable (by simp) _).hasFDerivAt.comp (i x)
    (ContinuousLinearMap.snd ℝ e.Configurations c.Configurations).hasFDerivAt
  exact DFunLike.congr_fun (h₁.unique h₂) v

include ht hd in
lemma aug_injective (x v)
    (h : fderiv ℝ f' (i x) v ∈ Set.range j)
    (hr : r v = 0) :
    v ∈ Set.range (i).contLinear := by
  rw [range_j, targetProjection ht hd] at h
  have hz : v.2 = 0 := ac.aug.1 ((Prod.ext h hr).trans (map_zero _).symm)
  exact ⟨v.1, Prod.ext rfl hz.symm⟩

include ht hd in
lemma aug_surjective (x y) (u : ac.W) :
    ∃ v, fderiv ℝ f' (i x) v - y ∈ Set.range j ∧ r v = u := by
  obtain ⟨v, hv⟩ := ac.aug.2 (π y, u)
  refine ⟨(0, v), ?_, congrArg Prod.snd hv⟩
  rw [range_j, map_sub, targetProjection ht hd]
  exact sub_eq_zero.mpr (congrArg Prod.fst hv)

variable (hz : c.equationWithTrace row z = 0)

/- Along the gauge orbit, the projected equation remains zero. -/
include ht hz in
lemma shield (x ξ) :
    fderiv ℝ f' (i x) ((a').velocity (i x) ξ) ∈ Set.range j := by
  let o := fun η => (a').act (Lie.exp H η) (i x)
  have ho : o 0 = i x := by simp only [o, Lie.exp_zero, AffineAction.one_act]
  have hd : HasFDerivAt f' (fderiv ℝ f' (i x)) (o 0) := by
    rw [ho]
    exact (ht.sm.differentiable (by simp) _).hasFDerivAt
  have hs : π ∘ (f' ∘ o) = fun _ => 0 := by
    funext η
    simp only [comp_apply, o]
    rw [ht.equiv _ _, equation hz, rep]
    rfl
  have hv : HasFDerivAt o ((a').velocity (i x)) 0 := (a').hasFDerivAt_velocity _
  have h := (π).hasFDerivAt.comp 0 (hd.comp 0 hv)
  rw [hs] at h
  have dz := h.unique (hasFDerivAt_const _ _)
  rw [range_j]
  exact DFunLike.congr_fun dz ξ

include ht hd fixψ hz in
lemma embedding : Degree.EquationEmbedding a b f a' b' f' ρ i j r where
  map_config := cfg tgψ fixψ
  map_representation g _ := (rep (ρ g) _).symm
  map_equation := equation hz
  injective_h := injective_h tgψ
  injective_i := fun _ _ h => congrArg Prod.fst h
  injective_j := injective_j
  annihilates_image := kill ac
  gauge_injective := gauge_injective tgψ fixψ ac
  gauge_surjective := gauge_surjective ac
  augmented_injective := aug_injective ac ht hd
  augmented_surjective := aug_surjective ac ht hd
  shield := Or.inr (shield ht hz)

/-! ## Orbit correspondence and degree -/

lemma supported (hk : Injective w.traceHom) (h : H) (hc : h.fst.2 = 1) :
    ρ (forgetAuxiliary h) = h := by
  have hk' : h.snd = 1 := by
    apply hk
    have ht : c.gaugeTrace h.fst.2 = w.traceHom h.snd := congrArg Prod.snd h.cond
    rw [← ht, hc, map_one, map_one]
  refine LiePullback.ext (Prod.ext rfl ?_) rfl
  change ψ h.snd = h.fst.2
  rw [hk', hc, map_one]

variable {ue : Set e.Configurations} {u : Set (e.Configurations × c.Configurations)}
    (island : (e.prod c).IsIsolatedSolutionLocus w.diag (Prod.map rowe row) u)
    (cut : ∀ x, (x, z) ∈ u ↔ x ∈ ue)
    (orbit : ∀ x y, (x, y) ∈ (e.prod c).sol (Prod.map rowe row) u →
      ∃ g, c.gaugeTrace g = 1 ∧ c.action.act g z = y)

include hz cut in
lemma mem_sol (x) :
    i x ∈ (t).sol rowt u ↔ x ∈ e.sol rowe ue := by
  change ((x, z) ∈ u ∧ f' (i x) = 0) ↔ (x ∈ ue ∧ f x = 0)
  rw [equation hz, ← map_zero (j), cut, injective_j.eq_iff]

include hz island cut orbit in
-- Orbit surjectivity: realize the cap gauge, trivial on boundary,
-- by a gauge of the product trivial on exterior
lemma onto :
    ∀ xy ∈ (t).sol rowt u, ∃ x ∈ e.sol rowe ue, ∃ h, (a').act h (i x) = xy := by
  rintro ⟨x, y⟩ hu
  obtain ⟨g, hg, hy⟩ := orbit x y hu
  let h : H := LiePullback.mk (1, g) 1 <| by
    change (e.gaugeTrace 1, c.gaugeTrace g) = (w.traceHom 1, w.traceHom 1)
    rw [hg, map_one, map_one]
  have he : (a').act h (i x) = (x, y) := Prod.ext (e.action.one_act x) hy
  refine ⟨x, (mem_sol hz cut x).mp ?_, h, he⟩
  rw [← he] at hu
  have hu' := island.stable (h⁻¹) hu
  rw [AffineAction.inv_act_act] at hu'
  exact hu'

include tgψ fixψ ac ht hd hz island cut orbit in
-- Package the comparison data, also for use in the signed comparison
public lemma data (hk : Injective w.traceHom) (he : e.Fredholm re rowe)
    (op : (∀ h : H, h.fst.2 = 1 → (t).Positive rt rowt h) →
      ∀ h, (t).Positive rt rowt h) :
    Degree.EquationEmbedding a b f a' b' f' ρ i j r ∧
    (Degree.Orientable a b f ↔ Degree.Orientable a' b' f') ∧
    (∀ x ∈ e.sol rowe ue, i x ∈ (t).sol rowt u) ∧
    (∀ x ∈ e.sol rowe ue, ∀ y ∈ e.sol rowe ue, ∀ h, (a').act h (i x) = i y →
      ∃ g, (a).act g x = y) ∧
    (∀ xy ∈ (t).sol rowt u, ∃ x ∈ e.sol rowe ue, ∃ h, (a').act h (i x) = xy) := by
  obtain ⟨_, he⟩ := he
  have em := embedding tgψ fixψ ac ht hd hz
  have res := em.embedding_invariance he ht
  refine ⟨em, ?_, fun x => (mem_sol hz cut x).mpr, ?_, onto hz island cut orbit⟩
  · constructor
    · intro ho
      apply op
      intro h hc
      rw [← supported tgψ hk h hc]
      exact (res.positive_iff _).mp (ho _)
    · exact fun ho g => (res.positive_iff g).mpr (ho _)
  · intro x _ y _ h he
    exact ⟨forgetAuxiliary h, congrArg Prod.fst he⟩

end Extension

public theorem elimination_degree (hz : KernelElimination c req row z)
    (hc : c.IsEquivariantProblem) (hr : req.Valid row) :
    LocalDegree c req row z := by
  refine ⟨near hz hc hr, ?_⟩
  intro e re rowe ue u t rt rowt hk _ he ht ie island cut orbit op
  obtain ⟨ψ, tgψ, fixψ⟩ := hz.action
  obtain ⟨ac⟩ := hz.acyclic
  obtain ⟨_, ht⟩ := ht
  obtain ⟨em, hor, maps, inj, sur⟩ :=
    data tgψ fixψ ac ht (smooth hc hr) hz.zero island cut orbit hk he op
  obtain ⟨_, he⟩ := he
  exact (em.embedding_invariance he ht).degree hor ie island maps inj sur

end Yamabe.TorusCap.Cigar.KernelElimination

end

end OAI
