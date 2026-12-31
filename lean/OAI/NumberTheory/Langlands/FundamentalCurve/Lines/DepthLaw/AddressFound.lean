module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Address

/-!
# Depth laws and attachment of addresses

An evaluation gives a scalar reading of each profile. We start here
from `DepthLaw`: this reading preserves lower envelopes, averages,
and box constants. By saturation and full support this implies a
pointwise lattice law. The profiles with positive readings then have
supports with the finite intersection property. The intersection
yields an address, uniquely identified using continuous profiles.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Lines

open _root_.MeasureTheory Set Filter Topology TimeGroup ArithmeticIntersections Arith

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
  {R : Arith} {L : Lines G R}
  {U : Profile.Cell G} {hU : 0 < U.size}

public structure DepthLaw (L : Lines G R) (U : Profile.Cell G) (hU : 0 < U.size) : Prop where
  continuous (p) : Continuous fun e => L.depth (hU := hU) e p
  layer (e : (L.box U hU).Eval) {t : ℝ} : 0 ≤ t → L.depth e (U.layer t) = t
  inf (e : (L.box U hU).Eval) (p q) :
    L.depth e (p ⊓ q) = min (L.depth e p) (L.depth e q)
  mean (p : Profile G) :
    U.size * ∫ e, L.depth e p ∂(L.box U hU).law =
      ∫ z in (U : Set _), p z ∂kappa G
  trace (e : (L.box U hU).Eval) (p t) :
    e.trace (L.sheet p) t = min (max t 0) (L.depth e p)

namespace DepthLaw

variable (D : L.DepthLaw U hU) (e : (L.box U hU).Eval)
include D

private lemma mono : Monotone (L.depth e) := by
  intro p q hp
  simpa [inf_eq_left.mpr hp] using
    (D.inf e p q).le.trans (min_le_right ..)

public lemma integrable (p) : Integrable (fun e => L.depth e p) (L.box U hU).law :=
  (D.continuous p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit D in
private lemma sat {f g : (L.box U hU).Eval → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : ∀ e, f e ≤ g e)
    (hm : U.size * ∫ e, f e ∂(L.box U hU).law = U.size * ∫ e, g e ∂(L.box U hU).law) :
    f e = g e := by
  have hfi : Integrable f (L.box U hU).law :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable g (L.box U hU).law :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : ∫ e, (g e - f e) ∂(L.box U hU).law = 0 := by
    rw [integral_sub hgi hfi, mul_left_cancel₀ hU.ne' hm, sub_self]
  have ha := (integral_eq_zero_iff_of_nonneg
    (fun e => sub_nonneg.mpr (hh e)) (hgi.sub hfi)).mp h
  have hae : f =ᵐ[(L.box U hU).law] g :=
    ha.mono fun _ he => (sub_eq_zero.mp he).symm
  exact congrFun (Measure.eq_of_ae_eq hae hf hg) e

private lemma within {p q : Profile G} (h : ∀ z ∈ U, p z ≤ q z) :
    L.depth e p ≤ L.depth e q := by
  have k : L.depth e (p ⊓ q) = L.depth e p := by
    apply sat e (D.continuous _) (D.continuous _) (fun e => D.mono e inf_le_left)
    rw [D.mean, D.mean]
    exact setIntegral_congr_fun U.measurableSet (fun z hz => min_eq_left (h z hz))
  exact k.ge.trans (D.mono e inf_le_right)

public lemma sup (p q) :
    L.depth e (p ⊔ q) = max (L.depth e p) (L.depth e q) := by
  apply add_right_cancel (b := L.depth e (p ⊓ q))
  rw [show max (L.depth e p) (L.depth e q) + L.depth e (p ⊓ q) =
      L.depth e p + L.depth e q by rw [D.inf, max_add_min]]
  symm
  refine sat e ((D.continuous _).add (D.continuous _))
    ((D.continuous _).add (D.continuous _)) ?_ ?_
  · intro e'
    simp only [Pi.add_apply]
    rw [D.inf, ← max_add_min (L.depth e' p) (L.depth e' q)]
    exact add_le_add_left
      (max_le (D.mono e' le_sup_left) (D.mono e' le_sup_right)) _
  · simp only [Pi.add_apply]
    rw [integral_add (D.integrable _) (D.integrable _),
      integral_add (D.integrable _) (D.integrable _), mul_add, mul_add,
      D.mean, D.mean, D.mean, D.mean,
      ← integral_add p.integrable.restrict q.integrable.restrict,
      ← integral_add (p ⊔ q).integrable.restrict (p ⊓ q).integrable.restrict]
    exact integral_congr_ae (.of_forall fun z => (max_add_min (p z) (q z)).symm)

private def Lands (z : TimeGroup G) : Prop :=
  ∀ p, 0 < L.depth e p → z ∈ closure {z | z ∈ U ∧ 0 < p z}

private theorem found : ∃ z, Lands e z := by
  let I := {p // 0 < L.depth e p}
  have : Nonempty I :=
    ⟨U.layer 1, by rw [D.layer e zero_le_one]; exact zero_lt_one⟩
  let F (p : I) := closure {z | z ∈ U ∧ 0 < p.val z}
  have hd : Directed (· ⊇ ·) F := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨⟨p ⊓ q, by rw [D.inf]; exact lt_min hp hq⟩, closure_mono ?_, closure_mono ?_⟩
    · exact fun z hz => ⟨hz.1, hz.2.trans_le (min_le_left ..)⟩
    · exact fun z hz => ⟨hz.1, hz.2.trans_le (min_le_right ..)⟩
  have hn (p : I) : (F p).Nonempty := by
    apply Set.Nonempty.closure
    by_contra h
    apply p.2.not_ge
    refine le_trans ?_ (D.layer e (le_refl 0)).le
    exact D.within e (fun z hz =>
      (le_of_not_gt (fun h' => h ⟨z, hz, h'⟩)).trans ((U.layer 0).nonneg z))
  have hc (p : I) : IsCompact (F p) :=
    U.compact.of_isClosed_subset isClosed_closure (closure_mono fun _ h => h.1)
  obtain ⟨z,hz⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      F hd hn hc (fun _ => isClosed_closure)
  exact ⟨z, fun p hp => mem_iInter.mp hz ⟨p,hp⟩⟩

variable [SecondCountableTopology G] {z : TimeGroup G}

private lemma local_le (hz : Lands e z) (p q : Profile G)
    (h : ∀ᶠ x in 𝓝 z, x ∈ U → p x ≤ q x) :
    L.depth e p ≤ L.depth e q := by
  obtain ⟨S, hs, ho, hzS⟩ := mem_nhds_iff.mp h
  let r := p.restrict ho.measurableSet.compl
  have hr : L.depth e r ≤ 0 := by
    by_contra! h'
    obtain ⟨x, hx, -, hxr⟩ := mem_closure_iff.mp (hz r h') S ho hzS
    simp [r, hx] at hxr
  calc
    _ ≤ L.depth e (q ⊔ r) := by
      apply D.within e
      intro x hx
      by_cases hxS : x ∈ S
      · exact le_trans (hs hxS hx) (le_max_left ..)
      · have : r x = p x := by simp [r, hxS]
        exact this.ge.trans (le_max_right ..)
    _ = _ := by rw [D.sup, max_eq_left (hr.trans (show 0 ≤ L.depth e q from ENNReal.toReal_nonneg))]

private lemma reads (hz : Lands e z) (p : Profile G)
    (hp : ContinuousAt p.toFun z) : L.depth e p = p z := by
  have layerAt {r : ℝ} (hr : 0 ≤ r) {x} (hx : x ∈ U) : U.layer r x = r := by
    rw [U.coe_layer, indicator_of_mem hx, max_eq_left hr]
  apply le_antisymm
  · by_contra! h
    obtain ⟨r, h₁, h₂⟩ := exists_between h
    have hr := (p.nonneg z).trans h₁.le
    apply h₂.not_ge
    rw [← D.layer e hr]
    apply D.local_le e hz
    exact (hp.eventually (gt_mem_nhds h₁)).mono fun x hx hxU =>
      (le_of_lt (show p x < r from hx)).trans (layerAt hr hxU).ge
  · by_contra! h
    obtain ⟨r, h₁, h₂⟩ := exists_between h
    have hr := (show 0 ≤ L.depth e p from ENNReal.toReal_nonneg).trans h₁.le
    apply h₁.not_ge
    rw [← D.layer e hr]
    apply D.local_le e hz
    exact (hp.eventually (lt_mem_nhds h₂)).mono fun x hx hxU =>
      (layerAt hr hxU).le.trans (le_of_lt (show r < p x from hx))

public lemma depth_eq (p : Profile G)
    (hp : ContinuousAt p.toFun (L.addr e)) :
    L.depth e p = p (L.addr e) := by
  obtain ⟨w, hw⟩ := D.found e
  have hex : ∃ z : TimeGroup G,
      ∀ p : Profile G, ContinuousAt p.toFun z → L.depth e p = p z :=
    ⟨w, D.reads e hw⟩
  exact Classical.epsilon_spec hex p hp

public lemma mem : L.addr e ∈ closure (U : Set _) := by
  by_contra ha
  let p := U.layer 1
  have h : p.toFun =ᶠ[𝓝 (L.addr e)] (fun _ => 0) := by
    dsimp only [p]
    rw [U.coe_layer]
    exact (isClosed_closure.isOpen_compl.eventually_mem ha).mono fun x hx =>
      indicator_of_notMem (fun h => hx (subset_closure h)) _
  have hz := (D.layer e zero_le_one).symm.trans
    ((D.depth_eq e p (continuousAt_const.congr h.symm)).trans h.self_of_nhds)
  exact one_ne_zero hz

public lemma continuous_addr [T2Space G] : Continuous (L.addr (hU := hU)) := by
  refine continuous_def.2 fun S hS => isOpen_iff_forall_mem_open.2 ?_
  intro e he
  obtain ⟨f,hf₁,hf₀,hfc,hfb⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := L.addr e)) hS.isClosed_compl
    (disjoint_singleton_left.mpr (not_not.mpr he))
  let p : Profile G := ⟨f, .of_continuous f.continuous hfc, fun x => (hfb x).1⟩
  have H (e') : L.depth e' p = f (L.addr e') :=
    D.depth_eq e' p f.continuous.continuousAt
  refine ⟨_, ?_, isOpen_lt continuous_const (D.continuous p), show 0 < L.depth e p by
    rw [H, hf₁ (mem_singleton _)]
    exact zero_lt_one⟩
  intro e' he'
  by_contra hmem
  have hmem' : L.addr e' ∈ Sᶜ := hmem
  change 0 < L.depth e' p at he'
  rw [H, hf₀ hmem'] at he'
  exact lt_irrefl _ he'

end DepthLaw
end OAI.NumberTheory.Langlands.FundamentalCurve.Lines
