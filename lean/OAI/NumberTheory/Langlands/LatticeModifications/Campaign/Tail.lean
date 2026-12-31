module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Cost

/-!
# Toll bridge — rank tail and richness

From lag have full (except arbitrarily small lowering) coverage by buying
a whole sold set of poles. Apply this:

* to cofinal positive requests, giving richness;
* to one request with a covered baseline. For sharpness here, after securing
  the dispatch, allow arbitrarily deep probing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Filter Topology Set

variable {I : Type*} {S : I → Type*} {U : UFrame I}
  {X D : Type} {A : Type*}

open Sampling

variable {J F : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
  {G : Plaques J D}

variable [SMul J X]
variable [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
  {P : Surface (U.Sky S) A} {W : Wharf P X D F}
  {p : Port G X F}


/-- Supply with control on total dispatch cost. -/
def Port.Sells (p : Port G X F) (area : F → ℝ) (r : ℕ) (ω : ℝ) :=
  ∀ μ > 0, ∀ cap > ω,
    ∃ ξ c d j M, p.Cleared μ ξ c d j M ∧ Budget (fun i => area (M i).foot) (cap / j ^ r)

namespace Wharf

variable {area : F → ℝ} {r : ℕ} {K ω : ℝ}
  (bank : W.Bankable p area r K) (sell : p.Sells area r ω)
  {h g : D → X → ℝ} {t : ℝ} (hc : Capped h) (ht : 0 ≤ t)
  {y : A} (hy : W.registry.Strikes P y g)

omit [Lattice A] [Ranked A] [Lowers A] [OrderBot A] in
private lemma rate_eq (K u cap R : ℝ) {j : ℝ} (hj : 0 < j) (hR : 0 < R) (r : ℕ) :
    K * ((u*j*R) / R) ^ r * (cap / j ^ r) = K * u ^ r * cap := by
  rw [mul_div_cancel_right₀ _ hR.ne',mul_pow]
  field_simp


include bank sell hc ht hy

lemma TollLaw.offer (law : W.TollLaw p h g t)
    {ε cap u : ℝ} (he : 0 < ε) (hw : ω < cap) (hu : t < u) :
    ∃ a, W.registry.Strikes P (a ⊔ y) (fun z x => h z x - ε) ∧
      TailLE a ⊥ (K * u ^ r * cap) := by
  obtain ⟨H,hH⟩ := hc
  obtain ⟨μ,mp,tu⟩ := law ε he
  obtain ⟨ξ,c,d,j,M,cM,budget⟩ := sell μ mp cap hw
  have dp := cM.c_pos.trans cM.lt
  have jp := cM.j_pos
  obtain ⟨R,hR,hi⟩ : ∃ R, d ≤ R ∧ ∀ z x, h z x - μ + t*j*R ≤ u*j*R := by
    use max d (H / ((u-t)*j)), le_max_left ..
    intro z x
    have hh := (div_le_iff₀' (mul_pos (sub_pos.mpr hu) jp)).mp
      (le_max_right d (H / ((u-t)*j)))
    linarith [hH z x]
  have rp := dp.trans_le hR
  have up := ht.trans_lt hu
  obtain ⟨a,pay,tail,-⟩ := bank.pledge (g := g) M cM.honest budget rp (by positivity) hi
  rw [rate_eq _ _ _ _ jp rp] at tail
  exact ⟨a,tu _ _ _ _ _ cM R hR _ (hy.up le_sup_right)
    (fun i => (pay i).up le_sup_left),tail⟩


/-- Sharp tail at one sticker, relative to **any** baseline cover. -/
theorem TollLaw.tail (rich : P.Rich (W.registry.country U)) (law : W.TollLaw p h g t) :
    TailLE (W.registry.bid P h) y (K * t ^ r * ω) := by
  refine tail_of_lower (Registry.bid_finite_tail rich hc) fun ε e => ?_
  intro s hs
  let f v := s * (K * (t+v) ^ r * (ω+v))
  have l : Tendsto f (𝓝[>] 0) (𝓝 (s * (K * t ^ r * ω))) := by
    simpa [f, ContinuousWithinAt] using (show Continuous f by unfold f; fun_prop).continuousWithinAt
      (s := Ioi (0:ℝ)) (x := 0)
  apply ge_of_tendsto l
  filter_upwards [self_mem_nhdsWithin] with v hv
  change 0 < v at hv
  obtain ⟨a,sa,ta⟩ := law.offer bank sell hc ht hy e (lt_add_of_pos_right ω hv)
    (lt_add_of_pos_right t hv)
  have tax := tailLE_sup_self.mpr (ta.le le_rfl (bot_le (a := y)))
  exact (tax.le ((Registry.lower_bid_le rich hc e.le).mpr sa) le_rfl) s hs

omit bank sell hc ht hy

/-- If we can pursue every positive constant level to within one from the zero
baseline, with no uniformity required, we can afford the domain. -/
theorem Bankable.rich_of_toll (bank : W.Bankable p area r K) (sell : p.Sells area r ω)
    (works : ∀ k > 0, ∃ t ≥ 0, W.TollLaw p (fun _ _ => k) 0 t) :
    P.Rich (W.registry.country U) := by
  apply bank.rich
  intro c
  obtain ⟨k,hk⟩ := exists_gt (max (c + 1) 0)

  obtain ⟨kc,kp⟩ := max_lt_iff.mp hk
  obtain ⟨t,ht,law⟩ := works k kp
  obtain ⟨a,h,-⟩ := law.offer bank sell (.const k) ht (y := ⊥)
    (Registry.strikes_free le_rfl) zero_lt_one (lt_add_one ω) (lt_add_one t)
  exact ⟨_,((Registry.strikes_const _).mp h).down fun _ _ => (lt_sub_iff_add_lt.mpr kc).le⟩

end Wharf

namespace Port
variable {area : F → ℝ} {r : ℕ} {ω : ℝ} {wt : PlaqueRoot G → ℝ}

omit [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D] [SMul J X] in
lemma slack {cap : ℝ} (hc : ω < cap) : ∃ e : ℝ, 0 < e ∧ (1 + e) * ω < cap := by
  have c : Continuous fun e => (1 + e) * ω := by fun_prop
  have h : (1+0) * ω < cap := by simpa
  exact ((show ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e from self_mem_nhdsWithin).and
    (c.continuousWithinAt.eventually (gt_mem_nhds h))).exists

/-- Supply from sellability and any canvas. -/
lemma sells_of_canvas (one : ∀ x : X, (1 : J) • x = x)
    (sell : p.booth.Sellable p.depth wt r ω)
    {ok good : Bill X D F → Prop}
    (hon : ∀ b, ok b → p.honest b)
    (canvas : ∀ c, Canvas p.booth p.bounded wt area ok good c) :
    p.Sells area r ω := by
  intro μ mp cap hc
  obtain ⟨ε,e,s⟩ := slack hc
  obtain ⟨c,d,low,cd,cv,dv,sold⟩ := sell μ mp ε e μ⁻¹
  obtain ⟨j,jp,js⟩ := (eventually_mem_nhdsWithin.and sold).exists
  obtain ⟨M,o⟩ := dispatch_of_canvas one (canvas c) js jp s zero_lt_one
  exact ⟨μ,c,d,j,M,
    ⟨mp,le_rfl,low.le,cd,cv,dv,jp,o.dispatch,o.safe,o.sel,fun i => hon _ (o.ok' i)⟩,
    o.cost⟩

end Port
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
