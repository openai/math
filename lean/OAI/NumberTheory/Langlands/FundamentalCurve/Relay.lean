module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Short
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Below
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Subdivide
public import OAI.NumberTheory.Langlands.FundamentalCurve.LongView

/-!
# Reduction of propagation to a relay estimate

We use one estimate also for generic zero (via long windows).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Ground Scores Pattern Filter Topology TimeGroup
open scoped Ac

variable {G : Ground} [G.Places] {A : Arena G} {M : Type}

namespace Scores

/-- Far packet zero: image length is negligible on the `C` windows. -/
def Gone (s : Scores A M) (γ : Ultrafilter G.Far)
    (f : G.Z → G.Z → M) (C : Pattern G.Z) : Prop :=
  ∀ b, 0 < C b → Tendsto (fun i : G.Far =>
    s.q (A.inc i.pt) (i.duration b * C b) (f (b / i.jump) 1)) γ (𝓝 0)

variable [AddCommGroup M]

/-- Comparison on a far packet: difference with the fixed arrow has
normalized image length ultimately bounded by ε times window duration
(i.e. score q bounded by ε). -/
def CloseFar (s : Scores A M) (γ : Ultrafilter G.Far)
    (f : G.Z → G.Z → M) (m : M) (H : Pattern G.Z) (ε : ℝ) : Prop :=
  ∀ b, 0 < H b → ∀ᶠ i : G.Far in γ,
    s.q (A.inc i.pt) (i.duration b * H b) (f (b / i.jump) 1 - m) ≤ ε

/-- Relay estimate. Suppose the operator is gone on the far packet
for `C`, and close to the fixed arrow on the far packet for `H`.
If `H` fits in `C` by erosion through duration v at χ, then the
fixed arrow has small window score there. -/
def Relay (s : Scores A M) (γ : Ultrafilter G.Far)
    (f : G.Z → G.Z → M) : Prop :=
  ∀ (C H : Pattern G.Z), C.IsProfile → H.IsProfile → H ≠ 0 →
    s.Gone γ f C → ∀ (m : M), s.Strict m →
    ∀ ε : ℝ, 0 < ε → s.CloseFar γ f m H ε →
    ∀ χ (v : ℝ), 0 < v →
    (H ≤ C ∨ ∃ B, Guard H B C ∧ ENNReal.ofReal v ≤ G.duration B χ) →
      s.q (A.inc χ) v m ≤ ε

variable {s : Scores A M} [s.Laws] {γ : Ultrafilter G.Far}
  {f : G.Z → G.Z → M}

theorem Short.thin (h : s.Short γ f) (e : s.Eligible f)
    (a) {ε} (he : 0 < ε) :
    ∀ᶠ H in thin a, s.CloseFar γ f (f a 1) H ε := by
  obtain ⟨c, hc, n⟩ := h.near e a he
  filter_upwards [thin_carrier n, thin_height a hc] with H n k b hb
  filter_upwards [n (mem_carrier hb)] with i hi
  exact (s.q_mono (((e.strict _ _).sub (e.strict _ _)).strictAt _)
    (mul_le_mul_of_nonneg_left (k _).le (i.duration_pos _).le)).trans hi.le

namespace Relay

variable [G.LambdaRules] [CylRules G.K] (r : s.Relay γ f) (h : s.Short γ f) (e : s.Eligible f)
include r h e

theorem reached {C : Pattern G.Z} (p : C.IsProfile) (g : s.Gone γ f C) (a χ)
    (v : ℝ) (hv : 0 < v)

    (z : 0 < C a ∨ ENNReal.ofReal v < G.D C a 1 χ) :
    s.q (A.inc χ) v (f a 1) = 0 := by
  have n : ∀ᶠ H in thin a, H ≤ C ∨ ∃ B,
      Guard H B C ∧ ENNReal.ofReal v ≤ G.duration B χ := by
    rcases z with z|z
    · exact (thin_margin p.cutoff.continuous z).mono fun _ k => .inl k.le
    · obtain ⟨B, -, -, hz, u⟩ := exists_profile_thin p.cutoff.continuous z
      exact u.mono fun _ k => .inr ⟨B, k, hz.le⟩
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense ?_)
    (s.q_nonneg _ ((e.strict _ _).strictAt _))
  intro ε he
  obtain ⟨H, ⟨p', ne⟩, k, u⟩ := ((frequently_thin_profile a).and_eventually
    (n.and (h.thin e a he))).exists
  exact r C H p p' ne g _ (e.strict _ _) ε he u χ v hv k

variable [G.Top] [A.Top] [s.LongView]

theorem tests {F : Pattern G.Z} (hc : F.IsCutoff)
    (d : ∀ a, s.FarImage γ f F a) :
    G.Tests s.nu F f := by
  have gone {C} (m : C.Margin F) : s.Gone γ f C :=
    fun b hb => d b _ hb (m _ (mem_carrier hb))
  intro x y
  let a := x / y
  have e' : f x y = s.tr y (f a 1) := by simpa [a] using e.equivariant a 1 y
  constructor
  · intro ha
    have env : (single a 0).Envelope F :=
      ⟨hc, by rintro z (rfl : z = a); simpa⟩
    obtain ⟨C, p, u, m⟩ := env.profile_between
    have z := u.margin.pos (x := a) rfl
    obtain ⟨χ⟩ : Nonempty G.Pt := inferInstance
    have l := s.tendsto_rank ((e.strict a 1).strictAt (A.inc χ))
    have eq := tendsto_nhds_unique l
      (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun v hv =>
        (r.reached h e p (gone m.margin) a χ v hv (.inl z)).symm))
    rw [e', s.rank_eq_zero.mp eq, s.tr_zero]
  · intro χ
    suffices DEP : (G.D F a 1 (y•χ) : EReal) ≤ s.nu (y•χ) (f a 1) by
      have dx : x = a * y := (div_mul_cancel x y).symm
      rw [e', nu, s.depth_tr _ _ (e.strict _ _).rat, ← A.inc_smul]
      have k := D_right F a 1 y χ
      rw [← dx, one_mul] at k
      rw [k, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left (scale_pos _).le]
      exact mul_le_mul_of_nonneg_left DEP (by exact_mod_cast (scale_pos y).le)
    by_contra! lt
    obtain ⟨v, hv, hv'⟩ := EReal.exists_between_coe_real lt
    have hp : 0 < v := by exact_mod_cast ((e.strict a 1).ok _).trans_lt hv
    have hl : ENNReal.ofReal v < G.D F a 1 (y•χ) := by
      rwa [← EReal.coe_ennreal_lt_coe_ennreal_iff,
        EReal.coe_ennreal_ofReal, max_eq_left hp.le]
    obtain ⟨C, p, m, z⟩ := exists_profile_below_D hc.continuous hl
    exact hv.not_ge ((s.q_zero_iff ((e.strict a 1).strictAt _) hp).mp
      (r.reached h e p (gone m) _ _ _ hp (.inr z)))

end Relay
end Scores

namespace Wires.Denoms

variable {k : Type} [Field k] {W : Wires A k} [W.Laws] [W.LongView]
  {D : W.Denoms} [D.Laws] [G.LambdaRules] [G.CalibrationRules] [CylRules G.K] [G.Top] [A.Top]

theorem horizon_of_relay {γ} (H : D.HasShort γ)
    (hr : ∀ {X Y : W.C} {f : G.Z → G.Z → Mor X Y}, D.Flat f → W.score.Relay γ f) :
    D.Horizon γ := by
  constructor
  intro X Y f F hf c
  have e := hf.eligible
  refine ⟨fun h => h.far H.escape c.continuous, e.weak, fun cl => ?_⟩
  obtain ⟨V, p, h⟩ := hf
  apply ((W.embeds_wr V p).tests (fun _ _ => (e.strict _ _).rat)).mp
  apply (hr h.flat).tests (h.flat.short H) h.eligible c
  intro a b hb hb'
  have fa := e.extend_far c.continuous (cl (a := a) (hb.trans hb')) _ hb hb'
  simpa only [(W.whisker V p).q _ ((e.strict _ _).strictAt _), zero_mul]
    using fa.mul_const (W.size V)

end Wires.Denoms
end OAI.NumberTheory.Langlands.FundamentalCurve
