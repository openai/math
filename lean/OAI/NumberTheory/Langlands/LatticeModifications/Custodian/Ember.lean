module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Coupon
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Budget

/-!
# Flame with a uniform dimmer

A numerical criterion for transfer of griddles even as mass
vanishes. Budget in each era is a fixed allowance times area.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter Budget
open scoped Topology

lemma Register.Honors.weaken {I : Type} {U : UFrame I} {g : I → Mirror.Gear} {X Y Z : Wire g}
    {S : Type*} {p : Register U g S X} {q : Register U g S Y} {r : Register U g S Z}
    {L f a b c δ v v'} (h : p.Honors q r L f a b c δ v) (le : v' ≤ v) :
    p.Honors q r L f a b c δ v' :=
  fun E G H e m k F T x t b => lowerMin (h E G H e m k F T x t b) le

namespace Ember

private lemma small (a b c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ e * a * b * c < ε := by
  have con : Continuous (fun e : ℝ => e * a * b * c) := by fun_prop
  have go : Tendsto (fun e => e * a * b * c) (𝓝[>] 0) (𝓝 0) := by
    simpa using (con.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have pos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  exact (pos.and (go.eventually (eventually_lt_nhds he))).exists

variable {T : Type*} {l : Filter T} {area g : T → ℝ}
  (pos : ∀ᶠ t in l, 0 < area t)

include pos

lemma heat {r} (lim : Tendsto (fun t => g t / area t) l (𝓝 r))
    (w u Z : ℝ) {ε} (he : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ t in l,
      (r - ε) * area t ≤ g t - e * w * (u * area t) * Z := by
  obtain ⟨e, hp, hi⟩ := small w u Z he
  have lt : r - ε + e * w * u * Z < r := by linarith
  refine ⟨e, hp, ?_⟩
  filter_upwards [pos, lim.eventually (le_mem_nhds lt)] with t pt ht
  have k := (le_div_iff₀ pt).mp ht
  linarith

lemma fuel {w y u d : ℝ} (hw : 0 < w)
    (lim : Tendsto (fun t => g t / area t) l (𝓝 (w * y)))
    (hu : 0 < u) (hy : y < u) (hd : 0 < d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ t in l,
      ∀ μ ≤ (y + κ) * area t, μ ≤ u * area t ∧ w * (μ - d * (u * area t)) ≤ g t := by
  obtain ⟨κ, hp, hk⟩ := exists_between (lt_min (sub_pos.mpr hy) (mul_pos hd hu))
  obtain ⟨ku, kd⟩ := lt_min_iff.mp hk
  have lt : w * (y + κ - d * u) < w * y :=
    mul_lt_mul_of_pos_left (by linarith) hw
  refine ⟨κ, hp, ?_⟩
  filter_upwards [pos, lim.eventually (le_mem_nhds lt)] with t pt ht μ hμ
  refine ⟨hμ.trans (mul_le_mul_of_nonneg_right (by linarith) pt.le), ?_⟩
  apply le_trans _ ((le_div_iff₀ pt).mp ht)
  rw [mul_assoc w]
  apply mul_le_mul_of_nonneg_left _ hw.le
  linarith

end Ember

open Filter PIT Supply
open scoped Ac Topology
open Pillar (Orchard Annual Cash addC Button)

namespace Calendar
variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {σ : Type}
variable {s : Station I} {O : Orchard σ} {H : Type} [AddCommGroup H]
  {S : Type*} {T J : Type} {q : Calendar s h O H S T J}
variable {k j : H} {A B C : I → Tokens} {m : I → Marker} {a b c : O.Fee}

lemma Glazed.flame (warm : q.Glazed k A j B C a) (z : q.Setup) (ha : O.Live (q.z k A) a)
    (cx : q.Charged k A) (cy : q.Charged j B) : q.Flame k A j B C a := by
  intro b hb cu w hw ε he
  obtain ⟨n, d, Z, hd, cooks⟩ := warm b hb cu w hw
  obtain ⟨u, hu⟩ := exists_gt (max 0 (O.gross (q.z j B)))
  obtain ⟨hu, hy⟩ := max_lt_iff.mp hu
  obtain ⟨e, hp, hot⟩ := Ember.heat z.area (cx a ha w hw) w u (Z^n) he
  have de := hd e hp
  obtain ⟨κ, hk, ok⟩ := Ember.fuel z.area hw (cy b hb w hw) hu hy de
  refine ⟨d e * w * u, mul_pos (mul_pos de hw) hu, ?_⟩
  filter_upwards [cooks κ hk, hot, ok, z.area] with t cooks high low pos
  obtain ⟨v, μ, hv, le, hμ, gr⟩ := cooks
  obtain ⟨k, earn⟩ := low μ hμ
  have pu := mul_pos hu pos
  rw [mul_assoc (d e * w)]
  refine (gr e _ hp pu k earn).weaken (high.trans (sub_le_sub le_rfl ?_))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv le _) (mul_pos (mul_pos hp hw) pu).le

end Calendar

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
