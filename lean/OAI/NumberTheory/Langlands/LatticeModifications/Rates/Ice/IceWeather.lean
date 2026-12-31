module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ice.IceSite
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ice.IceGeometry
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth
import OAI.NumberTheory.Langlands.LatticeModifications.Sizes
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool

/-!
# Icing: eventual criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ice

open CategoryTheory.Langlands

open FieldSetup Scope Quake MGL EN Real Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}


private lemma coarse_lim (W : ℝ) :
    ∀ᶠ m in comap Micro.M atTop, W ≤ m.coarse := by
  apply all_big
  intro I T m hm
  growth unfold [Micro.coarse,Micro.bandwidth] [hm.scale]

private lemma fee :
    ∀ᶠ m in comap Micro.M atTop, (rawCap m)⁻¹ ≤ m.lg ^ (-50000 : ℝ) := by
  apply all_big
  intro I T m hm
  growth unfold [rawCap] [hm.scale]

private lemma iceMath {duration c loss : ℝ} (hd : 0 < duration)
    (hc : 0 < c) (hl : 0 < loss)
    (h : 16*c ≤ duration * loss) (L : ℝ) (x : Chip) :
    ∀ᶠ m in comap Micro.M atTop, ∀ u > 0, IceMath m L x loss (u*c) u (u*duration) := by
  have lg : Tendsto Micro.lg (comap Micro.M atTop) atTop :=
    tendsto_log_atTop.comp tendsto_comap
  have cap : Tendsto rawCap (comap Micro.M atTop) atTop :=
    tendsto_exp_atTop.comp (tendsto_sqrt_atTop.comp lg)
  filter_upwards [
    ((tendsto_pow_atTop (n := 10) (by decide)).comp lg).eventually (eventually_ge_atTop 2),
    cap.eventually (eventually_ge_atTop x.width), cap.eventually (eventually_ge_atTop L),
    cap.eventually (eventually_ge_atTop c),
    cap.inv_tendsto_atTop.eventually (ge_mem_nhds hc),
    Micro.lg_charge (20:ℕ) 0.0001 1 (by norm_num),
    Micro.lg_charge (100:ℕ) 0.001 1 (by norm_num),
    ((tendsto_pow_atTop (n := 10) (by decide)).comp cap).inv_tendsto_atTop.eventually
      (ge_mem_nhds hl),
    ((tendsto_pow_atTop (n := 3) (by decide)).comp cap).eventually (eventually_ge_atTop duration),
    fee] with m h2 hx hL hcap clo p20 p100 ll dd fee u hu
  have lo : u / rawCap m ≤ u*c := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left clo hu.le
  rw [one_mul, rpow_natCast] at p20 p100
  refine ⟨h2,hx,hL,
    ⟨hu,lo,mul_le_mul_of_nonneg_left hcap hu.le⟩,
    exp_le_exp.mpr p20, ?_, ?_,mul_pos hu hd, ?_, ?_, ?_⟩
  · rw [super, pot, ← exp_neg, mul_comm]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg p100)) hu.le
  · rwa [one_div]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right dd hu.le
  · linarith [mul_le_mul_of_nonneg_left h hu.le]
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left fee hu.le

private lemma duration (S : FieldSetup F) {C} (hc : IsCompact C) :
    ∃ k > 0, ∀ t ∈ C, ∀ u g, 0 < u → 0 < g →
      Duration S t (u*g) (u*(g*k)) := by
  obtain ⟨d, hd⟩ := hc.exists_bound_of_continuousOn S.clock.continuous_speed.continuousOn
  let a := exp 1 * max 1 d
  have p : 0 < a := by unfold a; positivity
  refine ⟨a⁻¹, inv_pos.mpr p, ?_⟩
  intro t ht u g hu hg
  refine ⟨by positivity, by positivity, fun i => ?_⟩
  have hh : S.clock.speed (S.dial t none).color i ≤ max 1 d :=
    (le_abs_self _).trans
      ((norm_le_pi_norm (S.clock.speed t) _).trans ((hd t ht).trans (le_max_right _ _)))
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [mul_assoc (_ * _) (exp 1)]
  change u * (g*a⁻¹) * a ≤ u*g
  rw [mul_assoc, inv_mul_cancel_right₀ p.ne']

private lemma warm [HaveTrajectory] (l : S.Scope p) (s n B) {J} (hJ : IsCompact J) :
    ∀ᶠ m in comap Micro.M atTop, ∀ t, ‖t‖ ≤ B → Warm l s n J m t := by
  obtain ⟨c,_,h⟩ := l.heights.site_bound B n hJ
  filter_upwards [coarse_lim c] with m hm t ht q ho x hx hl j r
  exact ⟨l.kinematics.song_sane x (subset_closure ho) m j r,
    (h _ hx hl ht _ _ _).mono hm⟩

variable [HaveLocale] [HaveTrajectory] [GenericKit.{0}]
  {K : LabelKit} {A : RateAtlas K} (f : Fleet A p)

def Weather (l : S.Scope p) (n : ℕ) (B : ℝ) (U : Set l.J) : Prop :=
  ∀ (a : S.QuakeShape) (s : Bool) (T : Set S.clock.Color), IsCompact T →
    (∀ t ∈ T, Ordered p a s t) → ∀ k : ℕ,
    ∃ big > 0, ∃ b > 0, ∀ L : ℕ, ∃ j > 0,
    ∀ (x : Chip) (g : ℝ), 0 < g → ∀ (N : ℕ), 0 < N → ∀ c > 0,
      c * N ≤ j * g * x.width → ∀ J, IsCompact J →
      ∀ᶠ m in comap Micro.M atTop,
        ∀ {q : l.Quake}, q.shape = a → ∀ (hk : k < m.trunc), ∀ t ∈ T, ‖t‖ ≤ B →
        ∀ u > 0, ∀ v, ∀ {τ : Type} [Fintype τ] (P : τ → SeedPatch q s) (M : Bool),
          Fintype.card τ ≤ N →
          (∀ i, ((P i).root.center.string s).Bounded n) →
          (∀ i, (P i).Clings u v (u*g)) →
          Grounds U (big * m.rowScale true) (4*(b * m.rowScale true)) L J m M P →
          ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
            [LocalCore C] [SemTensor C] [TailTensor C]
            (D : Vox A p C), f.has D →
          D.Cold x m (m.coldBank ⟨k,hk⟩ M) P t u v (u*c)

lemma weather [VelocityKit.{0}] (rig : f.Rigorous) (air : f.Feedback) (hp : f.PriceLaw)
    (snow : SnowLaw l f.tuner) (n : ℕ) (B : ℝ) :
    ∃ U, 1 ∈ U ∧ IsCompact U ∧ Weather f l n B U := by
  obtain ⟨U,hu,hU,h⟩ := snow n B
  refine ⟨U,hu,hU,?_⟩
  intro a s T hT ho k
  obtain ⟨big,hbig,η,hη,b,hb,week⟩ := h a s T hT ho
  obtain ⟨r,rp,time⟩ := duration S hT
  refine ⟨big,hbig,b,hb,fun L => ?_⟩
  have hfac := Coal.factor_pos S.clock k
  refine ⟨r * Coal.factor S.clock k * η / (L + 1) / 16, by positivity, ?_⟩
  intro x g hg N hn c hc hpay J hJ
  let colors : ℝ := N * (L + 1)
  have hp' : 0 < colors := by unfold colors; positivity
  let loss := Coal.amount S.clock k x colors * η
  have hl := mul_pos (Coal.amount_pos S.clock k x hp') hη
  have e : 16*c ≤ g*r * loss := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn)
    unfold loss Coal.amount colors
    field_simp at hpay ⊢
    linarith
  filter_upwards [week J hJ, warm l s n B hJ, hp.raw S.chassis, air S.chassis x,
    iceMath (mul_pos hg rp) hc hl e colors x] with m ww hw raw onair math
  intro q eqn hk t ht hb u hu v τ _ P M hN htier hc G C _ _ _ _ _ _ _ D hd
  subst a
  have ct : (Fintype.card τ : ℝ)*L + 1 ≤ colors := by
    unfold colors
    rw [mul_add,mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity))
      (by exact_mod_cast hn)
  intro I _ card
  exact G.cold (k := ⟨k,hk⟩) (hw t hb) (ww.2 t ht hb) ww.1 raw (ho _ ht) htier hc ct (math u hu) rfl
    (time t ht u g hu hg) hd (rig.consistent hd) (onair hd) card

variable [VelocityKit.{0}] (rig : f.Rigorous) (air : f.Feedback) (price : f.PriceLaw)
  (snow : SnowLaw l f.tuner)

include rig air price snow

theorem icing : Icing (fun D => f.has D) l := by
  intro n B
  obtain ⟨U,h1,hU,w⟩ := weather f rig air price snow n B
  obtain ⟨hood,hood1,G⟩ := local_scene h1 hU
  refine ⟨hood,hood1,?_⟩
  intro a s T hT ht x k N g hg
  obtain ⟨big,hbig,b,hb,wk⟩ := w a s T hT ht k
  obtain ⟨L,gk⟩ := G big hbig b hb
  obtain ⟨j,hj,rule⟩ := wk L
  have hx := x.width_pos
  refine ⟨j * g * x.width / ((N+1 : ℕ) : ℝ), by positivity, ?_⟩
  intro c hc r V hV
  filter_upwards [gk n r V hV,
    rule x g hg (N+1) (Nat.succ_pos _) c hc.1 ((lt_div_iff₀ (by positivity)).mp hc.2).le
      _ (S.levels.isCompact r)] with m grounds cold
  intro q e hk t ht norm u hu v τ _ P hN shelter cling apart M many _ _ _ _ _ _ _ _ D h _ _ card
  exact cold e hk t ht norm u hu v P M (Nat.le_succ_of_le hN)
    (fun i => (shelter i).tier) cling (grounds P shelter apart M many) D h card

theorem icingPlus : IcingPlus (fun D => f.has D) l := by
  intro a s T hT ht n k K hc ho
  obtain ⟨B,hB⟩ := hT.exists_bound_of_continuousOn (continuousOn_id)
  obtain ⟨U,h1,hU,w⟩ := weather f rig air price snow n B
  obtain ⟨big,hbig,b,hb,wk⟩ := w a s T hT ht k
  obtain ⟨L,gk⟩ := full_scene h1 hU (K := K) ⟨hc,ho⟩ hbig hb
  obtain ⟨j,hj,rule⟩ := wk L
  refine ⟨j,hj,?_⟩
  intro x g hg N c cp small hn V hV Feet
  obtain ⟨J,hJ,hgk⟩ := gk V hV Feet
  filter_upwards [hgk, rule x g hg N hn c cp small J hJ] with m grounds cold
  intro q e hk t ht u hu v τ _ P hN feet reads tier cling distinct _ _ _ _ _ _ _ _ D h _ _ card
  exact cold e hk t ht (hB _ ht) u hu v P true hN tier cling (grounds P feet reads distinct)
    D h card

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ice
