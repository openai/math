module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.BaseHeight
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Budget
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.RadiusLifting
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Palette
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

/-!
# High-level stock

Uniform slope over higher levels. The nonarchimedean step
uses the annular radius lifting result.

At a given level the control even on offsets is quite uniform:
sampled strands satisfy estimates for any function on the
cover, with offset allowed to depend on the function.
This gives all we need for coefficient extraction.

Cost bookkeeping; some adaptation from CompositeHeights.Palette.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

open MarkedSystems Arith Real LaurentSeries

variable {A G G₀ : Type} [CommRing A] {m : Option (Sheet A)}
  {C : PuncturedLineData A} {c : A} {b : A →+* qbar}

@[expose] public section

def levy (v : Town) (n : ℕ) := fee v ((n : qbar)⁻¹)

lemma levy_nn (v : Town) (n : ℕ) : 0 ≤ levy v n := toll ..

lemma abv_count {v : Town} (h : v.base = none) (n : ℕ) : v.abv n = n := by
  rw [← Emb.norm_cHom, map_natCast]
  rw [h]; exact Complex.norm_natCast n

lemma levy_arch {v : Town} {n : ℕ} (pos : 0 < n)
    (h : v.base = none) : levy v n = 0 := by
  rw [levy,fee,map_inv₀,abv_count h,max_eq_left,log_one]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast pos)

lemma levy_fin {v : Town} {n : ℕ} (pos : 0 < n)
    (h : v.base ≠ none) : levy v n = -log (v.abv n) := by
  rw [levy,fee,map_inv₀,max_eq_right, log_inv]
  rw [one_le_inv₀ (v.abv.pos (Nat.cast_ne_zero.mpr pos.ne'))]
  exact (v.isNonarchimedean h).apply_natCast_le_one (by simp) (by simp)

lemma levy_mul (v : Town) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    levy v (m*n) = levy v m + levy v n := by
  by_cases h : v.base = none
  · rw [levy_arch (by positivity) h, levy_arch hm h, levy_arch hn h, add_zero]
  rw [levy_fin (by positivity) h, levy_fin hm h, levy_fin hn h, Nat.cast_mul,map_mul,
    log_mul (v.abv.pos (Nat.cast_ne_zero.mpr hm.ne')).ne'
      (v.abv.pos (Nat.cast_ne_zero.mpr hn.ne')).ne']
  ring

lemma budget_toll (x : qbar) : Emb.Budget (fun v => fee v x) (height x) :=
  CompositeHeights.budget_fee x

lemma budget_levy {n : ℕ} (pos : 0 < n) : Emb.Budget (fun v => levy v n) (log n) := by
  apply (budget_toll (n:qbar)⁻¹).mono
  rw [height_inv]
  -- Compare also OAI.NumberTheory.Transcendence.PeriodRelations.Freq.Tuner.height_int.
  refine le_of_eq ?_
  rw [← Int.cast_natCast n (R := qbar), height_intCast]
  have : (1 : ℝ) ≤ n := by exact_mod_cast pos
  simp [this]

/-- Height budget (pointwise in the base sample). -/
def pot (C : PuncturedLineData A) (c : A) (T : Finset A) (b : A →+* qbar) :=
  1 + ∑ y ∈ T, height (b y) + ∑ y ∈ C.holes, height (b (c - y))

lemma budget_basic (C : PuncturedLineData A) (c : A) (T : Finset A) (b : A →+* qbar) :
    Emb.Budget (fun v => start T b v + chord C c b v) (pot C c T b) := by
  unfold start chord pot
  refine ((Emb.budget_arch zero_le_one).add (.sum (fun _ _ => budget_toll _))).add
    (.sum fun y _ => ?_)
  simpa only [height_inv,map_sub] using budget_toll (b c - b y)⁻¹

lemma rate_nn {T : Finset A} {v : Town} : 0 ≤ rate m C c T b G v :=
  add_nonneg bill_nn (toll ..)

lemma budget_rate (m : Option (Sheet A)) (C : PuncturedLineData A) (c : A)
    (T : Finset A) (b : A →+* qbar) (G : Type) [Nonempty G] [Finite G] :
    Emb.Budget (rate m C c T b G) (pot C c T b + log (Nat.card G)) :=
  ((budget_basic C c T b).of_le (fun _ => bill_nn (m := m)) (fun _ => bill_le)).add
    (budget_levy Nat.card_pos)

end

variable [Group G] [Group G₀]
  {F : Torsor C.B G} {L : Torsor C.B G₀}
  {e f : ℕ+} {d s : Site C c → ℝ}

lemma Stores.rich (h : Stores m c F e d) (nn : ∀ i, 0 ≤ d i) (y : F) :
    ∃ (M : ℕ) (T : Finset A), ∀ (i : Site C c),
      ∀ {p}, i.Strands m F e p → ∀ {x : i.field}, Deep (d i) x →
        ‖here (p y) x‖ ≤ exp (M * (i.basic T + depth x)) := by
  let I := Σ i : Site C c, {p // i.Strands m F e p} × {x : i.field // Deep (d i) x}
  let W := tasting (fun j : I => j.1) (fun j => j.2.2.val)
    (fun j => (nn _).trans j.2.2.property.le_depth)
  let ev (j : I) := (h.floats j.1 j.2.1.property).atPt j.2.2.property
  have paid : Paid W.purse (fun j => ev j y) := by
    refine Paid.integral ev ?_ (Algebra.IsIntegral.isIntegral (R := C.B) y)
    intro a
    obtain ⟨M,T,k⟩ := h.cost a
    refine ⟨_, W.scale (W.ok T) M, fun j => ?_⟩
    dsimp only [W]; rw [tasting_base]
    exact k j.1 j.2.1.property j.2.2.property
  obtain ⟨a,ha,k⟩ := paid
  obtain ⟨M,T,_,g⟩ := ha.2
  refine ⟨M,T,fun i p hp x hx => ?_⟩
  let j : I := ⟨i,⟨p,hp⟩,⟨x,hx⟩⟩
  apply (k j).trans
  rw [exp_le_exp]
  apply (g j).trans
  dsimp only [W]; rw [tasting_base]

public lemma Stores.rich_coeff (h : Stores m c F e d) (nn : ∀ i, 0 ≤ d i) (y : F) :
    ∃ (M : ℕ) (T : Finset A), ∀ (i : Site C c) {p}, i.Strands m F e p →
      ∀ {a}, d i ≤ a → ∀ j : ℤ,
        ‖(p y).coeff j‖ ≤ exp (M * (i.basic T + a) + a * j) := by
  obtain ⟨M,T,k⟩ := h.rich nn y
  refine ⟨M,T,fun i p hp a ha j => ?_⟩
  refine reads_extract (averaging i.v) (lt_add_one a)
    (fun t => M * (i.basic T + t)) (by fun_prop) ?_ j
  intro x hx _
  exact ⟨h.floats i hp y (hx.mono ha), k i hp (hx.mono ha)⟩

variable [Algebra ℚ A] [Algebra.Smooth ℚ A] [Finite G]
  {p : ℕ}

/-- Higher-level transition at cost twice the kernel levy,
measured at the low pitch. -/
lemma Stores.lift [Fact (Nat.Prime p)] [Puiseux.RootLaw] (h : Stores m c L f d)
    {r : G →* G₀} (ρ : TorsorMap r F L) (hg : IsPGroup p r.ker)
    (n : ℕ+) (he : Pitch C c G (f*n))
    (le : ∀ i, (d i + 2 * levy i.v (Nat.card r.ker)) / n.val ≤ s i) :
    Stores m c F (f*n) s := by
  have shift i : d i / n.val ≤ s i :=
    le_trans (by gcongr; exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (levy_nn ..))) (le i)
  obtain ⟨_,_,_,tiny⟩ := cellar m F he
  refine ⟨tiny.exists_strand, ?_, ?_⟩
  · intro i q hq
    obtain ⟨t,ht⟩ := h.exists_strand i
    have eq := Thread.unique hq (Thread.expand ht n)
    by_cases arch : i.v.base = none
    · apply arch_lift (R := C.B) arch
      rw [eq]
      exact fun a => ((h.floats i ht).expand n).mono (shift i) _
    have := completedAt.isUltrametricDist arch
    have := CompositeHeights.countable_cage C
    apply (floatsAll_lift hg ρ (n := n) (DFunLike.congr_fun eq)
      (h.floats i ht) (tiny.floats i hq)).mono
    have hle := le i
    rwa [levy_fin Nat.card_pos arch, ← Emb.norm_cHom, map_natCast, mul_neg,
      ← sub_eq_add_neg] at hle
  intro y
  obtain ⟨M,T,k⟩ := h.cost y
  refine ⟨M*n.val,T,fun i q hq x hx => ?_⟩
  obtain ⟨t,ht⟩ := h.exists_strand i
  rw [Thread.unique hq (Thread.expand ht n), RingHom.comp_apply]
  change ‖here (expand n _) _‖ ≤ _
  rw [here_expand]
  refine (k i ht ((deep_pow n).mpr (hx.mono (shift i)))).trans ?_
  have dx : depth (x ^ n.val) = n.val * depth x := by simp [depth,log_pow]
  rw [dx,Nat.cast_mul,mul_assoc,mul_add (n.val:ℝ)]
  have : i.basic T ≤ n.val * i.basic T :=
    le_mul_of_one_le_left (i.nn _) (by exact_mod_cast n.pos)
  gcongr

omit [Finite G] in
public lemma sizes (r : G →* G₀) (hr : Function.Surjective r) :
    Nat.card G = Nat.card G₀ * Nat.card r.ker := by
  rw [r.ker.card_eq_card_quotient_mul_card_subgroup,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective r hr).toEquiv]

variable [Finite G₀]

omit [Algebra ℚ A] [Algebra.Smooth ℚ A] in
public lemma rate_change (r : G →* G₀) (hr : Function.Surjective r)
    (T : Finset A) (v : Town) :
    rate m C c T b G v = rate m C c T b G₀ v + levy v (Nat.card r.ker) := by
  change bill m C c T b v + levy v (Nat.card G) = _
  rw [sizes r hr, levy_mul _ Nat.card_pos Nat.card_pos, ← add_assoc]
  rfl

@[expose] public def vault (m : Option (Sheet A)) (c : A)
    (F : Torsor C.B G) (N : ℕ) (T : Finset A) : Prop :=
  ∀ (e : ℕ+), Pitch C c G e →
    Stores m c F e (fun i => N * rate m C c T i.b G i.v / e.val)

public theorem stock [Puiseux.RootLaw]
    (m : Option (Sheet A)) (c : A) (L : Torsor C.B G₀) :
    ∃ (N : ℕ) (T : Finset A), 0 < N ∧
      ∀ {p : ℕ}, p.Prime →
        ∀ {G : Type} [Group G] [Finite G] (F : Torsor C.B G),
          Reduces p F L → vault m c F N T := by
  classical
  let f : ℕ+ := if c ∈ C.holes then ⟨Nat.card G₀, Nat.card_pos⟩ else 1
  have pf : Pitch C c G₀ f := by intro h; simp [f,h]
  obtain ⟨M,T,_,l⟩ := heightComparison m L pf
  refine ⟨f.val*(M+2), T, by positivity, ?_⟩
  rintro p hp G _ _ F ⟨r,hr,hg,⟨ρ⟩⟩ e he
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have dvd : f ∣ e := by
    by_cases h : c ∈ C.holes
    · apply PNat.dvd_iff.mpr
      have h₀ : Nat.card G₀ ∣ Nat.card G := by rw [sizes r hr]; exact dvd_mul_right ..
      simpa [f, h] using h₀.trans (he h)
    simp [f, h]
  obtain ⟨n,rfl⟩ := dvd
  refine l.lift ρ hg n he (fun i => ?_)
  rw [rate_change r hr,PNat.mul_coe,Nat.cast_mul,Nat.cast_mul,mul_assoc,
    ← div_div, mul_div_cancel_left₀ _ (by positivity : (f.val:ℝ) ≠ 0),mul_add]
  have b : bill m C c T i.b i.v ≤ rate m C c T i.b G₀ i.v :=
    le_add_of_nonneg_right (toll ..)
  have nn : 0 ≤ bill m C c T i.b i.v := bill_nn
  have := levy_nn i.v (Nat.card r.ker)
  gcongr
  · exact Nat.le_add_right ..
  · exact_mod_cast Nat.le_add_left 2 M

public theorem voiceHeight [Puiseux.RootLaw]
    (m : Option (Sheet A)) (c : A)
    (hp : Nat.Prime p) (L : Torsor C.B G₀) : VoiceHeight m C c p L := by
  obtain ⟨N,T,_,all⟩ := stock m c L
  refine ⟨N,T,?_⟩
  intro b hb G _ _ F red e he χ h y δ pos sum
  have r := all hp F red e he
  obtain ⟨M,U,k⟩ := r.rich_coeff (fun _ =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) rate_nn) (by positivity)) y
  let d (v : Town) := N * rate m C c T b G v + δ v.base
  let t (v : Town) := d v / e.val
  have tnn v : 0 ≤ t v :=
    div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) rate_nn)
      (pos _).le) (by positivity)
  have basic := budget_basic C c U b
  refine ⟨fun v => M * (start U b v + chord C c b v + t v),
    fun v => mul_nonneg (Nat.cast_nonneg _) (add_nonneg (basic.nonneg v) (tnn v)), ?_, ?_⟩
  · have slack : Emb.light (fun v : Town => δ v.base) := .comp_base sum
    have ld : Emb.light d := ((budget_rate m C c T b G).light.const_mul _).add slack
    have lt : Emb.light t := by
      simp_rw [t,div_eq_inv_mul]
      exact ld.const_mul _
    exact (basic.light.add lt).const_mul _
  intro v j
  rw [← Emb.norm_cHom]
  rw [weight_grain, ← mul_div_assoc, ← div_mul_eq_mul_div]
  refine bias_cauchy _ e _ (averaging v) _ (fun u nu => ?_)
  let i : Site C c := ⟨b,hb,v,u,nu.le⟩
  have small : N * rate m C c T b G v / e.val ≤ t v :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (pos _).le) (by positivity)
  exact k i (h.strand v.cHom u) small _

public theorem Principle.of_prerequisites : Puiseux.RootLaw → Principle := by
  intro _
  exact {
    motion := motionLaws
    voice := fun m _ _ _ h _ _ _ F _ he => voiceLaws m h F he
    height := fun m _ c _ hp _ _ _ L => voiceHeight m c hp L
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
