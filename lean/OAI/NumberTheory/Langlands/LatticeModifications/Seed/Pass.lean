module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Etch
public import OAI.NumberTheory.Langlands.LatticeModifications.Clarity

/-! # Access to the pin equipment under compact color bounds -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open CategoryTheory.Langlands

open Filter FieldSetup Pin Real
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}

variable {v : S.clock.Osc → ℝ} {T : Set S.clock.Color}
  {g : ℝ} {n : ℕ}

lemma clock_bound (hT : IsCompact T) (hv : ∀ i, 0 < v i) :
    ∃ M > 0, (∀ t ∈ T, ‖t‖ ≤ M ∧ Ticking S.clock M t) ∧
      ∀ i, v i ∈ Set.Icc M⁻¹ M := by
  obtain ⟨d,b⟩ := (hT.image continuous_norm).bddAbove
  refine ((eventually_gt_atTop (0:ℝ)).and ?_).exists
  have tick (i) : ∀ᶠ M in atTop,
      ∀ t ∈ T, clock S.clock t i ∈ Set.Icc M⁻¹ M := by
    let k t := clock S.clock t i
    have hp t : 0 < k t := exp_pos _
    have hc : Continuous k := by unfold k Pin.clock ClockData.len; fun_prop
    obtain ⟨a,ha⟩ := (hT.image (hc.max (hc.inv₀ (fun t => (hp t).ne')))).bddAbove
    filter_upwards [eventually_ge_atTop a,eventually_gt_atTop (0:ℝ)] with M h hm t ht
    obtain ⟨lo,hi⟩ := max_le_iff.mp ((ha (Set.mem_image_of_mem _ ht)).trans h)
    exact ⟨(inv_le_comm₀ hm (hp t)).mpr hi,lo⟩
  filter_upwards [eventually_ge_atTop d, eventually_all.mpr tick,
    eventually_all.mpr (fun i => eventually_ge_atTop (v i)),
    eventually_all.mpr (fun i => eventually_ge_atTop (v i)⁻¹), eventually_gt_atTop (0:ℝ)]
    with M hd h hv₁ hv₂ hp
  exact ⟨fun t ht => ⟨(b (Set.mem_image_of_mem _ ht)).trans hd,
    fun i => h i t ht⟩,fun i => ⟨(inv_le_comm₀ hp (hv i)).mpr (hv₂ i), hv₁ i⟩⟩

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {D : Vox R p C} {f : Fleet R p}

structure Pass (q : l.Quake) (s : Bool) (v : S.clock.Osc → ℝ) (m : Micro) (u g : ℝ) (n : ℕ)
    (t : S.clock.Color) (D : Vox R p C) (x : Chip) where
  M : ℝ
  width : ℝ
  hb : m.Wrap M
  hw : m.Wrap width
  ht : Ticking S.clock M t
  ord : Ordered p q.shape s t
  hz : ∀ i, (u • v) i ∈ Set.Icc 0 (u*M)
  has (X : q.Loupe (fun _ => s)) : X.center.Tier n →
    Available X s t m u (u • v) (u*g) width
  clear (y : q.Pair) : y.Tier n → ∀ k, D.ClearSong x (song s t (m := m) k y)

variable {x : Chip}

lemma Pass.clock_wrap (A : Pass q s v m u g n t D x) (i) :
    m.Wrap (clock S.clock t i) :=
  ⟨((inv_anti₀ A.hb.pos A.hb.2).trans (A.ht i).1),
    (A.ht i).2.trans A.hb.2⟩


def Pass.Power [SemTensor C] (A : Pass q s v m u g n t D x) (k : ℕ) (a : ℝ) : Prop :=
  D.Radial S x m A.M g A.width ∧
    ∀ z ∈ simplex v a, ∀ i, z i ≤ capacity S.clock A.M g A.width x k

lemma pass [Supply] (clarity : f.Clarity l) (rad : f.IsRadial S)
    (k : ℕ) (hg : 0 < g) {y : S.QuakeShape} (hT : IsCompact T)
    (ho : ∀ t ∈ T, Ordered p y s t) (hv : ∀ i, 0 < v i) :
    ∃ j > (0 : ℝ), ∀ (x : Chip) (n : ℕ), ∀ᶠ m in Micro.growing,
      ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C},
        f.has D → ∀ {q : l.Quake}, q.shape = y →
        ∀ t ∈ T, ∀ {u}, Chamber q s v u g →
        ∃ A : Pass q s v m u g n t D x, ∀ a < j * x.width, A.Power k a := by
  obtain ⟨M,hM,b,e⟩ := clock_bound hT hv
  obtain ⟨w,hw,supply⟩ := Supply.available l y s hT ho
  let unit : Chip := ⟨1,1,zero_lt_one,by norm_num,le_rfl,none⟩
  refine ⟨_,mul_pos (capacity_pos S.clock hM hg hw unit k) (inv_pos.mpr hM), fun x n => ?_⟩
  filter_upwards [Micro.wrap hM, Micro.wrap hw, supply n hM hg, clarity x n M, rad x hM hg hw]
    with m hm wm s' c r C _ _ _ _ _ _ _ D hD q shape t ht u hu
  subst y
  obtain ⟨pos,_,c',hc,hv'⟩ := hu
  have hi i : (u • v) i ≤ u*M := mul_le_mul_of_nonneg_left (e i).2 pos.le
  have ord : t ∈ closure {t | Ordered p q.shape s t} := subset_closure (ho _ ht)
  refine ⟨⟨M,w,hm,wm,(b _ ht).2,ho _ ht,fun i => ⟨(mul_pos pos (hv i)).le,hi i⟩,
    fun X h => s' q rfl _ hc.1 hc X h t ht u pos _ hi hv',
    fun y hy => Vox.Clarity.pair (c hD) hy ord (b _ ht).1⟩,
    fun a ha => ⟨r D hD,fun z hz i => (coord_lt_of_mem_simplex hv hz i).le.trans
      ((div_le_iff₀ (hv i)).mpr ?_)⟩⟩
  exact ha.le.trans ((le_of_eq (show _ = capacity S.clock M g w x k * M⁻¹ by
    unfold capacity; change 1 * _ * _ * _ * _ * _ * _ = _; ring)).trans
    (mul_le_mul_of_nonneg_left (e i).1 (capacity_pos _ hM hg hw x k).le))

end OAI.NumberTheory.Langlands.LatticeModifications.Seed
