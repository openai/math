module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.CommonCoupon
public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.IcingBand
public import OAI.NumberTheory.Langlands.LatticeModifications.Flaps
import OAI.NumberTheory.Langlands.LatticeModifications.Seed.InkProof
import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Flown

/-!
# Request common lists

The real and oscillator grids and the patch selections need not be
remade per voice: use one `Tape` (engraved with respect to each
voice separately). This is the uniformity in the inputs to
`Seed.Season.inquill` for a single reading; we only need two workers
and an ordinary word.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open CategoryTheory.Langlands
open Filter FieldSetup Seed Pin

private lemma all_and {ι : Type*} [Nonempty ι] {a b : Prop} {p : ι → Prop}
    (h : ∀ i, a ∧ b ∧ p i) : a ∧ b ∧ ∀ i, p i :=
  ⟨(h (Classical.ofNonempty)).1, (h (Classical.ofNonempty)).2.1, fun i => (h i).2.2⟩

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    [VelocityKit.{0}] [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}

lemma commonWings (rig : f.Rigorous) (ok : S.OkLie)
    (open_ : ∀ (y : S.QuakeShape) s, IsOpen {t | Ordered p y s t})
    (flaps : f.Flaps l) : CommonWings f l := by
  intro ne I U y r A rv z hz ε he he'
  obtain ⟨cost,hc,h⟩ := Port.common_table flaps rv open_ he
  refine ⟨cost,hc,fun n => ?_⟩
  filter_upwards [h n] with i hi b hb hb' s hx _ _ _ _ hH hh hs
  let t : Port r A := ⟨i,⟨z, by simp [hz]⟩,hz,⟨b,hb⟩,hb'⟩
  obtain ⟨tray,h⟩ := hi t rfl
  refine ⟨Port.Table.sorties t s tray,all_and ?_⟩
  intro e
  obtain ⟨v,hv,eq⟩ := rig.member e.has
  obtain ⟨T,rfl⟩ := h v.vox hv.has
  specialize hs e
  rw [← eq] at hs ⊢
  exact T.input_sorties _ ok hv.toValid hc he' s hx hH hh hs

-- Seed.pass range can be chosen uniformly for v in a whole compact band;
-- here is the short calculation with v quantified later.
omit [VelocityKit] in
private lemma pass_band {g : ℝ} {T : Set S.clock.Color} {s : Bool} [Supply]
    (clarity : f.Clarity l) (rad : f.IsRadial S)
    (k : ℕ) (hg : 0 < g) {y : S.QuakeShape} (hT : IsCompact T)
    (ho : ∀ t ∈ T, Ordered p y s t) (top : ℝ) :
    ∃ j > (0 : ℝ), ∀ (v : S.clock.Osc → ℝ),
      (∀ i, g < v i) → (∀ i, v i ≤ top) →
    ∀ (x : Chip) (n : ℕ), ∀ᶠ m in Micro.growing,
      ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
        [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C},
        f.has D → ∀ {q : l.Quake}, q.shape = y →
        ∀ t ∈ T, ∀ {u}, Chamber q s v u g →
        ∃ A : Pass q s v m u g n t D x, ∀ a < j * x.width, A.Power k a := by
  obtain ⟨M,hM,b,e⟩ := clock_bound hT (v := fun _ => max g⁻¹ top) (by intro; positivity)
  obtain ⟨w,hw,supply⟩ := Supply.available l y s hT ho
  let unit : Chip := ⟨1,1,zero_lt_one,by norm_num,le_rfl,none⟩
  refine ⟨_,mul_pos (capacity_pos S.clock hM hg hw unit k) (inv_pos.mpr hM), ?_⟩
  intro v lo up x n
  have hv i := hg.trans (lo i)
  have e i : v i ∈ Set.Icc M⁻¹ M :=
    ⟨((inv_le_comm₀ hM hg).mpr ((le_max_left ..).trans (e i).2)).trans (lo i).le,
      (up i).trans ((le_max_right ..).trans (e i).2)⟩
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

lemma commonCoupon [HaveKinematics] [Plaque.Tiling] [Pin.Supply]
    (api : Season f l) (ice : Rates.IcingBand f.has l) :
    CommonCoupon f l := by
  classical
  intro ne y hy s T hT ho g hg C n
  obtain ⟨M,-,bound,-⟩ := clock_bound hT (v := fun _ => 1) (fun _ => zero_lt_one)
  obtain ⟨hood,hH,ice⟩ := ice n M
  refine ⟨_,hH n,?_⟩
  intro τ _
  obtain ⟨j,hj,h⟩ := pass_band api.clarity api.radial 0 hg hT ho C
  obtain ⟨j',hj',ice⟩ := ice y s T hT ho 1 (Fintype.card τ) g hg
  refine ⟨_,lt_min hj hj',?_⟩
  intro x v vp top
  have vp0 i := hg.trans (vp.pos i)
  specialize h v vp.pos top
  intro a b c ε ha hb hc cj he
  rw [min_mul_of_nonneg _ _ x.width_pos.le] at cj
  obtain ⟨cj,cj'⟩ := lt_min_iff.mp cj
  obtain ⟨δ,hd,half,le⟩ := delta he
  obtain ⟨cost,pos,fire⟩ := common_foundry api.ok api.hh api.axis api.trade api.sh x
    vp0 hg ha hb hc.le hd half le
  refine ⟨budget v a cost,budget_pos vp0 pos,?_⟩
  intro mask V hV B
  filter_upwards [ice x c ⟨ha.trans (hb.trans hc),cj'⟩ n V hV,h x n,trunc 0,trunc 1,
    fire n (max M B) mask,quota hd B] with m ice h h0 h1 fire quota q hq P eq snug apart
      t ht score hs u hu
  have st i : (P i).Snug n n Set.univ :=
    ⟨(snug i).center, (snug i).addr, fun _ _ _ _ => Set.mem_univ _⟩
  have chamber : Chamber q s v u g :=
    ⟨hu,hg,0,⟨le_rfl,.inl (hq.symm ▸ hy)⟩,by rw [hq,mul_zero,zero_add]; exact vp.smul hu⟩
  obtain ⟨pass,-⟩ := h ne.some.has hq t ht chamber
  obtain ⟨A,fire⟩ := fire chamber ((bound t ht).1.trans (le_max_left ..)) pass.clock_wrap
    (hs.trans (le_max_right ..)) P eq st (fun _ => 0) (fun _ => ha.le)
  obtain ⟨k⟩ := fire ne.some.has pass
  obtain ⟨T,hT⟩ := k.laser.engrave k.st
  refine ⟨Finset.univ.image T.y,all_and ?_⟩
  intro e
  obtain ⟨V,hv,eq⟩ := api.rig.member e.has
  obtain ⟨pass,power⟩ := h hv.has hq t ht chamber
  obtain ⟨k⟩ := fire hv.has pass
  have engraved : Engraved k.laser T := ⟨hT.addr,hT.press⟩
  have cold : V.vox.Cold x m (m.coldBank ⟨1,h1⟩ true) P t u v (u*c) :=
    ice hq h1 t ht (bound t ht).1 u hu v P le_rfl
      (fun i => ⟨(snug i).center _, (snug i).addr, fun _ _ h => (snug i).span _ h _⟩)
      (fun i => (P i).clings (api.axis q).toAhead hu hg (fun j => (vp.pos j).le)) apart true
        (.inl rfl) _ hv.has
  rw [← eq]
  exact k.ink_array hv.toValid (api.rank hv.toValid) (fun _ => rfl)
    (Pass.crew (k := ⟨0,h0⟩) pass rfl rfl (fun _ => Nat.zero_ne_one)
      (power a (hb.trans (hc.trans cj))) cold)
    rfl (quota full score hs) engraved

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
