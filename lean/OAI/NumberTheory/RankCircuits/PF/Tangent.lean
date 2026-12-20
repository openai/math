module

public import OAI.NumberTheory.RankCircuits.PF.Penalty

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S K : Type} [Field K] {P : Market V S}

open Filter Topology

lemma max_two {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [Nonempty A] [Nonempty B]
    (f : A → B → ℝ) (c : Continuous (Function.uncurry f)) :
    ∃ x y, ∀ a b, f a b ≤ f x y := by
  obtain ⟨⟨x,y⟩,_,h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.continuousOn
  exact ⟨x,y,fun a b => h (Set.mem_univ (a,b))⟩

structure Auction {A E : Type*} [TopologicalSpace A]
    (f : A → Stock E) (score : A → ℝ) : Prop where
  offers : Offers f
  nn : ∀ a, 0 ≤ f a
  cont : Continuous score
  mix : ∀ a b, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ∃ c, f c = t • f a + (1-t) • f b ∧ t * score a + (1-t) * score b ≤ score c

namespace Session

variable (s : Session P K)

/-- An option to render a bundle into a mixture of two replacements
with minimum gain. -/
def Exchange (x y z : Stock (Goods S K)) (g : ℝ) : Prop :=
  ∀ b, 0 ≤ b → ∀ r : ℝ, 0 < r → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    s.Q (b + r • x) + r * g ≤ s.Q (b + r • (t • y + (1-t) • z))

def Stable (p : (Goods S K) → ℝ) : Prop :=
  ∀ x y z g, s.Exchange x y z g →
    bill p x + g ≤ max (bill p y) (bill p z)


variable {A : Type*} [TopologicalSpace A] {f : A → Stock (Goods S K)} {score : A → ℝ}

private structure Best (f : A → Stock (Goods S K)) (score : A → ℝ) (p : Penalty (Goods S K))
    (a : A) (m : Stock (Goods S K)) : Prop where
  ok : p.Ok m
  top (b : A) (n : Stock (Goods S K)) (hn : p.Ok n) :
    s.Q (f b + n) + score b - p.cost n ≤
      s.Q (f a + m) + score a - p.cost m

variable {s} (h : Auction f score) {p : Penalty (Goods S K)} {a : A} {m : Stock (Goods S K)}

include h

private lemma clears (hb : s.Best f score p a m) (hi : p.Inside m)
    (hf : ∀ a, On p.s (f a)) (b : A) :
    bill (p.price m) (f b) + score b ≤ bill (p.price m) (f a) + score a := by
  by_contra! hh
  have hd : bill (p.price m) (f a - f b) < score b - score a := by
    rw [map_sub]
    cash
  have hon := (hf a).sub (hf b)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioc (0:ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨t,⟨⟨ht,ht'⟩,ho⟩,he⟩ :=
    ((hp.and (p.feasible hi hon)).and (p.expense m hon hd)).exists
  obtain ⟨c,hc,hs⟩ := h.mix b a t ht.le ht'
  have v := hb.top c _ ho
  rw [show f c + (m + t • (f a - f b)) = f a + m by rw [hc]; module] at v
  cash


private lemma obeys (hb : s.Best f score p a m) (hi : p.Inside m)
    {x y z g} (hx : On p.s x) (hy : On p.s y) (hz : On p.s z) (he : s.Exchange x y z g) :
    let q := bill (p.price m)
    q x + g ≤ max (q y) (q z) := by
  intro q
  by_contra! hh
  have h1 : q (y-x) < g := by rw [map_sub]; cash -zeta
  have h2 : q (z-x) < g := by rw [map_sub]; cash -zeta
  have hn : On p.s (-x) := by simpa using hx.smul (-1)
  obtain ⟨r,hr,hw,hY,hZ,eY,eZ⟩ :
      ∃ r : ℝ, 0 < r ∧ p.Ok (m + r • -x) ∧ p.Ok (m + r • (y-x)) ∧ p.Ok (m + r • (z-x)) ∧
        p.cost (m + r • (y-x)) < p.cost m + r*g ∧
        p.cost (m + r • (z-x)) < p.cost m + r*g := by
    apply Eventually.exists (f := 𝓝[>] (0:ℝ))
    filter_upwards [self_mem_nhdsWithin, p.feasible hi hn, p.feasible hi (hy.sub hx),
      p.feasible hi (hz.sub hx), p.expense m (hy.sub hx) h1, p.expense m (hz.sub hx) h2]
      with _ a b c d e f using ⟨a,b,c,d,e,f⟩
  obtain ⟨t,t0,t1,ht⟩ := he _ (add_nonneg (h.nn a) hw.lo) r hr

  let Y := m + r • (y-x)
  let Z := m + r • (z-x)
  rw [show f a + (m + r • -x) + r • x = f a + m by module,
      show f a + (m + r • -x) + r • (t • y + (1 - t) • z) =
        f a + (t • Y + (1-t) • Z) by dsimp [Y,Z]; module] at ht
  have htop := hb.top a _ (p.mix_ok hY hZ t0 t1)
  cash [p.convex t0 t1 Y Z]

omit h

private def weight (s : Session P K) (i : Goods S K) :=
  |s.k * s.high i| + P.spread * size i + 1

include h

variable [Fintype V] [Nonempty V]

private lemma inside (hb : s.Best f score p a m) (hw : p.w = s.weight) :
    p.Inside m := by
  refine ⟨hb.ok, fun i hi => ?_⟩
  let z := m + (p.δ - m i) • lot i
  obtain ⟨hz,e⟩ := p.reset hb.ok hi
  have ht : p.w i / p.δ * (m i - p.δ)^2 ≤ s.Q (f a + m) - s.Q (f a + z) := by
    cash [hb.top a _ hz]
  have hd := smul_nonneg p.small.le (lot_nn i)
  have hsz := size_nonneg i
  have hsp := P.spread_pos
  have hp := p.small
  rw [hw, weight] at ht
  constructor

  · refine lt_of_le_of_ne (hb.ok.lo i) (fun h0 => ?_)
    have hi' : m i = 0 := h0.symm
    rw [hi'] at ht
    have h1 := (s.Q_inc (add_nonneg (h.nn a) hb.ok.lo) hd).1
    rw [map_smul, bill_lot, smul_eq_mul,
      show f a + m + p.δ • lot i = f a + z by simp [z,hi',add_assoc]] at h1
    cash -zeta [s.k * s.high i * p.δ, (|s.k * s.high i| + P.spread * size i + 1) * p.δ]
  · refine lt_of_le_of_ne (hb.ok.hi i) (fun hi' => ?_)
    rw [hi'] at ht
    have h0 : 0 ≤ f a + z := add_nonneg (h.nn a) hz.lo
    have h1 := (s.Q_inc h0 hd).2
    rw [show f a + z + p.δ • lot i = f a + m by unfold z; rw [hi']; module] at h1
    simp only [map_smul, bill_lot, smul_eq_mul] at h1
    cash -zeta [s.k * s.high i * p.δ, (|s.k * s.high i| + P.spread * size i + 1) * p.δ]

private lemma near (hb : s.Best f score p a m) (b : A) :
    s.Q (f b) + score b ≤ s.Q (f a) + score a + 2 * p.δ * (P.spread * ∑ i ∈ p.s, size i) := by
  have hsz : bill size m ≤ 2 * p.δ * ∑ i ∈ p.s, size i := by
    rw [hb.ok.on.cost, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hb.ok.hi i) (size_nonneg _))
  cash [(s.Q_inc (h.nn b) hb.ok.lo).1, (s.Q_inc (h.nn a) hb.ok.lo).2,
    hb.top b m hb.ok, P.spread_pos]


variable [CompactSpace A] [Nonempty A] (s)

private lemma exists_best (p : Penalty (Goods S K)) : ∃ a m, s.Best f score p a m := by
  have c : Continuous (fun w : A × p.Dom =>
      s.Q (f w.1 + p.stock w.2) + score w.1 - p.cost (p.stock w.2)) := by
    apply Continuous.sub _ (p.continuous.comp continuous_snd)
    apply Continuous.add _ (h.cont.comp continuous_fst)
    exact s.cont ((h.offers.comp continuous_fst).add (p.offers.comp continuous_snd))
      (fun w => add_nonneg (h.nn _) (p.stock_ok _).lo)
  obtain ⟨a,t,ht⟩ := max_two
    (fun a t => s.Q (f a + p.stock t) + score a - p.cost (p.stock t)) c
  refine ⟨a,p.stock t,p.stock_ok t, fun b n hn => ?_⟩
  obtain ⟨u,rfl⟩ := p.exists_stock hn
  exact ht b u

theorem tangent : ∃ (p : Goods S K → ℝ) (a : A), s.Stable p ∧
    (∀ b, s.Q (f b) + score b ≤ s.Q (f a) + score a) ∧
    (∀ b, bill p (f b) + score b ≤ bill p (f a) + score a) := by
  let I := Finset (Goods S K) × ℕ
  let d (i : I) := P.spread * ∑ j ∈ i.1, size j
  have hd i : 0 ≤ d i :=
    mul_nonneg P.spread_pos.le (Finset.sum_nonneg (fun _ _ => size_nonneg _))
  let ε (i : I) := 1 / ((i.2:ℝ)+1)
  have he i : 0 < ε i := by cash

  let p (i : I) : Penalty (Goods S K) :=
    { s := i.1
      w := s.weight
      pos := fun e => by cash [P.spread_pos,size_nonneg e] unfold [weight]
      δ := ε i / (2*(d i+1))
      small := by cash [he i,hd i] }
  choose a m hb using fun i => exists_best s h (p i)
  have hi i := inside h (hb i) rfl
  let q i := (p i).price (m i)
  let l := (atTop : Filter (Finset (Goods S K))) ×ˢ (atTop : Filter ℕ)
  let u := Ultrafilter.of l
  have le : ↑u ≤ (atTop : Filter (Finset (Goods S K))) ×ˢ (atTop : Filter ℕ) :=
    Ultrafilter.of_le l
  have hfst : Tendsto (Prod.fst : I → Finset (Goods S K)) u atTop :=
    tendsto_fst.mono_left le
  have hsnd : Tendsto (Prod.snd : I → ℕ) u atTop :=
    tendsto_snd.mono_left le
  have te : Tendsto ε u (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hsnd
  obtain ⟨a',_,hta⟩ := isCompact_univ.ultrafilter_le_nhds (u.map a) (by simp)
  change Tendsto a u (𝓝 a') at hta
  choose q' tq using fun j => limit_between (u := u) tendsto_const_nhds tendsto_const_nhds
    (f := fun i => q i j)
    (a := fun _ => -(2*s.weight j)) (b := fun _ => 2*s.weight j)
    (Eventually.of_forall (fun i => abs_le.mp ((p i).bound (hb i).ok j)))

  have tc x : Tendsto (fun i => bill (q i) x) u (𝓝 (bill q' x)) := by
    simp only [(on_support x).cost]
    exact tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.mul (tq j))
  have ts := (h.cont.tendsto a').comp hta
  refine ⟨q',a', ?_, fun b => ?_, fun b => ?_⟩
  · intro x y z g ex
    apply le_of_tendsto_of_tendsto ((tc x).add_const g) ((tc y).max (tc z))
    filter_upwards [hfst.eventually (eventually_on x), hfst.eventually (eventually_on y),
      hfst.eventually (eventually_on z)] with i hx hy hz using
        obeys h (hb i) (hi i) hx hy hz ex
  · have ht := ((((s.cont h.offers h.nn).tendsto a').comp hta).add ts).add te
    rw [add_zero] at ht
    apply ge_of_tendsto' ht
    intro i
    refine (near h (hb i) b).trans (add_le_add le_rfl ?_)
    change 2 * (ε i / (2*(d i+1))) * d i ≤ ε i
    cash -zeta only [hd i,he i]
  · have ta : Tendsto (fun i => bill (q i) (f (a i))) u (𝓝 (bill q' (f a'))) := by
      obtain ⟨t,ht⟩ := h.offers.fin.exists
      simp only [(ht _).cost]
      exact tendsto_finsetSum _ (fun j _ => (((h.offers.cont j).tendsto a').comp hta).mul (tq j))
    apply le_of_tendsto_of_tendsto ((tc _).add_const _) (ta.add ts)
    exact (hfst.eventually h.offers.fin).mono (fun i hf => clears h (hb i) (hi i) hf b)

end Session
end OAI.NumberTheory.RankCircuits.PF
