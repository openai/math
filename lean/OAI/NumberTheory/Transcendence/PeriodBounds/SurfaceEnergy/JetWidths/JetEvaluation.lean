module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.BaseChange
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.PathMaximum


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice CAT Circuit Filter JetCost
open scoped Topology Kronecker

open Set

universe u
variable {S J : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [Fintype J] [DecidableEq J]
  {s : MeromorphicJets.Seed S J} {P : J → Port S} {t : MeromorphicJets.Scope S}
  {ι : Type} {w : ThermalScale ι} {n p : ι → ℕ+} {M δ C b R ε : ℝ}

def twice (n : ι → ℕ+) (i : ι) : ℕ+ := 2 * n i

structure Station (s : MeromorphicJets.Seed S J) (P : J → Port S) (t : MeromorphicJets.Scope S)
    (w : ThermalScale ι) (n p : ι → ℕ+) (M δ C b R ε : ℝ) where
  hp : Legal P
  cur : MeromorphicJets.Current s P
  ready : t.Ready s P
  depth : Span w n M
  slice : Span w p δ
  two i : 2 ≤ (n i).val
  pos : 0 < ε
  cpos : 0 < C
  small : C * δ ≤ ε / 4
  margin : ℝ
  margin_pos : 0 < margin
  expn : ℝ
  deep : 2 * R ≤ expn * M
  E : ∀ i, S → Matrix (J × Fin (twice n i)) (Fin (p i)) ℂ
  kit : ∀ᶠ i in w.U, s.JetKit P t expn C b (ε / 4 / M) margin (p i) (n i) (E i)
  surj (i) (x : S) (hx : x ∈ MeromorphicJets.wet P) :
    ∃ B : Matrix (J × Fin (n i)) (Fin (p i)) ℂ,
      s.jets P t (p i) (n i) x * B = 1 ∧ MeromorphicJets.eBound B (C * (p i).val)

lemma stations (hp : Legal P) (hc : MeromorphicJets.Current s P) (ht : t.Ready s P)
    (R : ℝ) :
    ∃ C > 0, ∃ b > 0, ∃ c > 0, ∃ M₀ > 0, ∀ M ≥ M₀, ∀ ε > 0, ∃ d > 0,
      ∀ δ ≤ d, ∀ {ι : Type} {w : ThermalScale ι} {n p : ι → ℕ+},
        Mesh w n p M δ c → Nonempty (Station s P t w n p M δ C b R ε) := by
  obtain ⟨a, ha, C, hC, b, hb, good⟩ := hc.kits ht
  obtain ⟨_, _, c, hc', rough⟩ := good 1 zero_lt_one
  refine ⟨C, hC, b, hb, c, hc', max 1 (2 * R / a), by positivity, ?_⟩
  rintro M hM ε he
  have mp := zero_lt_one.trans_le ((le_max_left ..).trans hM)
  obtain ⟨g, hg, d, hd, fine⟩ := good (ε / 4 / M) (by positivity)
  refine ⟨min (ε / 4 / C) (d * M / 2), by positivity, ?_⟩
  rintro δ hd' ι w n p mesh
  have thin := mesh.depth.eventually mesh.slice (c := d)
    (((le_min_iff.mp hd').2).trans_lt (half_lt_self (by positivity)))
  let E i := Classical.epsilon (s.JetKit P t a C b (ε / 4 / M) g (p i) (n i))
  refine ⟨⟨hp, hc, ht, mesh.depth, mesh.slice, mesh.two, he, hC,
    (le_div_iff₀' hC).mp (le_min_iff.mp hd').1, g, hg, a,
    (div_le_iff₀' ha).mp ((le_max_right ..).trans hM), E,
    thin.mono (fun i hi => Classical.epsilon_spec (fine _ _ (p i).pos hi)), ?_⟩⟩
  exact fun i => (rough _ _ (p i).pos (mesh.thin i)).choose_spec.surj

namespace Station

section scalar
variable (σ : Station s P t w n p M δ C b R ε)

def half (i : ι) : ℕ+ := ⟨(n i).val / 2, by have := σ.two i; omega⟩

include σ

lemma shortSpan : Span w σ.half (M / 2) where
  pos := half_pos σ.depth.pos
  tendsto := by
    have lim := σ.depth.tendsto.div_const 2
    have bot := lim.sub (hotter w |>.mono_right nhdsWithin_le_nhds)
    rw [sub_zero] at bot
    have lo i : ((n i).val : ℝ) ≤ 2 * ((σ.half i).val : ℝ) + 2 := by
      exact_mod_cast show (n i).val ≤ 2 * ((n i).val / 2) + 2 by omega
    have hi i : 2 * ((σ.half i).val : ℝ) ≤ (n i).val := by
      exact_mod_cast show 2 * ((n i).val / 2) ≤ (n i).val by omega
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le bot lim
      (fun i => ?_) (fun i => ?_)
    · linarith only [mul_le_mul_of_nonneg_left (lo i) (w.temp_pos i).le]
    · linarith only [mul_le_mul_of_nonneg_left (hi i) (w.temp_pos i).le]

lemma longSpan : Span w (twice n) (M * 2) := by
  rw [show twice n = fun i => n i * 2 from funext fun _ => mul_comm ..]
  simpa using σ.depth.prod 2

lemma fine {A B : ThermalReg w} {D L : ℝ} (a : Wide A D) (b : Wide B L)
    {Q : PMat B A} (h : ∀ᶠ i in w.U, MeromorphicJets.eBound (Q i) (ε / 4 / M * (n i).val)) :
    Fare w Q (ε / 4) := by
  have g := a.cheap_exp b σ.depth h
  rwa [div_mul_cancel₀ _ σ.depth.pos.ne'] at g

lemma rare {A B : ThermalReg w} {D L : ℝ} (a : Wide A D) (b : Wide B L)
    {Q : PMat B A} (h : ∀ᶠ i in w.U, MeromorphicJets.eBound (Q i) (-σ.expn * (n i).val)) :
    Fare w Q (-(2 * R)) :=
  (a.cheap_exp b σ.depth h).mono (by rw [neg_mul]; exact neg_le_neg σ.deep)

variable [Nonempty J] (X : ThermalReg w) {z : ι → S}

lemma fare_jet (hz : ∀ i, z i ∈ MeromorphicJets.wet P) :
    Fare w (jetMat s P t X n p z) (ε / 4) :=
  fare_overX _ (σ.fine (σ.depth.shelf J) σ.slice.modes
    (σ.kit.mono fun i h => h.jets_bound _ (hz i)))

lemma peer_jet :
    ComparableDims w (letter X J n).toReg (pad X p).toReg :=
  (σ.depth.shelf J).peer_left σ.slice.modes X

lemma right_jet (hz : ∀ i, z i ∈ MeromorphicJets.wet P) :
    ∃ B : PMat (letter X J n) (pad X p),
      (∀ i, jetMat s P t X n p z i * B i = 1) ∧ Fare w B (C * δ) := by
  choose B eq bd using fun i => σ.surj i _ (hz i)
  refine ⟨overX X B, fun i => ?_, fare_overX _
    (σ.slice.modes.cheap_exp (σ.depth.shelf J) σ.slice (Eventually.of_forall bd))⟩
  change atop X i (s.jets P t (p i) (n i) (z i)) * atop X i (B i) = 1
  rw [atop_mul, eq, atop_one]

lemma floats (hz : ∀ i, z i ∈ MeromorphicJets.wet P) :
    BoundedSurj w (letter X J n) (pad X p) (jetMat s P t X n p z) ε := by
  obtain ⟨B, eq, h⟩ := σ.right_jet X hz
  have k : ε / 4 ≤ ε := by linarith only [σ.pos]
  exact ⟨σ.peer_jet _, (σ.fare_jet _ hz).mono k, B, eq, h.mono (σ.small.trans k)⟩

def back (z : ι → S) : PMat (letter X J (twice n)) (pad X p) :=
  overX X (fun i => σ.E i (z i))

lemma peer_back :
    ComparableDims w (pad X p).toReg (letter X J (twice n)).toReg :=
  σ.slice.modes.peer_left (σ.longSpan.shelf J) X

lemma fare_back (hz : ∀ i, z i ∈ MeromorphicJets.wet P) :
    Fare w (σ.back X z) (ε / 4) :=
  fare_overX _ (σ.fine σ.slice.modes (σ.longSpan.shelf J)
    (σ.kit.mono fun i h => h.extra_bound _ (hz i)))

def odds : PMat (letter X J (twice n)) (letter X J σ.half) :=
  overX X (-curve s P σ.half (twice n))

lemma peer_odds :
    ComparableDims w (letter X J σ.half).toReg (letter X J (twice n)).toReg :=
  (σ.shortSpan.shelf J).peer_left (σ.longSpan.shelf J) X

lemma fare_odds : Fare w (σ.odds X) 0 :=
  fare_overX _ ((current_decay σ.cur).choose_spec.fare_curve w _ _).neg

lemma easy_odds : Easy _ _ (σ.odds X) :=
  Easy.of (σ.peer_odds X) (σ.fare_odds X)

lemma easy : Easy _ _ (graphMat s P X n) :=
  (current_decay σ.cur).choose_spec.easy X n

end scalar

variable [Nonempty J]
variable [Sound] [HasCellAction] {W : Env ι} {X : ThermalReg W.thermalScale}
  (σ : Station s P t W.thermalScale n p M δ C b R ε)
  {a : J → Cell W X} {z : ι → S}

include σ

def net (a : J → Cell W X) :=
  spill (sheet σ.half a) (sheet (twice n) a) (σ.odds X)

lemma strip_net (ha : ∀ i, Strip (a i) (cellO W X) R) :
    Strip (σ.net a) (cellO W _) R :=
  spill_strip (sheet_strip _ ha) (sheet_strip _ ha) (σ.peer_odds X) (σ.fare_odds X)

lemma pushes (hz : ∀ i, z i ∈ MeromorphicJets.wet P) (a : J → Cell W X) :
    Pushes (page s P n a) (jet s P t n p a z) (jetMat s P t X n p z) :=
  pushes_project (σ.floats X hz) _

lemma strip_page (ha : ∀ i, Strip (a i) (cellO W X) R) :
    Strip (page s P n a) (cellO W _) R :=
  crop_strip (sheet_strip _ ha) (sheet_strip _ ha) (.refl _)
    ((current_decay σ.cur).choose_spec.fare X n)

lemma lower (hz : ∀ i, z i ∈ MeromorphicJets.wet P) (ha : ∀ i, Strip (a i) (cellO W X) R) :
    shift (cellO W _) (-R - C * δ) ≤ jet s P t n p a z := by
  obtain ⟨B, e, h⟩ := σ.right_jet X hz
  have m := (Sends.origin (σ.peer_jet X).symm h).shift (-R - C * δ)
  rw [shift_shift, add_sub_cancel] at m
  exact sends_one.mp (((m.post (σ.strip_page ha).lower).trans
    (σ.pushes hz a).sends).congr e)

lemma upper (hz : ∀ i, z i ∈ MeromorphicJets.wet P) (ha : ∀ i, Strip (a i) (cellO W X) R) :
    jet s P t n p a z ≤ shift (cellO W _) (R + ε) := by
  apply (σ.pushes hz a).le
  have m := (Sends.origin (σ.peer_jet _) ((σ.fare_jet X hz).mono
    (show ε / 4 ≤ ε by linarith only [σ.pos]))).shift R
  rw [shift_shift, add_comm ε] at m
  exact m.pre (σ.strip_page ha).1

lemma catch_net [HasInterchange] (hz : ∀ i, z i ∈ MeromorphicJets.wet P)
    (u : Cell W X)
    (hv : Sends (copies p u) (shift (σ.net a) (ε / 4)) (σ.back X z)) :
    shift (copies p u) (-ε) ≤ jet s P t n p a z := by
  have h := σ.kit.mono fun i h => h.transfer _ (hz i)
  simp only [skolem] at h
  obtain ⟨Q,T,V,H,h⟩ := h
  let H₁ : PMat (shelf W.thermalScale J n) (shelf W.thermalScale J (twice n)) :=
    fun i => (H i).toRows₁
  let H₂ : PMat (pmodes W.thermalScale p) (shelf W.thermalScale J (twice n)) :=
    fun i => (H i).toRows₂
  have e₁ := (σ.longSpan.shelf J).easy_over (σ.depth.shelf J) X
    ((σ.longSpan.shelf J).cheap_exp (σ.depth.shelf J) σ.depth (c := C) (P := H₁)
      (h.mono fun i ⟨_,_,_,_,_,_,_,_,hi⟩ j k => hi (.inl j) k))
  have m₁ := (sends_colAmp σ.shortSpan σ.longSpan σ.depth σ.slice
    (Q := fun i => (Q i).toRows₁) (C := C)
    (h.mono fun i ⟨_,_,_,_,_,_,hb,hq,_⟩ =>
      ⟨fun j k => hb (.inl j) k, fun j k => hq (.inl j) k⟩) a).shift (-(C * δ))
  have m₂ := (sends_colAmp σ.shortSpan σ.longSpan σ.depth σ.slice
    (Q := fun i => (Q i).toRows₂) (C := C)
    (h.mono fun i ⟨_,_,_,_,_,_,hb,hq,_⟩ =>
      ⟨fun j k => hb (.inr j) k, fun j k => hq (.inr j) k⟩) a).shift (-(C * δ))
  rw [shift_shift, add_neg_cancel, shift_zero] at m₁ m₂
  have v := hv.shift (-(ε / 4) + -(C * δ))
  rw [shift_shift, add_neg_cancel_left] at v
  have obs := ((σ.easy_odds X).pushes_spill (sheet σ.half a) (sheet (twice n) a)).shift
    (-(C * δ))
  have fl := floats_spill (σ.peer_odds X) (σ.fare_odds X) le_rfl
  have send := relief (T := overX X T)
    (Easy.of obs.peer fl.fare) obs (σ.easy X) (σ.pushes hz a).sends
    m₁ m₂ e₁ (overX X H₂)
    (h.mono fun i hi => split_relief X i hi.1)
    v (h.mono fun i hi => split_lift X i hi.2.1)
  have vf := σ.slice.modes.cheap_exp σ.slice.modes σ.slice (P := V) (c := C)
    (h.mono fun _ ⟨_,_,_,_,_,b,_⟩ => b)
  have a' := (sends_copies σ.slice σ.slice vf u).shift (-ε)
  rw [shift_shift] at a'
  have small := shift_mono_right (copies p u)
    (show C * δ + -ε ≤ -(ε / 4) + -(C * δ) by linarith only [σ.small, σ.pos])
  exact sends_one.mp (((a'.post small).trans send).congr' (h.mono fun i hi => by
    change atop X i (T i) * atop X i (V i) = 1
    rw [atop_mul, hi.2.2.1, atop_one]))

/-! ## Rims -/

open Matrix

omit σ [HasCellAction] in
lemma via {X Y Z : ThermalReg W.thermalScale} {A : ThermalReg W.thermalScale}
    {x : Cell W (A ◇ X)} {y : Cell W (A ◇ Y)} {z : Cell W (A ◇ Z)}
    {m : PMat Y X} {j : PMat Z Y}
    (h : Sends x y (overX A m)) (k : Sends y z (overX A j)) :
    Sends x z (overX A fun i => j i * m i) :=
  (h.trans k).congr (overX_mul_apply A j m)

lemma via_page
    {u : Cell W (pad X p)}
    {B : ∀ i, Matrix (Fin (p i)) (MeromorphicJets.Raw J (n i) (n i)) ℂ}
    (h₁ : Sends (sheet n a) u (overX X fun i => (B i).toCols₁))
    (h₂ : Sends (sheet n a) u (overX X fun i => (B i).toCols₂)) :
    Sends (page s P n a) u (overX X fun i => B i * s.graph P (n i) (n i)) := by
  have h := σ.easy X
  have k := (h₁.pre (h.crop_le ..)).add
    (via (m := curve s P n n) (h.crop_sends ..) h₂)
  have e := overX_add X (fun i => (B i).toCols₁)
    (fun i => (B i).toCols₂ * curve s P n n i)
  refine k.congr fun i => (congrFun e.symm i).trans (congrArg (atop X i) ?_)
  unfold MeromorphicJets.Seed.graph
  beta_reduce
  conv => rhs; rw [← fromCols_toCols (B i)]
  rw [fromCols_mul_fromRows, Matrix.mul_one]
  rfl

lemma via_net
    {u : Cell W (pad X p)} {r : ℝ}
    {B : ∀ i, Matrix (MeromorphicJets.Raw J (twice n i) (σ.half i)) (Fin (p i)) ℂ}
    (h₁ : Sends u (shift (sheet σ.half a) r) (overX X fun i => (B i).toRows₁))
    (h₂ : Sends u (shift (sheet (twice n) a) r) (overX X fun i => (B i).toRows₂)) :
    Sends u (shift (σ.net a) r)
      (overX X fun i => s.obst P (twice n i) (σ.half i) * B i) := by
  have h := σ.easy_odds X
  have k := (via (j := -curve s P σ.half (twice n)) h₁
    ((h.sends_spill ..).shift r)).add (h₂.post (shift_mono_left _ (h.le_spill ..)))
  have e := overX_add X
    (fun i => -curve s P σ.half (twice n) i * (B i).toRows₁) (fun i => (B i).toRows₂)
  refine k.congr fun i => (congrFun e.symm i).trans (congrArg (atop X i) ?_)
  unfold MeromorphicJets.Seed.obst
  beta_reduce
  conv => rhs; rw [← fromRows_toRows (B i)]
  rw [fromCols_mul_fromRows, Matrix.one_mul]
  rfl

omit [Nonempty J] [HasCellAction] in
lemma salvage
    {A B : ThermalReg W.thermalScale} {D L : ℝ} (d : Wide A D) (l : Wide B L)
    {x : Cell W (X ◇ A)} {y : Cell W (X ◇ B)}
    (hx : Strip x (cellO W _) R) (hy : Strip y (cellO W _) R)
    {Q Q' : PMat B A} {r : ℝ} (hr : 0 ≤ r)
    (h : Sends x (shift y r) (overX X Q'))
    (e : ∀ᶠ i in W.U, MeromorphicJets.eBound (Q i - Q' i) (-σ.expn * (n i).val)) :
    Sends x (shift y r) (overX X Q) := by
  have s := sends_strip hx hy (d.peer_left l X) le_rfl <|
    fare_overX X (σ.rare d l (Q := Q - Q') e)
  rw [overX_sub] at s
  have l : y ≤ shift y r := by simpa using shift_mono_right y hr
  exact ((s.post l).add h).congr fun _ => sub_add_cancel ..

def Near (j : J) (z : ι → S) : Prop :=
  ∀ᶠ i in W.U, ∃ w, 1 ≤ ‖w‖ ∧ ‖w‖ ≤ Real.exp σ.margin ∧ z i = MeromorphicJets.place (P j) w

variable [HasInterchange]

lemma fw (ha : ∀ i, Strip (a i) (cellO W X) R)
    (j : J) (hz : σ.Near j z) :
    Sends (page s P n a) (shift (copies p (a j)) (ε / 4))
      (jetMat s P t X n p z) := by
  obtain ⟨w, hw⟩ := skolem.mp hz
  obtain ⟨B,h⟩ := skolem.mp <| (σ.kit.and hw).mono fun i hi =>
    hi.1.rim_fw j (w i) hi.2.1 hi.2.2.1
  refine σ.salvage (σ.depth.shelf J) σ.slice.modes (σ.strip_page ha)
    (copies_strip p (ha j)) (by have := σ.pos; positivity)
    (σ.via_page (B := B) ?_ ?_) ?_
  · exact sends_rip σ.depth σ.slice (σ.fine (σ.depth.shelf J) σ.slice.modes
      (h.mono fun i hi r k => hi.2.1 r (.inl k))) a j
      (h.mono fun i hi r k => hi.2.2 r (.inl k))
  · exact sends_rip σ.depth σ.slice (σ.fine (σ.depth.shelf J) σ.slice.modes
      (h.mono fun i hi r k => hi.2.1 r (.inr k))) a j
      (h.mono fun i hi r k => hi.2.2 r (.inr k))
  · filter_upwards [h,hw] with i hi hx
    unfold lens
    rw [hx.2.2]
    exact hi.1

lemma bw (ha : ∀ i, Strip (a i) (cellO W X) R)
    (j : J) (hz : σ.Near j z) :
    Sends (copies p (a j)) (shift (σ.net a) (ε / 4)) (σ.back X z) := by
  obtain ⟨w, hw⟩ := skolem.mp hz
  obtain ⟨B,h⟩ := skolem.mp <| (σ.kit.and hw).mono fun i hi =>
    hi.1.rim_bw j (w i) hi.2.1 hi.2.2.1
  refine σ.salvage σ.slice.modes (σ.longSpan.shelf J)
    (copies_strip p (ha j)) (σ.strip_net ha) (by have := σ.pos; positivity)
    (σ.via_net (B := B) ?_ ?_) ?_
  · exact sends_sew σ.slice σ.shortSpan (σ.fine σ.slice.modes (σ.shortSpan.shelf J)
      (h.mono fun i hi r k => hi.2.1 (.inl r) k)) a j
      (h.mono fun i hi r k => hi.2.2 (.inl r) k)
  · exact sends_sew σ.slice σ.longSpan (σ.fine σ.slice.modes (σ.longSpan.shelf J)
      (h.mono fun i hi r k => hi.2.1 (.inr r) k)) a j
      (h.mono fun i hi r k => hi.2.2 (.inr r) k)
  · filter_upwards [h,hw] with i hi hx
    rw [hx.2.2]
    exact hi.1

/-! ## Putting it together -/

variable [IsSurface S] [CompactSpace S]

omit [Nonempty J] [Sound] [HasCellAction] [HasInterchange] [CompactSpace S] in
lemma rim {x : S} (hx : x ∉ ocean P) :
    ∃ j, x ∈ (P j).disk ∧ ∀ᶠ y in 𝓝 x, ∀ z : ι → S, (∀ i, z i ∈ MeromorphicJets.wet P) →
      Tendsto z W.U (𝓝 y) → σ.Near j z := by
  simp only [mem_ocean, not_forall, not_not] at hx
  obtain ⟨j,hj⟩ := hx
  obtain ⟨r,hr,leg⟩ := σ.hp.buffer
  let g := min r σ.margin
  have gp : 0 < g := lt_min hr σ.margin_pos
  have q : ((P j).add g).sound := (leg.puff_mono (min_le_left r σ.margin)).sound j
  refine ⟨j,hj,?_⟩
  filter_upwards [q.core_open.eventually_mem ((P j).disk_subset_core_add gp hj)]
    with y hy z wet lim
  filter_upwards [lim.eventually (q.core_open.eventually_mem hy)] with i hi
  obtain ⟨r,hr,u,e⟩ := q.exists_read gp.le (((P j).add g).core_subset_disk hi)
    (mem_sea.mp (wet i).2 j)
  refine ⟨Real.exp r * (u : ℂ), ?_, ?_, ?_⟩
  · simpa using Real.one_le_exp hr.1
  · simpa only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_exp] using Real.exp_le_exp.mpr (hr.2.trans (min_le_right ..))
  · rw [← e]
    simp [MeromorphicJets.place, Port.read, Port.radius_add, mul_assoc]

variable [Stabilize.{1,1}]

lemma sandwich (hz : ∀ i, z i ∈ MeromorphicJets.wet P)
    (ha : ∀ i, Strip (a i) (cellO W X) R)
    {u : S → Cell W X} (hu : Glow u (ocean P))
    (fill : ∀ j, ∀ x ∈ (P j).disk, u x = a j)
    {x : S} (hx : Tendsto z W.U (𝓝 x)) :
    Strip (jet s P t n p a z) (copies p (u x)) ε := by
  have hK : IsCompact (MeromorphicJets.wet P) :=
    ((bay_clopen P).isClosed.inter σ.hp.isClosed_sea).isCompact
  have inside (y : S) (hy : y ∈ MeromorphicJets.wet P) (ho : y ∈ ocean P) :
      MeromorphicJets.wet P ∩ ocean P ∈ 𝓝 y := by
    have o := σ.hp.isOpen_ocean.mem_nhds ho
    exact inter_mem (inter_mem ((bay_clopen P).isOpen.mem_nhds hy.1)
      (mem_of_superset o ocean_subset_sea)) o
  constructor
  · apply (σ.pushes hz a).le
    apply Sends.post _ (shift_mono_right _ (show ε / 4 ≤ ε by linarith only [σ.pos]))
    refine sends_mp (z := z) (r := ε / 4) hK inside σ.ready.coord (.const (page s P n a))
      ((hu.more p).shifted (ε / 4))
      (fun y => jetMat s P t X n p (fun _ => y)) ?_ (σ.peer_jet _)
      (fun l w => σ.fare_jet (z := l) X w) ?_ hz hx
    · refine Eventually.of_forall fun i x hx u v => ?_
      exact contMDiffAt_const.mul (σ.cur.hol_jets σ.ready _ _ x hx _ _)
    · intro x _ ho
      obtain ⟨j,hj,near⟩ := σ.rim ho
      filter_upwards [near] with y h z wet lim
      rw [fill j x hj]
      exact σ.fw (z := z) ha j (h z wet lim)
  · apply shift_neg_le_iff.mp
    apply σ.catch_net hz
    refine sends_mp (z := z) (r := ε / 4) hK inside σ.ready.coord (hu.more p)
      (.const (shift (σ.net a) (ε / 4)))
      (fun y => σ.back X (fun _ => y)) ?_ (σ.peer_back _)
      (fun l w => σ.fare_back (z := l) X w) ?_ hz hx
    · filter_upwards [σ.kit] with i hi x hx u v
      exact contMDiffAt_const.mul (hi.extra_hol x hx _ _)
    · intro x _ ho
      obtain ⟨j,hj,near⟩ := σ.rim ho
      filter_upwards [near] with y h z wet lim
      rw [fill j x hj]
      exact σ.bw (z := z) ha j (h z wet lim)

omit [HasInterchange] [Stabilize.{1,1}] in
lemma focus (X : ThermalReg W.thermalScale) (hz : ∀ i, z i ∈ MeromorphicJets.wet P) :
    Focus.{u} s P t X n p R C δ ε z where
  floats := σ.floats X hz
  pushes := σ.pushes hz
  lower := σ.lower hz
  upper := σ.upper hz
  squeeze h _ _ hf ha _ hx :=
    σ.sandwich hz ha (glow_filled h hf)
      (fun j _ hy => congrArg _ (hf.eq j hy)) hx

end Station

lemma views [MeromorphicJets.Streams] : Views.{u} := by
  intro S _ _ _ _ J _ _ _ s P hp hc t ht R
  obtain ⟨C,hC,b,_,c,ch,M₀,hM,good⟩ := stations hp (MeromorphicJets.Streams.current hp hc) ht R
  refine ⟨C,hC,c,ch,M₀,hM, fun M m ε e => ?_⟩
  obtain ⟨d,hd,k⟩ := good M m ε e
  exact ⟨d,hd, fun δ _ h _ _ _ _ X _ _ mesh _ hz =>
    (k δ h mesh).some.focus X hz⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths
