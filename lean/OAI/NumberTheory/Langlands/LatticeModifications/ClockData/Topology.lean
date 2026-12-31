module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Interior of chambers

All the basic clock conditions are open in the indicated coordinates.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

open Filter Topology

variable {Leg : Type} (c : ClockData Leg)

lemma continuous_len : Continuous c.len := by
  unfold len
  fun_prop

lemma continuous_speed : Continuous c.speed := by
  refine continuous_pi fun i ↦ ?_
  exact ((continuous_apply (c.onset i)).comp c.continuous_len).inv₀ (fun t ↦ (c.len_pos t _).ne')

lemma continuous_time (i : c.Panel) (j) : Continuous (fun t ↦ c.time t i j) :=
  continuous_apply _

lemma continuous_extend : Continuous (c.extend (G := ℝ)) := by
  refine continuous_pi ?_
  rintro (i|i)
  · exact continuous_apply i
  · exact continuous_const

lemma continuous_shift : Continuous (fun x : (Leg → ℝ) × c.Color ↦ c.shift x.1 x.2) := by
  refine continuous_pi fun j ↦ ?_
  exact ((continuous_apply j).comp continuous_snd).add
    ((continuous_apply j.1).comp (c.continuous_extend.comp continuous_fst))

lemma continuous_shift_right (r) : Continuous (c.shift r) :=
  c.continuous_shift.comp (continuous_const.prodMk continuous_id)

lemma continuous_fold (p f) : Continuous (c.fold p f) :=
  c.continuous_shift_right _

lemma continuous_vol [Fintype Leg] : Continuous c.vol := by
  unfold vol
  fun_prop

variable {c} {t : c.Color}

lemma Before.eventually {i k} (h : c.Before t i k) :
    ∀ᶠ u in 𝓝 t, c.Before u i k := by
  unfold Before
  simp only [eventually_all]
  intro j j'
  exact (isOpen_lt (c.continuous_time _ j) (c.continuous_time _ j')).mem_nhds (h _ _)

variable [Finite Leg]

lemma Basic.eventually (h : c.Basic t) :
    ∀ᶠ u in 𝓝 t, c.Basic u := by
  have h₁ : ∀ᶠ u in 𝓝 t, ∀ i, StrictMono (c.time u i) := by
    simp only [StrictMono, eventually_all]
    intro i j k hjk
    exact (isOpen_lt (c.continuous_time i j) (c.continuous_time i k)).mem_nhds (h.mono i hjk)
  have h₂ : ∀ᶠ u in 𝓝 t, ∀ i j k,
      c.time u (.inl i) j - c.time u (.inl i) k < c.band := by
    simp only [eventually_all]
    intro i j k
    exact (isOpen_lt ((c.continuous_time _ j).sub (c.continuous_time _ k))
      continuous_const).mem_nhds (h.band_lt i j k)
  have h₃ : ∀ᶠ u in 𝓝 t, ∀ i,
      c.time u (.inr i) (1 : Fin 2) - c.time u (.inr i) (0 : Fin 2) < c.auxCap.val :=
    eventually_all.mpr fun i ↦
      (isOpen_lt ((c.continuous_time _ _).sub (c.continuous_time _ _))
        continuous_const).mem_nhds (h.aux i)
  filter_upwards [h₁, h₂, h₃] with u a b d
  exact ⟨a, b, d⟩

lemma Strict.eventually {l} (h : c.Strict l t) :
    ∀ᶠ u in 𝓝 t, c.Strict l u := by
  have h₁ : ∀ᶠ u in 𝓝 t, ∀ i k, c.Before t i k → c.Before u i k := by
    simp only [eventually_all]
    exact fun _ _ hik ↦ hik.eventually
  filter_upwards [h.basic.eventually, h₁] with u a b
  exact ⟨a, h.pairwise.imp (fun hik ↦ b _ _ hik)⟩

lemma Spread.eventually {b} (h : c.Spread b t) :
    ∀ᶠ u in 𝓝 t, c.Spread b u := by
  simp only [Spread, eventually_all]
  intro i j i' j'
  exact (isOpen_lt ((c.continuous_time _ j).sub (c.continuous_time _ j'))
    continuous_const).mem_nhds (h _ _ _ _)

lemma Chamber.eventually {p f} (h : c.Chamber p f t) :
    ∀ᶠ u in 𝓝 t, c.Chamber p f u := by
  have hh := (c.continuous_fold p f).tendsto t
  filter_upwards [hh.eventually h.strict.eventually, hh.eventually h.spread.eventually]
    with u a b
  exact ⟨a, b⟩

variable (c)

lemma isOpen_basic : IsOpen {t | c.Basic t} :=
  isOpen_iff_mem_nhds.2 (fun _ h ↦ Basic.eventually h)

lemma isOpen_strict (l) : IsOpen {t | c.Strict l t} :=
  isOpen_iff_mem_nhds.2 (fun _ h ↦ Strict.eventually h)

lemma isOpen_chamber (p f) : IsOpen {t | c.Chamber p f t} :=
  isOpen_iff_mem_nhds.2 (fun _ h ↦ Chamber.eventually h)

lemma image_len_mem_nhds (t : c.Color) {s : Set c.Color} (hs : s ∈ 𝓝 t) :
    c.len '' s ∈ 𝓝 (c.len t) := by
  let f : c.Color → c.Color := fun x j ↦ Real.log (x j)
  have ht : Tendsto f (𝓝 (c.len t)) (𝓝 t) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have hp : t j = Real.log (c.len t j) := (Real.log_exp _).symm
    rw [hp]
    exact (Real.continuousAt_log (c.len_pos t j).ne').tendsto.comp
      ((continuous_apply j).tendsto (c.len t))
  have pos : ∀ᶠ x in 𝓝 (c.len t), ∀ j, 0 < x j := by
    rw [eventually_all]
    intro j
    exact (isOpen_lt continuous_const (continuous_apply j)).mem_nhds (c.len_pos t j)
  filter_upwards [ht hs, pos] with x hx hp
  exact ⟨f x, hx, funext fun j ↦ Real.exp_log (hp j)⟩

lemma frequently_ratLen (t : c.Color) : ∃ᶠ u in 𝓝 t, c.RatLen u := by
  intro h
  let s := {u | ¬ c.RatLen u}
  have hs : s ∈ 𝓝 t := h
  have hd : DenseRange (fun (q : c.Jump → ℚ) j ↦ (q j : ℝ)) :=
    DenseRange.piMap (fun _ ↦ Rat.denseRange_cast)
  obtain ⟨x, ⟨q, hq⟩, u, hu, rfl⟩ :=
    ((mem_closure_iff_frequently.mp (hd (c.len t))).and_eventually
      (c.image_len_mem_nhds t hs)).exists
  exact hu (fun j ↦ ⟨q j, congrFun hq j⟩)

/-- Arbitrarily small, rational-length colors realizing any order. -/
lemma exists_short_strict {l : List Leg} (hl : l.Nodup) {b : ℝ} (hb : 0 < b) :
    ∃ t, c.RatLen t ∧ c.Strict l t ∧ ∀ j, t j ∈ Set.Ioo 0 b := by
  let m := min (min b c.band) c.auxCap.val
  have hm : 0 < m := lt_min (lt_min hb c.band_pos) (zero_lt_one.trans_le c.auxCap.property)
  obtain ⟨u, um, up, -⟩ := exists_seq_strictMono_tendsto' hm
  choose v vm vp _ using fun i ↦ exists_seq_strictMono_tendsto' (um (Nat.lt_succ_self i))
  let pos : c.Panel → ℕ := Sum.elim (Function.extend l.get Fin.val (fun _ ↦ 0)) (fun _ ↦ 0)
  have hp (i) : pos (.inl (l.get i)) = i.val :=
    hl.injective_get.extend_apply Fin.val (fun _ ↦ 0) i
  let t : c.Color := fun j ↦ v (pos j.1) j.2.val
  have ht (j) : t j ∈ Set.Ioo 0 m :=
    ⟨(up _).1.trans (vp _ _).1, (vp _ _).2.trans (up _).2⟩
  have ts : c.Strict l t := by
    refine ⟨⟨fun i _ _ lt ↦ vm _ lt, ?_, ?_⟩, ?_⟩
    · intro i j k
      have hbm : m ≤ c.band := (min_le_left _ _).trans (min_le_right _ _)
      exact (sub_lt_self _ (ht _).1).trans ((ht _).2.trans_le hbm)
    · intro i
      exact (sub_lt_self _ (ht _).1).trans ((ht _).2.trans_le (min_le_right _ _))
    · rw [List.pairwise_iff_get]
      intro i k lt j j'
      have w : pos (.inl (l.get i)) < pos (.inl (l.get k)) := by rw [hp, hp]; exact lt
      exact lt_of_lt_of_le (vp _ _).2 ((um.monotone w).trans (vp _ _).1.le)
  refine ((c.frequently_ratLen t).and_eventually (ts.eventually.and ?_)).exists
  rw [eventually_all]
  intro j
  have hbm : m ≤ b := (min_le_left _ _).trans (min_le_left _ _)
  exact (isOpen_Ioo.preimage (continuous_apply j)).mem_nhds
    (show t j ∈ Set.Ioo 0 b from ⟨(ht j).1, (ht j).2.trans_le hbm⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
