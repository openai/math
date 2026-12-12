module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Metric
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Rates

/-!
# Extending the axial metric from dense tests in temperature and rate

All signed intervals are contractions in their two real parameters.
Their distance, at fixed endpoints, also has a modulus of continuity
in the rate: add the excess bits and use contraction and triangle
inequality. This allows testing the axial metric countably.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

open Presentation Filter Topology Figure

variable [Sound] [Frames] {ι : Type} {s : Season ι} {X Y : ThermalReg s.thermalScale}

def plane (m : Model s) (hX : X.Warm) (c : ∀ i, Config (X i)) (p : ℝ × ℝ) :
    Space m.W (m.post X) :=
  (signed hX c p.1 p.2).pt m

def len (m : Model s) (hX : X.Warm) (c : ∀ i, Config (X i)) (p q : ℝ × ℝ) :=
  dist (plane m hX c p) (plane m hX c q)

/-- Flat model distance. -/
def model (r : ℝ) (p q : ℝ × ℝ) :=
  Real.sqrt (r / 2 * ((p.1 - q.1)^2 + (p.2 - q.2)^2))

variable {m n : Model s}

lemma len_eq_model (hm : Surface m)
    (hX : X.Warm) (c : ∀ i, Config (X i)) (p q : ℝ × ℝ) :
    len m hX c p q = model X.rate p q := by
  rw [model, ← hm.dist_signed_sq hX c, Real.sqrt_sq dist_nonneg]
  rfl

/-- All distance functions bounded by their model. -/
def Bound (m : Model s) : Prop :=
  ∀ {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i)) (p q : ℝ × ℝ),
    len m hX c p q ≤ model X.rate p q

lemma bound (hm : Surface m) (hn : DistanceContracts m n) : Bound n := by
  intro X hX c p q
  rw [← len_eq_model hm hX c]
  exact hn _ _

lemma Bound.continuous_plane (hm : Bound m) (hX : X.Warm) (c : ∀ i, Config (X i)) :
    Continuous (plane m hX c) := by
  rw [continuous_iff_continuousAt]
  intro q
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => hm hX c p q) ?_
  have h : Continuous (fun p => model X.rate p q) := by unfold model; fun_prop
  simpa [model] using h.tendsto q

variable [HasCellAction] [Basic m]

lemma len_eq (hX : X.Warm) (hY : Y.Warm)
    (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i))
    (h : ∀ i, (c i).n = (d i).n) (p q : ℝ × ℝ) :
    len m hX c p q = len m hY d p q := by
  obtain ⟨_, e⟩ := Basic.exists_signed_relabel (m := m) hX hY c d h
  unfold len plane
  rw [← e, ← e q.1, Basic.dist_relabel]

lemma Bound.tensor (hm : Bound m) (hX : X.Warm) (hY : Y.Warm)
    (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i))
    (p q : ℝ × ℝ) :
    dist (len m (hX.pair hY) (fun i => (c i).prod (d i)) p q) (len m hX c p q)
      ≤ model Y.rate p q := by
  apply le_trans _ (hm hY d p q)
  unfold len plane
  rw [Real.dist_eq, ← Basic.pt_prod_signed hX hY, ← Basic.pt_prod_signed hX hY]
  rw [← Basic.dist_prod_right (signed hX c _ _) _ (signed hY d q.1 q.2)]
  exact (abs_dist_sub_le ..).trans (Basic.dist_prod_left ..).le

lemma Bound.modulus (hm : Bound m) (hX : X.Warm) (hY : Y.Warm)
    (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i))
    (p q : ℝ × ℝ) :
    dist (len m hX c p q) (len m hY d p q)
      ≤ model (max (Y.rate - X.rate) 0) p q + model (max (X.rate - Y.rate) 0) p q := by
  obtain ⟨E, F, e, f, hE, hF, rE, rF, sizes⟩ := common hX hY c d
  rw [← rE, ← rF]
  refine (dist_triangle ..).trans <| add_le_add
    ((dist_comm _ _).le.trans (hm.tensor hX hE c e p q)) ?_
  rw [len_eq _ (hY.pair hF) _ (fun i => (d i).prod (f i)) sizes]
  exact hm.tensor hY hF d f p q

/-- Canonical register at a rational rate (clamped to ≥0). -/
abbrev standard (s : Season ι) (r : ℚ) : ThermalReg s.thermalScale :=
  post s.thermalScale fun i => tally (max (r : ℝ) 0) (s.eps i)

abbrev std (s : Season ι) (r : ℚ) (i : ι) : Config (standard s r i) := Config.bits _

omit [Sound] [Frames] [HasCellAction] in
lemma warm (s : Season ι) (r : ℚ) : (standard s r).Warm :=
  (rate_tally _ (le_max_right _ _)).warm

omit [Sound] [Frames] [HasCellAction] in
lemma rate_standard (s : Season ι) (r : ℚ) : (standard s r).rate = max (r : ℝ) 0 :=
  (rate_tally _ (le_max_right _ _)).hasRate.rate

lemma Bound.extend_width (hm : Bound m) (p q : ℝ × ℝ)
    (h : ∀ r : ℚ, len m (warm s r) (std s r) p q = model (standard s r).rate p q)
    (hX : X.Warm) (c : ∀ i, Config (X i)) :
    len m hX c p q = model X.rate p q := by
  have aux (r : ℝ) :
      dist (len m hX c p q) (model (max r 0) p q)
        ≤ model (max (max r 0 - X.rate) 0) p q + model (max (X.rate - max r 0) 0) p q := by
    induction r using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
    | hp =>
      unfold model
      exact isClosed_le (by fun_prop) (by fun_prop)
    | ih r =>
      rw [← rate_standard s r, ← h]
      exact hm.modulus _ _ _ _ _ _
  simpa [max_eq_left hX.nonneg, model] using aux X.rate

theorem Bound.axial (hm : Bound m)
    (h : ∀ r x y y' : ℚ, len m (warm s r) (std s r) (x, y) (x, y') =
      model (standard s r).rate (x, y) (x, y')) :
    Axial m := by
  intro X hX c
  refine Rat.denseRange_cast.induction_on₃ ?_ (fun x y y' => ?_)
  · have hp := hm.continuous_plane hX c
    apply isClosed_eq _ (by fun_prop)
    change Continuous (fun p : ℝ × ℝ × ℝ => len m hX c (p.1, p.2.1) (p.1, p.2.2) ^ 2)
    unfold len
    fun_prop
  · change len m hX c (x, y) (x, y') ^ 2 = _
    rw [hm.extend_width _ _ (fun r => h r x y y')]
    have hr := hX.nonneg
    rw [model, Real.sq_sqrt (by positivity)]
    simp

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width
