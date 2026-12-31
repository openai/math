module

public import OAI.NumberTheory.Langlands.LatticeModifications.Revs
public import OAI.NumberTheory.Langlands.LatticeModifications.SeedPaint
public import OAI.NumberTheory.Langlands.Tiling

/-!
# Seed tiles on an offset mask

Two narrow collars: the first allows for a small extra offset on the
wide chip (if not the lead); the second for testing tile separation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed
open Real Set Filter MGL _root_.Topology
open scoped Pointwise Matrix.Norms.Operator

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {m : Micro}

def patch (m : Micro) := m.seedTile + 2 * m.coldSide

lemma patch_pos (m) : 0 < patch m :=
  add_pos m.seedTile_pos (mul_pos (by norm_num) (exp_pos _))

abbrev field (S : FieldSetup F) (m : Micro) := S.chart.cube (patch m)

lemma inside (S : FieldSetup F) (m : Micro) : S.chart.cube m.seedTile ⊆ field S m :=
  S.chart.cube_mono
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (exp_pos _).le))

structure Trim (S : FieldSetup F) (m : Micro) : Prop where
  badge (x : Chip) : x.radius = none → x.side m ≤ m.coldSide
  room : S.chart.cube m.seedTile * S.chart.cube m.coldSide ⊆ field S m
  drag : (field S m)⁻¹ * field S m ⊆ S.chart.cube m.paintSide
  close (x : AutoSpace S.n F) {g} (h : g ∈ field S m) :
    Pin.Close S m x ((Offset.adel g)⁻¹ • x)

structure Yard (S : FieldSetup F) (Ω : Jordan (Offset.Haar S.n F S.b)) (m : Micro)
    (δ : ℝ) where
  n : ℕ
  seed : Fin n → Offset S.n F
  low : (1-δ) * (Offset.Haar S.n F S.b).real Ω ≤ n * S.chart.mass m.seedTile
  high : n * S.chart.mass m.seedTile ≤ 2 * (Offset.Haar S.n F S.b).real Ω
  mem (i) {g} : g ∈ field S m → seed i * g ∈ Ω
  sep {i j g h} : g ∈ field S m → h ∈ field S m →
    (seed i * g)⁻¹ * (seed j * h) ∈ S.chart.cube m.coldSide → i = j

lemma Yard.center {Ω : Jordan (Offset.Haar S.n F S.b)} {δ} (Y : Yard S Ω m δ)
    (ok : S.OkLie) (i) : Y.seed i ∈ Ω := by
  simpa using Y.mem i (ok.chart_ok.toLocal.one_mem (patch_pos m).le)

private def brim (m : Micro) := patch m + 2 * m.coldSide

private lemma brim_pos (m : Micro) : 0 < brim m :=
  add_pos (patch_pos _) (mul_pos (by norm_num) (exp_pos _))

private lemma seed_lim : Tendsto Micro.seedTile Micro.growing (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun ε he => ?_,
    Eventually.of_forall Micro.seedTile_pos⟩
  simp only [dist_zero_right,norm_eq_abs]
  refine Micro.via_big fun _ h => ?_
  growth unfold [Micro.seedTile] [h.scale,he]

private lemma cold_lim : Tendsto Micro.coldSide Micro.growing (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun ε he => ?_,
    Eventually.of_forall fun _ => exp_pos _⟩
  simp only [dist_zero_right,norm_eq_abs]
  refine Micro.via_big fun _ h => ?_
  growth unfold [Micro.coldSide] [h.scale,he]

private lemma patch_lim : Tendsto patch Micro.growing (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    unfold patch; simpa using (tendsto_nhds_of_tendsto_nhdsWithin seed_lim).add
      ((tendsto_nhds_of_tendsto_nhdsWithin cold_lim).const_mul 2),
    Eventually.of_forall patch_pos⟩

private lemma brim_lim : Tendsto brim Micro.growing (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    unfold brim; simpa using (tendsto_nhds_of_tendsto_nhdsWithin patch_lim).add
      ((tendsto_nhds_of_tendsto_nhdsWithin cold_lim).const_mul 2),
    Eventually.of_forall brim_pos⟩

lemma trim (ok : S.OkLie) :
    ∀ᶠ m in Micro.growing, Trim S m := by
  obtain ⟨B,hB,h⟩ := ok.bound
  have est : ∀ᶠ m in Micro.growing,
      patch m + 2 * patch m ≤ m.paintSide ∧
      B * (patch m / 2) ≤ m.ordinaryBlur / (m.bandwidth * m.M ^ 500) := by
    refine Micro.via_big fun U big => Eventually.and ?_ ?_
    · growth unfold [patch,Micro.seedTile,Micro.coldSide,Micro.paintSide] [big.scale]
    · have dyad : ∀ᶠ m in U.f, 0 < m.ordinaryBlur ∧
          -(m.lg ^ 6) - log 2 < log m.ordinaryBlur :=
        Eventually.of_forall fun m => ⟨m.ordinaryBlur_pos,Speed.lt_log_dyad _⟩
      growth unfold [patch,Micro.seedTile,Micro.coldSide,Micro.bandwidth] [big.scale,dyad,hB]
  have t := tendsto_nhds_of_tendsto_nhdsWithin patch_lim
  have l := ok.chart_ok.toLocal
  filter_upwards [l.recenter seed_lim cold_lim,l.recenter patch_lim patch_lim, est,
    t.eventually (l.near_cube h), t.eventually l.bound] with m hr hd he hh hb
  constructor
  · intro x rad
    rw [x.side_canonical _ rad]
    exact exp_le_exp.mpr (neg_le_neg
      (rpow_le_rpow_of_exponent_le m.lg_gt.le (by linarith [x.expo_max])))
  · exact (mul_subset_mul Subset.rfl subset_union_left).trans hr.2
  · exact (mul_subset_mul subset_union_right Subset.rfl).trans
      (hd.1.trans (S.chart.cube_mono he.1))
  · intro x g hg
    refine .inr ⟨g,rfl,?_⟩
    intro b
    apply le_trans _ he.2
    cases b with
    | none => exact (hh g hg).trans (mul_le_mul_of_nonneg_left (hb g hg) hB.le)
    | some _ =>
      have := patch_pos m
      simpa [FieldSetup.move] using (show 0 ≤ B * (patch m / 2) by positivity)

private lemma ratio (S : FieldSetup F) :
    Tendsto (fun m : Micro => S.chart.mass m.seedTile / S.chart.mass (brim m))
      Micro.growing (𝓝 1) := by
  have t : Tendsto (fun m : Micro => m.coldSide / m.seedTile) Micro.growing (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    simp only [dist_zero_right,norm_eq_abs]
    refine Micro.via_big fun _ h => ?_
    growth unfold [Micro.coldSide,Micro.seedTile] [h.scale,he]
  have r : Tendsto (fun m : Micro => brim m / m.seedTile) Micro.growing (𝓝 1) := by
    simpa [brim,patch,add_div,mul_div_assoc,div_self (Micro.seedTile_pos _).ne']
      using ((t.const_mul 2).const_add 1).add (t.const_mul 2)
  simp only [CubeChart.mass,mul_div_mul_left _ _ S.chart.pos.ne', ← div_pow]
  simpa using (r.inv₀ one_ne_zero).pow S.g

lemma yard [Plaque.Tiling] (ok : S.OkLie)
    (Ω : Jordan (Offset.Haar S.n F S.b)) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) :
    ∀ᶠ m in Micro.growing, Nonempty (Yard S Ω m δ) := by
  let a := (Offset.Haar S.n F S.b).real Ω
  have a0 : 0 ≤ a := MeasureTheory.measureReal_nonneg
  obtain h | pos := a0.eq_or_lt
  · unfold a at h
    refine Eventually.of_forall fun m => ⟨⟨0,Fin.elim0,?_,?_,fun i => Fin.elim0 i,?_⟩⟩
    · rw [← h]; simp
    · rw [← h]; simp
    · intro i; exact Fin.elim0 i
  have e : 0 < δ*a/2 := by positivity
  filter_upwards [ok.chart_ok.toLocal.recenter patch_lim cold_lim,
    brim_lim.eventually (ok.chart_ok.pack Ω _ e),
    ((ratio S).const_mul (a-δ*a/2)).eventually
      (lt_mem_nhds (show (1-δ)*a < _ by linarith)),
    ((ratio S).const_mul (a+δ*a/2)).eventually
      (gt_mem_nhds (show _ < 2*a by linarith [mul_le_mul_of_nonneg_right hd pos.le]))]
  rintro m h ⟨Y,ct,mem,disj⟩ low high
  let r := S.chart.mass m.seedTile / S.chart.mass (brim m)
  have r0 : 0 ≤ r := div_nonneg (S.chart.mass_pos m.seedTile_pos).le
    (S.chart.mass_pos (brim_pos m)).le
  have ct' : _ ∧ _ := abs_le.mp ct
  have eq : Y.n * S.chart.mass m.seedTile = (Y.n * S.chart.mass (brim m)) * r := by
    rw [mul_assoc]; unfold r
    rw [mul_div_cancel₀ _ (S.chart.mass_pos (brim_pos m)).ne']
  have use : field S m ⊆ S.chart.cube (brim m) :=
    S.chart.cube_mono (le_add_of_nonneg_right (mul_nonneg (by norm_num) (exp_pos _).le))
  refine ⟨⟨Y.n,Y.center,?_,?_,?_,?_⟩⟩
  · rw [eq]
    exact low.le.trans (mul_le_mul_of_nonneg_right (by unfold a; linarith only [ct'.1]) r0)
  · rw [eq]
    exact le_trans (mul_le_mul_of_nonneg_right (by unfold a; linarith only [ct'.2]) r0) high.le
  · intro i g hg
    exact interior_subset (mem i (smul_mem_smul_set (use hg)))
  · intro i j g k hg hk hj
    by_contra ne
    have hi : Y.center j * k ∈ Y.center i • S.chart.cube (brim m) :=
      ⟨_, h.2 (mul_mem_mul hg (Or.inl hj)), by simp [smul_eq_mul,mul_assoc]⟩
    exact (disj ne).notMem_of_mem_left hi ⟨k,use hk,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Seed
