module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Motion
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActClosure
import Mathlib.Tactic.LinearCombination

/-!
# Arbitrarily accurate simultaneous trials with both splittings

For positive time, the activation assumptions let us pick pairs
with costed heat comparisons. No charge involving the log of the
fine label except through the activation condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice

open EN

open Canvas Budget

variable {ι B : Type} [Fintype ι] {d : Budget} {F C : Lab finiteKit}

variable [AddCommGroup B]
  {H : Geo finiteKit} {D : ALab finiteKit} {w T : ℝ}
  {s : Job ι B d F C}

open Real _root_.Filter
open scoped Topology
variable [Subsingleton B]

private lemma shrink {e m : ℝ} (ht : 0 < T) (hw : 0 < w) (hm : 0 ≤ m)
    (he : 0 ≤ e) (h : (1 + m) * e ≤ actRatio d * T * w) :
    20 * √(T * e + T * √(T * e * (w * m))) + 4 * √(T * e) < actFee d * T * √w := by
  have a : T * e ≤ actRatio d * (T ^ 2 * w) := by
    calc
      _ ≤ T * (actRatio d * T * w) := by gcongr; nlinarith
      _ = _ := by ring
  have b : √(T * e * (w * m)) ≤ √(actRatio d)* (T * w) := by
    rw [← Real.sqrt_sq (show 0 ≤ T * w by positivity),
      ← Real.sqrt_mul (by have := d.positive; have := d.pos; unfold actRatio; positivity)]
    apply Real.sqrt_le_sqrt
    have k : 0 ≤ T * w * e := by positivity
    linear_combination (T * w) * h + k
  have c : T * e + T * √(T * e * (w * m)) ≤ (actRatio d + √(actRatio d)) * (T ^ 2 * w) := by
    linear_combination a + T * b
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt c)
    (by norm_num)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt a) (by norm_num))) ?_

  have r : 0 ≤ actRatio d := by have := d.positive; have := d.pos; unfold actRatio; positivity
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul r,
    Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq ht.le, actFee]
  have := d.positive
  linarith only [show 0 < d.ε * T * √w by positivity]

namespace Audience
section TrialPoints
variable {M : Lab finiteKit} {m : Msg ι B M} {J : Mark ι B D} {x : State H D.lab}
variable [ReadAPI] [RealAPI] [RayAPI]

private def Cuts (d : Budget) (m : Msg ι B M) (J : Mark ι B D) (w T : ℝ) (x : State H D.lab)
    (t : Trial ι B M) : Prop :=
  let A := t.stage.a.C; let N := t.stage.b.noise
  let y := compress m J T x; let z := t.input m J T x
  Ready A N T z →
    dist (chill z T) ((anchor H A.lab T ⊗ₑ 0) ⊗ₑ y) ≤ actFee d * T * √w ∧
    dist (flame z T) ((anchor H A.lab T ⊗ₑ anchor H N.lab T) ⊗ₑ warm y T)
        ≤ actFee d * T * √w

private lemma eventually_cuts (ht : 0 < T) (ok : OK w m J T x)
    (h : (1 + log (Nat.card M)) * cost m J T x ≤ actRatio d * T * w) :
    ∀ᶠ t in trials m J, Cuts d m J w T x t := by
  let y := compress m J T x
  let y' (t : Trial ι B M) := extract T (t.input m J T x)
  let b (e : ℝ) := 20 * √(T * e + T * √(T * e * rate H M)) + 4 * √(T * e)

  have lim : Tendsto (fun t => b (deficit T (Trial.input t m J T x)) + dist (y' t) y)
      (trials m J) (𝓝 (b (cost m J T x))) := by
    rw [show b (cost m J T x) = b (cost m J T x) + dist y y by simp]
    have bc : Continuous b := by unfold b; fun_prop
    exact ((bc.tendsto _).comp ok.calib.converges).add (ok.y.converges.dist tendsto_const_nhds)
  have lt : b (cost m J T x) < actFee d * T * √w := by
    unfold b
    rw [ok.good.rate]
    exact shrink ht ok.pos (log_nonneg (by exact_mod_cast Nat.card_pos)) ok.calib.nonneg h
  let := ok.good.split
  filter_upwards [lim.eventually (gt_mem_nhds lt)] with t small
  unfold Cuts
  intro A N y z ready
  have a := ready.active.successive
  rw [result, sub_self, anchor_zero] at a
  let S := anchor H A.lab T ⊗ₑ (0 : State H N.lab)
  have c := dist_triangle (chill z T) (S ⊗ₑ y' t) (S ⊗ₑ y)
  simp at c
  have k : dist (chill z T) (S ⊗ₑ y) + 4 * √(T * deficit T z) ≤ actFee d * T * √w := by
    apply le_trans _ small.le
    change _ ≤ b (deficit T z) + dist (y' t) y
    unfold b
    rw [add_right_comm (20 * _) (4 * _)]
    exact add_le_add (c.trans (add_le_add a le_rfl)) le_rfl
  exact ⟨(le_add_of_nonneg_right (by positivity)).trans k, (flame_cost ready y).trans k⟩

end TrialPoints

private lemma ev_below {g σ : ℝ} (a : Strip g σ) :
    ∀ᶠ k in abundant, Nonempty (Strip (σ / k.val) g) := by
  filter_upwards [ev_dvd _ a.count.pos] with k hk
  obtain ⟨n, e⟩ := hk
  refine ⟨Strip.get n (div_pos a.upper (by positivity)) a.pos ?_⟩
  rw [← mul_div_assoc, div_eq_iff (by positivity), e, Nat.cast_mul]
  calc
    _ = n * (a.count.val * g) := by rw [a.scale]
    _ = _ := by ring

private lemma ev_above {σ b : ℝ} (a : Strip σ b) :
    ∀ᶠ k in abundant, Nonempty (Strip b (k.val * σ)) := by
  filter_upwards [ev_dvd _ a.count.pos] with k hk
  obtain ⟨n, e⟩ := hk
  refine ⟨Strip.get n a.upper (mul_pos (by positivity) a.pos) ?_⟩
  rw [e, Nat.cast_mul, mul_comm (a.count.val : ℝ), mul_assoc, a.scale]

private lemma ev_mesh {σ r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in abundant, σ / k.val ≤ r := by
  filter_upwards [ev_large (σ / r)] with k hk
  rwa [div_le_iff₀ (by positivity), ← div_le_iff₀' hr]

omit [AddCommGroup B] [Subsingleton B] in
private lemma tables (s : Job ι B d F C) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in abundant, ∀ᶠ n in abundant,
      ∃ t : Table s, t.cb = homBox ι k n ∧ t.fb.Good r ∧ t.cb.Good r := by

  filter_upwards [ev_good ι hr, ev_mesh (σ := s.σ) (mul_pos hr s.σ₀_pos),
    ev_below (s.residue.trans s.auxSlice.depth)] with k hk sm rem
  filter_upwards [hk, ev_big hr, ev_above s.auxSlice.width] with n good big top
  obtain ⟨rem⟩ := rem
  obtain ⟨top⟩ := top
  let d := rem.trans s.restSlice.depth
  let f := d.slice (s.restSlice.width.trans top)
  let t : Table s := {
    mesh := _, side := _, top := top, rem := rem
    coarse := ⟨n, k⟩, fine := _, little := _
    f := f, c := ⟨s.σ_pos, rfl, rfl⟩
    l := d.slice s.jump
  }
  refine ⟨t, rfl, f.good sm ?_, good⟩
  rw [← mul_assoc]
  exact (s.jump.trans s.auxSlice.depth).limit.trans
    (le_mul_of_one_le_left s.σ_pos.le big)

private def snapTrial (a: Catalyst ι B) (b : Box ι) (L : V ι ≃ₗ[ℝ] V ι)
    {M : Lab finiteKit} (m : Msg ι B M) : Trial ι B M :=
  ⟨L, fun v => (snapV (b.mesh m.σ) (L (m.m v).1), 0), ⟨a, b⟩⟩

private lemma raw_near {σ r :ℝ} (hs : 0 < σ) (L : V ι ≃ₗ[ℝ] V ι) :
    NearId (cube ι σ) L r ↔ ∀ x, ‖L x - x‖ ≤ r*‖x‖ := by
  apply forall_congr'
  intro x
  rw [scaled_const hs, scaled_const hs, ← mul_div_assoc, div_le_div_iff_of_pos_right hs]

variable [RayAPI] [ReadAPI] [RealAPI]

private lemma ev_snap {M : Lab finiteKit} {m : Msg ι B M} {J : Mark ι B D} {x : State H D.lab}
    (ht : 0 < T) (ok : OK w m J T x)
    (h : (1 + log (Nat.card M)) * cost m J T x ≤ actRatio d * T * w)
    {σ : ℝ} (hs : 0 < σ) (e : m.σ = cube ι σ) (off : m.smooth = none) {g : ℝ} (hp : 0 < g) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ (a : Catalyst ι B) (b : Box ι) (L : V ι ≃ₗ[ℝ] V ι),
      (∀ x, ‖L x - x‖ ≤ r*‖x‖) →
      b.Good r → a.Covers (grid (b.mesh m.σ) B) (J.push L (.refl _)) →

      let t := snapTrial a b L m
      t.stage.Valid (t.msg m) (t.mark J) ∧ Cuts d m J w T x t ∧
      ∀ v, ‖(t.coord v).1 - (m.m v).1‖ ≤ g := by
  obtain ⟨ε, he, cuts⟩ := trials_basis.eventually_iff.mp (eventually_cuts ht ok h)
  have small : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ v : M, r * σ + r*‖(m.m v).1‖ ≤ g := by
    rw [eventually_all]
    intro v
    exact (continuousAt_id.mul_const σ |>.add
      (continuousAt_id.mul_const ‖(m.m v).1‖)).eventually
        (ge_mem_nhds (by simpa using hp))
  filter_upwards [Ioc_mem_nhdsGT he, small.filter_mono nhdsWithin_le_nhds] with r hr sm
  intro a b L near good cov t
  have pos := hr.1
  have trial : t.Good m J r := {
    change := e.symm ▸ (raw_near hs L).mpr near
    coord := fun v => snapV_close ok.msg.pos (b.mesh_pos ok.msg.pos) pos.le
      (good.mesh_bound ok.msg.pos) _
    tag := fun _ => Subsingleton.elim ..
    valid := ⟨cov, (by intro v hv; cases off.symm.trans hv),
      fun _ => mem_grid_iff.mpr (snapV_mem _ _)⟩
    box := good
  }
  refine ⟨trial.valid, cuts (trial.mono hr.2), ?_⟩
  intro v
  have c := trial.coord v
  rw [e, scaled_const hs, div_le_iff₀ hs] at c
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
    ((add_le_add c (near _)).trans (sm v))

lemma abundance (g : Game s H D w T) (ht : 0 < T) {δ : ℝ} (hp : 0 < δ) :
    ∃ L : V ι ≃ₗ[ℝ] V ι, NearId s.c.σ L δ ∧
        ∀ᶠ k in abundant, ∀ᶠ n in abundant,
          ∃ p : Pair s, p.Fit g ∧ p.change = L ∧ p.cb = homBox ι k n := by
  have wt := g.good.pos
  have dp := d.positive
  have f := ev_snap ht g.active.fine
    (g.active.fine_cost.trans (by
      unfold actRatio
      gcongr
      exact le_mul_of_one_le_left dp.le (by linarith [d.pos])))
    s.σ₀_pos s.setup.fine s.setup.fine_none s.g_pos
  have c := ev_snap ht g.active.coarse (by
    calc
      _ ≤ (1 + d.L) * (d.ε * T * w) := by
        have := g.active.coarse.calib.nonneg
        have := d.pos
        gcongr
        · exact s.setup.log_size
        · exact g.active.coarse_cost
      _ = ((1 + d.L) * d.ε) * T * w := by ring)
    s.σ_pos s.setup.coarse s.setup.coarse_none s.g_pos (d := d)
  obtain ⟨r, hr, f, c⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Set.Ioc 0 δ
    from Ioc_mem_nhdsGT hp).and (f.and c)).exists
  have J := g.active.coarse.mark
  have := J.lattice
  have pos := g.active.coarse.msg.pos
  obtain ⟨m, L, near, le⟩ := (IsML.ev_near g.J.J pos hr.1).exists
  refine ⟨L, near.mono hr.2, ?_⟩

  rw [s.setup.coarse, raw_near s.σ_pos] at near
  let J' := g.J.push L (.refl B)
  have valid : J'.Valid := J.push ..
  filter_upwards [tables s hr.1, ev_dvd _ m.pos] with k hk dvd
  have le' : J'.J ≤ grid (grain s.c.σ k) B :=
    le.trans (grid_le (fun i => tick_div_mem _ dvd))
  obtain ⟨a, model⟩ := valid.exists_models (grain_pos pos k) le'
  have cov := model.covers le_rfl le'
  filter_upwards [hk, cov.toValid.ev_full] with n tup full
  obtain ⟨t, tc, fg, cg⟩ := tup
  rw [← tc] at full
  let p : Pair s := {
    toTable := t
    a := a
    change := L
    fx := (snapTrial a t.fb L s.f).coord
    cx := (snapTrial a t.cb L s.c).coord
  }
  have mesh : cube ι p.mesh = grain s.c.σ k :=
    p.cm_mesh.symm.trans (by rw [show p.cb= _ from tc]; rfl)
  have ffull : p.fs.Full s.f.σ := by
    have side : p.fb.side s.f.σ = p.cb.side s.c.σ := by
      rw [s.setup.fine, s.setup.coarse, p.f.axes.2, p.c.axes.2]
    unfold Stage.Full
    change ∀ x ∈ grid (p.fb.side s.f.σ) B, _
    rw [side]
    exact full

  obtain ⟨fv, fc, fm⟩ := f a p.fb L near fg (by rw [p.fm_mesh, mesh]; exact cov)
  obtain ⟨cv, cc, cm⟩ := c a p.cb L near cg (by rw [p.cm_mesh, mesh]; exact cov)
  let := g.good.split
  let := g.good.control
  exact ⟨p, {
    models := by rw [mesh]; exact model
    f_valid := fv
    c_valid := cv
    f_full := ffull
    c_full := full
    f_matches := fm
    c_matches := cm
    f_heat := (fc (fv.ready valid g.active.fine.caps ffull)).1
    c_heat := (cc (cv.ready valid g.active.coarse.caps full)).2
  }, rfl, tc⟩

lemma exists_pair (g : Game s H D w T) (ht : 0 < T) : ∃ p : Pair s, p.Fit g := by
  obtain ⟨_, _, h⟩ := abundance g ht one_pos
  obtain ⟨_, h⟩ := h.exists
  obtain ⟨_, p, h, _⟩ := h.exists
  exact ⟨p, h⟩

end Audience
end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice
