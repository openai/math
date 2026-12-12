module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.ConeRobustness
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.TangentCone
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Operator
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Isometries


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

open Filter _root_.Topology
open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

universe u

section Tangent

open SurfaceEnergy SurfaceEnergy.Tangent UniformSpace
open scoped NNReal

variable {X : Type*} [MetricSpace X] [Space X] (o : X)

lemma limit_vec (x y : X) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Tendsto (fun t => dist (radial o x (r*t)) (radial o y (s*t)) / t)
      (𝓝[>] 0) (𝓝 (dist (scale r (log o x)) (scale s (log o y)))) := by
  rw [scale_log, scale_log, Completion.dist_eq, TangentRay.dist_def]
  simp only [Real.coe_toNNReal _ hr, Real.coe_toNNReal _ hs]
  simpa only [mul_comm _ r, mul_comm _ s] using tangentDist_tendsto o x y hr hs

lemma limit_plain (x y : X) :
    Tendsto (fun t : I => dist (chord o x t) (chord o y t) / (t : ℝ)) (𝓝[>] 0)
      (𝓝 (dist (log o x) (log o y))) := by
  have h : Tendsto (fun t : I => (t : ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuous_subtype_val.continuousWithinAt, eventually_mem_nhdsWithin⟩
  simpa [Function.comp_def, radial] using
    (limit_vec o x y 1 1 zero_le_one zero_le_one).comp h

lemma time_neBot : (𝓝[>] (0 : I)).NeBot :=
  nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩

lemma log_dist (x y : X) : dist (log o x) (log o y) = tangent o x y := by
  have := time_neBot
  exact (limit_plain o x y).limUnder_eq.symm

lemma tangent_nonneg (x y : X) : 0 ≤ tangent o x y := by rw [← log_dist]; exact dist_nonneg

lemma tangent_le (x y : X) : tangent o x y ≤ dist x y := by
  rw [← log_dist]; exact dist_log_le ..

lemma limit_tangent (x y : X) :
    Tendsto (fun t : I => dist (chord o x t) (chord o y t) / (t : ℝ)) (𝓝[>] 0)
      (𝓝 (tangent o x y)) := log_dist o x y ▸ limit_plain o x y

lemma tangent_le_chord (x y : X) (t : I) :
    (t : ℝ) * tangent o x y ≤ dist (chord o x t) (chord o y t) := by
  rw [← log_dist, ← Tangent.dist_scale _ _ t.2.1, ← log_chord, ← log_chord]
  exact dist_log_le ..

lemma tangent_isometry {Y : Type*} [MetricSpace Y] [Space Y]
    {f : X → Y} (hf : Isometry f) (x y : X) :
    tangent (f o) (f x) (f y) = tangent o x y := by
  simp only [tangent, ← hf.map_chord, hf.dist_eq]

lemma tangent_continuous {Y : Type*} [TopologicalSpace Y]
    {f g : Y → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => tangent o (f y) (g y) := by
  simp_rw [← log_dist]
  fun_prop

def castRay (f : X → X) (v : TangentRay o) : TangentRay o := ⟨v.weight, f v.point⟩

lemma castRay_iso {f : X → X} (hf : Isometry f) (fo : f o = o) :
    Isometry (castRay o f) := by
  apply Isometry.of_dist_eq
  rintro ⟨r,x⟩ ⟨s,y⟩
  change tangentDist o (f x) (f y) ↑r ↑s = tangentDist o x y ↑r ↑s
  nth_rw 1 [← fo]
  exact tendsto_nhds_unique
    (tangentDist_tendsto _ _ _ r.coe_nonneg s.coe_nonneg)
    (by simpa only [radial, ← hf.map_chord, hf.dist_eq] using
      tangentDist_tendsto o x y r.coe_nonneg s.coe_nonneg)

lemma map_vector {f : X → X} (hf : Isometry f) (fo : f o = o) (x : X) (s : ℝ) :
    Completion.map (castRay o f) (scale s (log o x)) = scale s (log o (f x)) := by
  rw [scale_log, scale_log]
  exact Completion.map_coe (castRay_iso o hf fo).uniformContinuous _

variable {o}

lemma Unchanged.log {u v : X → X} (h : Unchanged o u v) (x : X) :
    Tangent.log o (u x) = Tangent.log o (v x) := by
  rw [← dist_eq_zero, log_dist, h.test]

lemma Unchanged.congr {u v u' v' : X → X}
    (h : Unchanged o u v) (h' : Unchanged o u' v') (x y : X) :
    tangent o (v x) (v' y) = tangent o (u x) (u' y) := by
  rw [← log_dist, ← log_dist, h.log, h'.log]

lemma Unchanged.le {u v u' v' : X → X}
    (h : Unchanged o u v) (h' : Unchanged o u' v') (x y : X) :
    tangent o (v x) (v' y) ≤ dist (u x) (u' y) :=
  (h.congr h' _ _).trans_le (tangent_le ..)

lemma unchanged_id (o : X) : Unchanged o id id :=
  ⟨isometry_id, isometry_id, rfl, rfl, fun _ => by rw [← log_dist, dist_self]⟩

def cone (o : X) : Cone o where
  T := Tangent o
  complete := inferInstance
  vector x s := scale s (log o x)
  dense := (Tangent.model o).2.2.1
  distance := limit_vec o
  log_dist x y := by simpa using log_dist o x y
  action {f} _ _ := Completion.map (castRay o f)
  act_iso hf fo := (castRay_iso o hf fo).completion_map
  act_vector hf fo x s _ := map_vector o hf fo x s
  unchanged {u v} h := by
    funext w
    refine Tangent.induction w (isClosed_eq Completion.continuous_map
      Completion.continuous_map) (fun x s _ => ?_)
    rw [map_vector o h.iso h.fixes, map_vector o h.iso' h.fixes', h.log]

theorem coneTheory : ConeTheory.{u} where
  time := time_neBot
  basics := fun o x y =>
    ⟨limit_tangent o x y, ⟨tangent_nonneg .., tangent_le ..⟩, tangent_le_chord o x y⟩
  model o := ⟨cone o⟩
  le := Unchanged.le

end Tangent

open Matrix Equiv Real Supply
open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice Circuit
open scoped Matrix.Norms.L2Operator Kronecker

variable {F : ThermalInput} {A : Safe F.C.mood}

namespace Perturb

section Zone

variable [Primed] {u v : A ⇝ A} {c : ℝ}

lemma zone (h : Perturb F A u.mat v.mat c) (kind : Kind) :
    Unchanged (zoneO kind F.C A) (u.act F.C) (v.act F.C) := by
  let Q := zoneO kind F.C A
  have vu : u.act F.C Q = v.act F.C Q :=
    Primed.strip h (by simpa using h.pos) (Strip.refl _ le_rfl)
  have vQ : v.act F.C Q = Q := Primed.fixes h.unit kind
  have uQ := vu.trans vQ
  have iso (g : A ⇝ A) : Isometry (g.act F.C («σ» := kind)) :=
    fun x y => g.twist.isometry_enter F.C (g.active F.C) x.point y.point
  refine ⟨iso u, iso v, uQ, vQ, fun x => ?_⟩
  -- Approximate by strip points
  suffices ∀ (y : Zone kind F.C A) (r : ℝ), Strip y Q r →
      tangent Q (u.act F.C y) (v.act F.C y) = 0 by
    exact tendsto_nhds_unique ((tangent_continuous Q (iso u).continuous
      (iso v).continuous).continuousAt.tendsto.comp (tendsto_clip x Q))
      (tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
        exact (this _ r (clip_strip _ _ hr)).symm))
  intro y r hyr
  have := time_neBot
  refine tendsto_nhds_unique (limit_tangent ..) (tendsto_const_nhds.congr' ?_)
  have evt : ∀ᶠ t : I in 𝓝[>] 0, 2*((t : ℝ) * r) < c :=
    (continuous_const.mul (continuous_subtype_val.mul continuous_const)).continuousWithinAt
      |>.eventually (gt_mem_nhds (by simpa using h.pos))
  filter_upwards [evt] with t ht
  have cut : Strip (chord Q y t) Q (t * r) := by
    simpa using (Strip.refl Q le_rfl).chord hyr t
  have := Primed.strip h ht cut
  rw [(iso u).map_chord, (iso v).map_chord, uQ, vQ] at this
  rw [this, dist_self, zero_div]

lemma hall (h : Perturb F A u.mat v.mat c) :
    Unchanged (hallO F.C A) (run u) (run v) := by
  rw [← funext (u.act_hall F.C), ← funext (v.act_hall F.C)]
  exact h.zone _

end Zone

section Amplification

variable {u v : A ⇝ A} {c : ℝ}

lemma pad (h : Perturb F A u.mat v.mat c) (B : Safe F.C.mood) :
    Perturb F (A ◇ B) (u ⨷ idG).mat (v ⨷ idG).mat c where
  pos := h.pos
  small := h.small.mono fun i hi => by
    change ‖u.mat i ⊗ₖ (1 : Matrix (B i) (B i) ℂ) - v.mat i ⊗ₖ 1‖ ≤ _
    have eq : u.mat i ⊗ₖ (1 : Matrix (B i) (B i) ℂ) - v.mat i ⊗ₖ 1 =
        (u.mat i - v.mat i) ⊗ₖ 1 :=
      Matrix.ext fun _ _ => (sub_mul ..).symm
    rwa [eq, l2_opNorm_kronecker, norm_one, mul_one]
  unit i := by
    change star (v.mat i ⊗ₖ (1 : Matrix (B i) (B i) ℂ)) * (v.mat i ⊗ₖ 1) = 1
    rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul,
      ← star_eq_conjTranspose, h.unit]
    simp

lemma amp [Primed] (h : Perturb F A u.mat v.mat c)
    {X : Type*} [MetricSpace X] [Space X] {o : X}
    {act : (A ⇝ A) → X → X} {kind : Kind} (ok : Amplifies F A kind o act) :
    Unchanged o (act u) (act v) := by
  have starts : act u o = o ∧ act v o = o := by
    have : Nonempty X := ⟨o⟩
    obtain ⟨_, B, put, -, rfl, eq, -⟩ := ok.dense.nonempty
    have z := (h.pad B).zone kind
    rw [← eq, ← eq v, z.fixes, z.fixes']
    exact ⟨rfl,rfl⟩
  refine ⟨ok.isometry u, ok.isometry v, starts.1, starts.2, ?_⟩
  have cl := isClosed_eq
    (tangent_continuous o (ok.isometry u).continuous (ok.isometry v).continuous)
    (continuous_const (y := (0 : ℝ)))
  intro x
  refine cl.closure_subset (closure_mono ?_ (ok.dense x))
  rintro _ ⟨B,put,iso,op,eq,y,rfl⟩
  change tangent o (act u (put y)) (act v (put y)) = 0
  rw [← op, ← eq, ← eq v, tangent_isometry _ iso]
  exact ((h.pad B).zone kind).test y

end Amplification

lemma raw (F : ThermalInput) (A : Safe F.C.mood) (u v : ∀ i, Matrix (A i) (A i) ℂ)
    (h : ∀ i, star (v i) * v i = 1) (n : ℕ) (c : ℝ) (hc : 0 < c)
    (near : ∀ᶠ i in F.b.U, ‖u i - v i‖ ≤
      exp (-c / (√(2 ^ n * (F.B i : ℝ)))⁻¹)) :
    ∃ c', Perturb F A u v c' := by
  obtain ⟨a, ha⟩ := F.lower
  have apos : 0 < a := by
    obtain ⟨i,-⟩ := near.exists
    exact pos_of_mul_pos_left ((F.b.step_pos i).trans_le (ha i)) (F.b.t_pos i).le
  refine ⟨c / a, div_pos hc apos, near.mono fun i hi => hi.trans ?_, h⟩
  have rb : 0 < (F.B i : ℝ) := Nat.cast_pos.mpr (F.b_pos i)
  rw [← neg_div, div_div, neg_div, neg_div, exp_le_exp, neg_le_neg_iff]
  apply div_le_div_of_nonneg_left hc.le (by positivity)
  refine le_trans ?_ (ha i)
  rw [F.step]
  exact inv_anti₀ (by positivity) (sqrt_le_sqrt
    (le_mul_of_one_le_left rb.le (one_le_pow₀ (by norm_num))))

end Perturb

lemma supply_amp [OperatorBounds] (F : ThermalInput) (A : Safe F.C.mood) {D : Type 1}
    (r : D → Safe F.C.mood) (slots : D → Type 1) :
    Amplifies F A .good ((supply F r).base slots (hallO F.C A))
      ((supply F r).gate) where
  isometry := (supply F r).gate_iso
  dense := by
    let S := supply F r
    have origin {B} (l : Layout S.reg slots B) :
        l.patch S.pad = hallO F.C B := by
      induction l with
      | nil => rw [Layout.patch]; rfl
      | one => rw [Layout.patch]; rfl
      | pair a b ha hb => rw [Layout.patch, ha, hb, ← Hall.hallO_pair]
    intro x
    refine S.induction isClosed_closure (fun t y => subset_closure ?_) x
    refine ⟨t.reg, S.put t, S.put_iso _, ?_, fun g z => ?_, y, rfl⟩
    · change S.put t (hallO F.C _) = S.base _ _
      rw [S.base_eq t, origin, ← Hall.hallO_pair]
    · rw [AdmissibleGate.act_hall, S.gate_put]

theorem Stone.of_prerequisites [Primed] : Stone.{u} := by
  refine ⟨inferInstance, fun [_] => ⟨?_, Perturb.zone, Perturb.amp, supply_amp⟩⟩
  intro F A u v det h n c hc near
  obtain ⟨r,p⟩ := Perturb.raw F A u v h n c hc near
  let g i : GL (A i) ℂ := GeneralLinearGroup.mk' (u i) <|
    invertibleOfNonzero (norm_ne_zero_iff.mp ((det i).symm ▸ one_ne_zero))
  let f i : GL (A i) ℂ := ⟨v i, star (v i), mul_eq_one_comm.mp (h i), h i⟩
  obtain ⟨⟨g',hg⟩,f',hf⟩ := Primed.hatch (u := g) (v := f) p
  have gm : g'.mat = u := funext hg
  have fm : f'.mat = v := funext hf
  exact ⟨g',f',gm,fm,r, by rwa [gm,fm]⟩

namespace Accurate

lemma perturb {u : ∀ i, Matrix (A i) (A i) ℂ} {p : ∀ i, Perm (A i)}
    (h : Accurate F A u p) :
    ∃ c, Perturb F A u (fun i => (p i).pmat ℂ) c := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨c,hc,he, fun i => by simp [star_eq_conjTranspose]⟩

lemma unchanged [Primed] {u : A ⇝ A} {p : ∀ i, Perm (A i)}
    (h : Accurate F A u.mat p) :
    Unchanged (hallO F.C A) (run u) (run (AdmissibleGate.perm p)) := by
  obtain ⟨_,hp⟩ := h.perturb
  exact Perturb.hall hp

open Rect

lemma gate {M E S : Safe F.C.mood} {u : ax M E S ⇝ ax M E S}
    {p : ∀ i, Perm (ax M E S i)} (h : Accurate F (ax M E S) u.mat p)
    (g : ∀ i, Perm (M i)) (side : Bool) :
    Accurate F (page M E S) (Rect.gate u g side).mat
      (fun i => opPerm (p i) (g i) side) := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c,hc,he.mono (fun i hi => ?_)⟩
  let l : GL (ax M E S i) ℂ := ⟨u.mat i, u.back i, u.forward i, u.backward i⟩
  rw [gate_mat _ _ _ _ (v := l) rfl, ← pm_val, ← op_perm, op_sub_norm]
  exact hi

end Accurate

open Rect

theorem Guarded.of_prerequisites [Primed] : Guarded where
  hatch {F A u p} h := by
    obtain ⟨_,hp⟩ := h.perturb
    exact (Primed.hatch (u := u) (v := fun i => pm ℂ (p i)) hp).1
  shift_le h bm x s :=
    (unchanged_id _).le h.unchanged (operand bm x s) (operand bm x s)
  distance_le h g bm x xh xj s := by
    unfold tanDistance output
    rw [gate_perm, gate_perm]
    exact (h.gate g false).unchanged.le (h.gate g true).unchanged _ _

section Relabel

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι} {M E S : Safe C.mood}

lemma shift_distance_eq {d : ∀ i, Perm (M i)} {u u' : ax M E S ⇝ ax M E S}
    (hu : ∀ i, (turn (d i)).pmat ℂ * u.mat i = u'.mat i * (turn (d i)).pmat ℂ)
    (x : Hall C E) (s : Hall C S) :
    let o := hallO C M
    run (AdmissibleGate.perm d) o = o ∧
    Rect.shift u o x s = Rect.shift u' o x s ∧
    ∀ {g g' : ∀ i, Perm (M i)}, (∀ i, d i * g i = g' i * d i) →
      ∀ xh xj : Hall C E,
        distance u g o x xh xj s = distance u' g' o x xh xj s := by
  intro o
  have fixed : run (AdmissibleGate.perm d) o = o := by
    -- as in MetricCompletion.ReferenceChoice, AuxiliaryCompletion.perm_origin
    apply Zone.ext
    rw [Hall.val_run]
    exact (DisplacementTheory.ok C).fixes (AdmissibleGate.twist (AdmissibleGate.perm d))
      (.of_on (.of_forall fun _ => .perm _)) (.of_on (.of_forall fun _ => .perm _))
  let T : ax M E S ⇝ ax M E S := (AdmissibleGate.perm d ⨷ idG) ⨷ idG
  have t i : T.mat i = (turn (d i)).pmat ℂ := by simp [T, turn, pmat_prodCongr]
  have fix y : run T (operand o y s) = operand o y s := by
    unfold T operand
    rw [run_par, run_par, run_id, run_id, fixed]
  refine ⟨fixed, ?_, ?_⟩
  · have op : u ⨟ T = T ⨟ u' := by
      apply AdmissibleGate.ext
      funext i
      rw [AdmissibleGate.mat_seq, AdmissibleGate.mat_seq, t, hu]
    rw [Rect.shift, ← dist_run T, ← run_seq, op, run_seq, fix]
    rfl
  · intro g g' hg xh xj
    let L : page M E S ⇝ page M E S := T ⨷ idG
    have ℓ i : L.mat i = (translate (d i)).pmat ℂ := by
      simp [L, t, translate, pmat_prodCongr]
    have op side : gate u g side ⨟ L = L ⨟ gate u' g' side := by
      apply AdmissibleGate.ext
      funext i
      let f (v : ax M E S ⇝ ax M E S) : GL (ax M E S i) ℂ :=
        ⟨v.mat i, v.back i, v.forward i, v.backward i⟩
      rw [AdmissibleGate.mat_seq, AdmissibleGate.mat_seq, ℓ,
          gate_mat _ _ _ _ (v := f u) rfl, gate_mat _ _ _ _ (v := f u') rfl]
      exact congrArg Units.val (op_change (hg i) (Units.ext (hu i)) side)
    have wind side : run L (output u g o x xh xj s side) =
        output u' g' o x xh xj s side := by
      rw [output, output, ← run_seq, op, run_seq, input]
      unfold L
      rw [run_par, run_id, fix]
    rw [distance, ← dist_run L, wind, wind]
    rfl

end Relabel

theorem Relabel.of_prerequisites [OperatorBounds] : Relabel where
  same := shift_distance_eq
  gate {ι m M E S} d u := by
    let T : ax M E S ⇝ ax M E S := AdmissibleGate.perm (fun i => turn (d i))
    refine ⟨invG T ⨟ u ⨟ T, fun i => ?_⟩
    change T.mat i * u.mat i = _ * T.mat i
    rw [AdmissibleGate.mat_seq, AdmissibleGate.mat_seq, mul_assoc]
    change _ = _ * (T.back i * T.mat i)
    rw [T.backward, mul_one]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
