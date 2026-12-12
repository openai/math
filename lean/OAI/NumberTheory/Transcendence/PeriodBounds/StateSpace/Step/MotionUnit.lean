module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionRate
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.CoreBounds
public import Mathlib.Topology.UniformSpace.Ascoli

/-!
# From estimates to the determinant-one action
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace PrefixActions

variable [Arena.Facts] [Arena.ReynoldsFact] [AmbientSpace.AmbientFacts]
  [CoreFacts] [CodeFacts] [PoolPass] [IdentityLaw]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

variable {g h : Matrix ι ι ℝ}

lemma implemented_local (hg : |g.det| = 1) {p} (hp : BatchCode g p)
    {x : StateSpace A t ι} (hx : x.Localized) :
    Tendsto (fun n => shot x (p n)) atTop (𝓝 (x.actUnit g).val) := by
  obtain ⟨a,hx⟩ := hx
  obtain ⟨K,k⟩ := hp
  obtain ⟨b,s⟩ := single (ι := ι) t.width a K
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    dist_nonneg) ?_ b.tendsto_fee)
  filter_upwards [b.ready_eventually 1] with n hn
  exact s le_rfl (x := x) hx hn hg (p n) (k n)

def rolled (g : Matrix ι ι ℝ) (z : AmbientSpace A t ι) : AmbientSpace A t ι :=
  AmbientSpace.form _ (fun n => run (code g n) (z.rep n))

lemma holds_rolled (hg : |g.det| = 1) {z : AmbientSpace A t ι} {f} (h : AmbientSpace.Holds f z) :
    AmbientSpace.Holds (fun n => run (code g n) (f n)) (rolled g z) := by
  obtain ⟨x,hx⟩ := (dense_localized (A := A) (t := t) (ι := ι)).nonempty
  have k := AmbientSpace.holds_of_tendsto
    ((implemented_local hg (batch_code hg) hx).mono_left AmbientSpace.filt_le)
  have a := AmbientSpace.holds_rep z
  refine (AmbientSpace.holds_form ((UL.Near.of_tendsto (a := dist z x.val) ?_).trans k.near)).congr_dist ?_
  · simp only [dist_run]
    exact a.dist (AmbientSpace.holds_rho (lives x))
  · simp only [dist_run]
    exact a.zero h

lemma iso_rolled (hg : |g.det| = 1) : Isometry (rolled g : AmbientSpace A t ι → _) :=
  Isometry.of_dist_eq fun x y => by
    have a := AmbientSpace.holds_rep x
    have b := AmbientSpace.holds_rep y
    refine tendsto_nhds_unique ((holds_rolled hg a).dist (holds_rolled hg b)) ?_
    simpa only [dist_run] using a.dist b

lemma wMap_rolled (hg : |g.det| = 1) : WMap (rolled g : AmbientSpace A t ι → _) :=
  by
    let r (n : ℕ) : A (box ι n) → A (box ι n) := run (code g n)
    exact UL.wMap (f := r) (fun _ => PreservesInterpolation.wMap_run _) (iso_rolled hg).continuous
      fun f z h => holds_rolled (f := f) (z := z) hg h

lemma val_unit (hg : |g.det| = 1) (x : StateSpace A t ι) : (x.actUnit g).val = rolled g x.val := by
  erw [actUnit, (holds_rolled hg (AmbientSpace.holds_rho (lives x))).form]
  refine val_map (f := rolled g ∘ val) ((iso_rolled hg).continuous.comp isometry_val.continuous)
    (fun y hy => ?_) x
  rw [Function.comp_apply, AmbientSpace.eq_of_tendsto (holds_rolled hg (AmbientSpace.holds_rho (lives y)))
    ((implemented_local hg (batch_code hg) hy).mono_left AmbientSpace.filt_le)]
  exact localized hy hg

lemma iso (hg : |g.det| = 1) : Isometry (actUnit g : StateSpace A t ι → _) :=
  Isometry.of_dist_eq fun x y => by
    rw [← dist_val, val_unit hg, val_unit hg, (iso_rolled hg).dist_eq, dist_val]

lemma wm (hg : |g.det| = 1) : WMap (actUnit g : StateSpace A t ι → _) := by
  apply wMap_of_val
  rw [show val ∘ (actUnit g : StateSpace A t ι → _) = rolled g ∘ val from funext (val_unit hg)]
  exact (wMap_rolled hg).comp wMap_val

lemma implemented (hg : |g.det| = 1) {p} (hp : BatchCode g p) (x : StateSpace A t ι) :
    Tendsto (fun n => shot x (p n)) atTop (𝓝 (x.actUnit g).val) := by
  have e : Equicontinuous (fun n y => shot (A := A) (t := t) y (p n)) := by
    refine Metric.equicontinuous_of_continuity_modulus _ tendsto_id _ (fun y z n => ?_)
    rw [shot, shot, AmbientSpace.dist_embed, dist_run]
    simpa [rho] using (lipschitz_restrict (radial n)).dist_le_mul y z
  exact (e x).tendsto_of_mem_closure
    (isometry_val.continuous.comp (iso hg).continuous).continuousWithinAt
    (fun _ => implemented_local hg hp) (dense_localized x)

lemma holds (hg : |g.det| = 1) {p} (hp : BatchCode g p)
    {x : StateSpace A t ι} {f} (h : AmbientSpace.Holds f x.val) :
    AmbientSpace.Holds (fun n => run (p n) (f n)) (x.actUnit g).val :=
  (AmbientSpace.holds_of_tendsto ((implemented hg hp x).mono_left AmbientSpace.filt_le)).congr_dist
    (by simp only [dist_run]; exact (AmbientSpace.holds_rho (lives x)).zero h)

lemma one (x : StateSpace A t ι) : x.actUnit 1 = x := by
  have a := AmbientSpace.holds_rho (lives x)
  exact ext (((holds (g := 1) (by simp) (CodeLaw.one ι) a).congr (.of_forall fun _ => run_id _)).unique a)

lemma mul (hg : |g.det| = 1) (hh : |h.det| = 1) (x : StateSpace A t ι) :
    x.actUnit (g*h) = (x.actUnit h).actUnit g := by
  have m : |(g*h).det| = 1 := by simp [abs_mul, hg, hh]
  obtain ⟨J,j⟩ := batch_code hh
  obtain ⟨K,k⟩ := batch_code hg
  obtain ⟨L,l⟩ := CodeLaw.trans ι J K
  have b : BatchCode (g*h) (fun n => (code h n).trans (code g n)) :=
    ⟨L, fun n => l hh hg (j n) (k n)⟩
  have a := AmbientSpace.holds_rho (lives x)
  exact ext (((holds m b a).congr (.of_forall fun _ => run_seq ..)).unique
    (holds hg (batch_code hg) (holds hh (batch_code hh) a)))

-- continuity within arbitrary filters

lemma tends_one_local {x : StateSpace A t ι} (hx : x.Localized) :
    Tendsto (fun g => x.actUnit g) (𝓝[{g : Matrix ι ι ℝ | |g.det| = 1}] 1) (𝓝 x) := by
  obtain ⟨K,k⟩ := CodeLaw.near_one ι
  obtain ⟨a,h⟩ := hx
  obtain ⟨b,s⟩ := single (ι := ι) t.width a K
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  obtain ⟨n,d,small⟩ := ((b.ready_eventually 1).and
    (b.tendsto_fee.eventually (gt_mem_nhds (half_pos he)))).exists
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (k n)] with g hg r
  have i : |(1 : Matrix ι ι ℝ).det| = 1 := by simp
  have f := s le_rfl (x := x) h d i _ ((k n).self_of_nhds i)
  rw [one] at f
  rw [← dist_val]
  exact (dist_triangle_left ..).trans_lt (add_halves ε ▸ add_lt_add
    ((s le_rfl (x := x) h d hg _ (r hg)).trans_lt small) (f.trans_lt small))

lemma tends_one (x : StateSpace A t ι) :
    Tendsto (fun g => x.actUnit g) (𝓝[{g : Matrix ι ι ℝ | |g.det| = 1}] 1) (𝓝 x) := by
  let s := {g : Matrix ι ι ℝ | |g.det| = 1}
  have e : Equicontinuous (fun (g : s) (y : StateSpace A t ι) => y.actUnit g.val) :=
    Metric.equicontinuous_of_continuity_modulus _ tendsto_id _
      (fun _ _ g => ((iso g.property).dist_eq ..).le)
  have m : 1 ∈ s := by simp [s]
  rw [tendsto_nhdsWithin_iff_subtype m]
  exact (e x).tendsto_of_mem_closure continuousWithinAt_id
    (fun y hy => (tendsto_nhdsWithin_iff_subtype m _ _).mp (tends_one_local hy))
    (dense_localized x)

lemma tends {α : Type*} {l : Filter α} {g : Matrix ι ι ℝ} (hg : |g.det| = 1)
    {k : α → Matrix ι ι ℝ} (hk : Tendsto k l (𝓝 g))
    (h : ∀ᶠ i in l, |(k i).det| = 1)
    {x : StateSpace A t ι} {y : α → StateSpace A t ι} (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => (y i).actUnit (k i)) l (𝓝 (x.actUnit g)) := by
  have k1 : Tendsto (fun i => k i * g⁻¹) l (𝓝 1) := by
    rw [← Matrix.mul_nonsing_inv g (det_unit hg)]
    exact hk.mul_const _
  have d : ∀ᶠ i in l, |(k i * g⁻¹).det| = 1 :=
    h.mono fun i hi => by rw [Matrix.det_mul, abs_mul, hi, abs_inv_det hg, mul_one]
  refine ((tends_one (x.actUnit g)).comp
    (tendsto_nhdsWithin_iff.mpr ⟨k1,d⟩)).congr_dist ?_
  have z := (tendsto_const_nhds (x := x)).dist hy
  rw [dist_self] at z
  refine z.congr' ?_
  filter_upwards [h,d] with i hi di
  rw [Function.comp_apply, ← mul di hg, mul_assoc, Matrix.nonsing_inv_mul _ (det_unit hg),
    mul_one, (iso hi).dist_eq]

lemma len [CoreBoundFacts] (hg : |g.det| = 1) {x : StateSpace A t ι} (hx : x.Localized) :
    (x.actUnit g).length = x.length := by
  obtain ⟨K,k⟩ := batch_code hg
  obtain ⟨a,h⟩ := id hx
  obtain ⟨b,s⟩ := single (ι := ι) t.width a K
  have d := CoreBoundFacts.length_of_reps (localized hx hg)
    (fun n => run (code g n) (x.rho n)) b
    ((b.ready_eventually 1).mono fun n hn => (dist_comm ..).trans_le
      (s le_rfl (x := x) h hn hg _ (k n)))
  exact tendsto_nhds_unique d (by simpa only [DigitBand.len, Arena.length_run] using tendsto_length hx)

end PrefixActions

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
