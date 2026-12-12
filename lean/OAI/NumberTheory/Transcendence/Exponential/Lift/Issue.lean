module

public import OAI.NumberTheory.Transcendence.Exponential.Lift.Build
import OAI.NumberTheory.Transcendence.Arith.Scale.Light
import OAI.NumberTheory.Transcendence.MatrixApprox.Height

/-!
# Synthesis, tuning and issue

Construct simultaneously working column instructions using the scale
sequence representatives, assuming resource bounds `CanIssue`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix Filter
open scoped Kronecker

set_option synthInstance.maxSize 1024

variable (P : Config)

/-!
## Synthesizing both complex actions

At the scale field, positional grading of the arithmetic taps agrees
with exact displacement shear. The two actions evaluated at ordinary
sequences therefore have negligible difference. We work on individual
blocks with all combinatorial parameters fixed; replication over jets
of growing length won't affect the entrywise bound.
-/

section

abbrev α := P.s.α

def seedTap : P.T → ℂ
  | (⟨i,k,j⟩,v) => P.s.u i k j v

lemma C_map :
    P.C.val.map P.α.ι = affMat P.s.d (P.s.V.P.val.map P.α.ι) 0 :=
  map_affMat_linear _ _ P.α.ι.toRingHom

lemma solder (d : P.Addr) (a : d.Arg) (b : Bool) :
    P.α.ι (P.signal d) • P.readX P.seedTap d a b =
      P.readX (P.link P.s.ev) d a b * P.C⁻¹.val.map P.α.ι := by
  suffices h :
      P.α.ι (P.signal d) • (P.readX P.seedTap d a b * P.C.val.map P.α.ι) =
      P.readX (P.link P.s.ev) d a b by
    rw [← h, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.map_mul,
      Units.mul_inv, Matrix.map_one, Matrix.mul_one] <;> simp
  ext i v
  refine congrFun (show P.α.ι (P.signal d) •
    ((P.readX P.seedTap d a b).row i ᵥ* P.C.val.map P.α.ι) =
    (P.readX (P.link P.s.ev) d a b).row i from ?_) v
  rw [signal, _root_.map_pow, C_map]
  rw [readX, readX, dirX, sense_x, sense_x, sum_vecMul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_vecMul, smul_comm]
  exact congrArg (_ • ·) (P.s.law _ _ j)

/-- Representatives for taps and interpolation nodes. -/
structure Feed where
  u : P.T → P.α.s.portableAlg
  E : ℕ → P.B.W → ℂ
  repU (t) : P.α.Rep (fun r => P.α.s.portableSpec r (u t)) (P.seedTap t)
  field (t) : ∀ᶠ r in P.α.ultra, (P.α.s.portableSpec r (u t) : ℂ) ∈ P.s.K
  repE (i) : P.α.Rep (fun r => E r i) (P.s.ev i)

lemma exists_feed : Nonempty P.Feed := by
  have tap (t : P.T) :
      ∃ z : P.α.s.portableAlg,
        P.α.Rep (fun r => P.α.s.portableSpec r z) (P.seedTap t) ∧
        ∀ᶠ r in P.α.ultra, (P.α.s.portableSpec r z : ℂ) ∈ P.s.K := by
    obtain ⟨⟨i,k,j⟩,v⟩ := t
    obtain ⟨x, hx, hr, hf⟩ := P.s.u_light i k j v
    obtain ⟨y, hy, he⟩ := hx.light'.floating.portable
    refine ⟨⟨y,hy⟩, hr.congr' he.symm, (he.and hf).mono fun r h => ?_⟩
    have e : (y r : ℂ) = x r := h.1
    exact show (y r : ℂ) ∈ P.s.K from e.symm ▸ h.2
  choose u hu hf using tap
  choose E hE using fun i => P.α.exists_rep (P.s.ev i)
  exact ⟨u, fun r i => E i r, hu, hf, hE⟩

/-- Rep for the part of shear before multiplying by the inverse comparison. -/
lemma rep_sense {l : ℕ → P.T → ℂ} {l₀ : P.T → ℂ}
    (hl : ∀ t, P.α.Rep (fun r => l r t) (l₀ t))
    (x : P.L.XDir ℤ) (i j) :
    P.α.Rep (fun r => (P.L.sense (l r) * castZ[ℂ] x) i j)
      ((P.L.sense l₀ * castZ[ℂ] x) i j) := by
  simp_rw [P.L.sense_mul, dotProduct]
  apply Scale.rep_sum
  intro t _
  exact (hl t).mul (P.α.rep_qbar (x (i,t) j))

namespace Feed
variable {P} (f : P.Feed)

def wireTap (r : ℕ) := P.α.s.portableSpec r ∘ f.u

lemma stable :
    ∀ᶠ r in P.α.ultra, ∀ M : P.Mode, P.emb M.σ ∘ f.wireTap r = P.taps (f.wireTap r) :=
  (eventually_all.mpr f.field).mono fun r h M =>
    funext fun t =>
      congrArg qbar.val ((mem_GK _).mp M.fixed (f.wireTap r t) (h t))

lemma rep_link (t : P.T) :
    P.α.Rep (fun r => P.link (f.E r) t) (P.link P.s.ev t) := by
  obtain ⟨⟨i,k,j⟩,v⟩ := t
  simp only [link, vecMul, dotProduct]
  apply Scale.rep_sum
  intro a _
  apply Scale.Rep.mul _ (P.α.rep_qbar (P.s.M i j a v))
  apply Scale.rep_sum
  intro w _
  exact (f.repE w).mul (P.α.rep_qbar (P.B.T i k w a))

/-- Exact shear for any X, also used in the gauges. -/
lemma rep_exact (x : P.L.XDir ℤ) (i j) :
    P.α.Rep (fun r =>
      (P.L.sense (P.link (f.E r)) * castZ[ℂ] x * P.C⁻¹.val) i j)
      ((P.L.sense (P.link P.s.ev) * castZ[ℂ] x * P.C⁻¹.val.map P.α.ι) i j) := by
  apply Scale.rep_sum
  intro k _
  exact (P.rep_sense f.rep_link x i k).mul (P.α.rep_const _)

variable (d : P.Addr) (a : d.Arg) (b : Bool)

/-- Shear from the arithmetic taps. -/
def heard (r : ℕ) := P.readX (P.taps (f.wireTap r)) d a b

lemma rep_heard (i j) :
    P.α.Rep (fun r => f.heard d a b r i j) (P.readX P.seedTap d a b i j) :=
  P.rep_sense f.repU _ _ _

end Feed

/-- Block construction respects scale reduction, by functoriality applied
over the ring of moderate sequences. -/
lemma rep_xBlock (p : P.L.PadRule ℂ) (z)
    {x : ℕ → P.L.Shear ℂ} {x₀ : P.L.Shear ℂ}
    (hx : ∀ i j, P.α.Rep (fun r => x r i j) (x₀ i j)) (i j) :
    P.α.Rep (fun r => P.L.xBlock p z (x r) i j)
      (P.L.xBlock (fun t => (p t).map P.α.ι) z x₀ i j) := by
  let x' : P.L.Shear P.α.s.mildRing := of fun i j => ⟨_, (hx i j).mild⟩
  let p' := fun t => (p t).map P.α.s.mildConst
  have hres :
      (P.L.xBlock p' z x').map P.α.residue.toRingHom =
        P.L.xBlock (fun t => (p t).map P.α.ι) z x₀ := by
    rw [map_xBlock]
    refine congrArg₂ (fun q y => P.L.xBlock q z y) ?_ ?_
    · exact funext fun t => Matrix.ext fun _ _ => P.α.valSeq_const _
    · exact Matrix.ext fun i j => (hx i j).2
  rw [← hres, map_apply]
  apply (P.α.rep_residue _).congr
  intro r
  exact congrFun (congrFun (P.L.map_xBlock p' z x' (P.α.s.mildSpec r).toRingHom) i) j

namespace Feed
variable {P} (f : P.Feed) (d : P.Addr) (a : d.Arg) (b : Bool)

lemma mild_heard (p z i j) :
    P.α.s.Mild (fun r => P.L.xBlock p z (f.heard d a b r) i j) :=
  (P.rep_xBlock p z (f.rep_heard d a b) i j).mild

/-- After grading, discrepancy is negligible. -/
lemma residual (p z i j) :
    P.α.s.Tiny (fun r =>
      P.L.xBlock p z (P.signal d • f.heard d a b r) i j -
      P.L.xBlock p z (P.target (f.E r) d a b) i j) := by
  have hs (i j) :
      P.α.Rep (fun r => (P.signal d • f.heard d a b r) i j)
        ((P.α.ι (P.signal d) • P.readX P.seedTap d a b) i j) :=
    (P.α.rep_const (P.signal d)).mul (f.rep_heard d a b i j)
  rw [P.solder d a b] at hs
  exact ((P.rep_xBlock p z hs i j).eq_iff_tiny
    (P.rep_xBlock p z (f.rep_exact (P.dirX d a b)) i j)).mp rfl

lemma height_xBlock (p z i j) :
    P.α.s.HeightO (fun r =>
      P.L.xBlock p z (P.readX (f.wireTap r) d a b) i j) := by
  let p' := fun t => (p t).map (algebraMap qbar P.α.s.portableAlg)
  let N := P.L.xBlock p' z (P.readX f.u d a b)
  have he (r) :
      P.L.xBlock p z (P.readX (f.wireTap r) d a b) =
      N.map (P.α.s.portableSpec r).toRingHom := by
    rw [map_xBlock, map_readX]
    rfl
  simp_rw [he]
  exact (P.α.s.portableSpec_portable (N i j)).height

end Feed

end

/-!
## Tuning

Take jet length an arbitrarily large fixed multiple of scale height,
then specialize at an ultrafilter-generic index. Thus mild-sized
quantities can be taken as small as needed (log-size compared to jet
length), while negligible discrepancies are tiny even at any fixed
exponential in jet length.

This covers all sequence-dependent costs at once: interpolation gets
adequate node separation, both decoders have low cost, and the graded
action of the X letter approximates its target.
-/

section

open Fintype Real

def length (n : ℕ × ℕ) := n.1 * P.α.h n.2
abbrev tick (n : ℕ × ℕ) := token (P.length n)
abbrev along : Filter (ℕ × ℕ) := atTop.curry P.α.ultra

lemma length_top : Tendsto P.length P.along atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ (P.α.pos n.2))
    (tendsto_fst.mono_left curry_le_prod)

lemma tick_top : Tendsto P.tick P.along atTop :=
  (tendsto_natCast_atTop_atTop.comp P.length_top).atTop_div_const (by norm_num)

lemma along_ultra : Tendsto Prod.snd P.along P.α.s.U :=
  tendsto_snd.mono_left curry_le_prod

lemma tick_nonneg (n) : 0 ≤ P.tick n := by unfold tick token; positivity

lemma tick_gain (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, c * P.α.s.B n.2 ≤ P.tick n / d := by
  rw [along, eventually_curry_iff]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1000*d*c))]
    with k hk
  exact Eventually.of_forall fun r => by
    rw [le_div_iff₀ hd, tick, token, le_div_iff₀ (by norm_num)]
    simp only [Scale.s_B, length, Nat.cast_mul]
    calc
      _ = 1000*d*c * (P.α.h r : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)

lemma tick_for_mild {x : ℕ → ℂ} (hx : P.α.s.Mild x) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, ‖x n.2‖ ≤ exp (P.tick n / d) := by
  obtain ⟨c, _, h⟩ := P.α.s.mild_iff.mp hx
  filter_upwards [P.along_ultra.eventually h, P.tick_gain c hd] with n hn hle
  exact hn.trans (exp_le_exp.mpr hle)

lemma tick_for_sep {x : ℕ → ℂ} (hx : ¬ P.α.s.Tiny x) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, exp (-(P.tick n / d)) ≤ ‖x n.2‖ := by
  obtain ⟨c, _, h⟩ := P.α.s.not_tiny_iff.mp hx
  filter_upwards [P.along_ultra.eventually h, P.tick_gain c hd] with n hn hle
  exact le_trans (exp_le_exp.mpr (by rwa [neg_mul, neg_le_neg_iff])) hn

lemma tiny_along {x : ℕ → ℂ} (hx : P.α.s.Tiny x) :
    ∀ᶠ n in P.along, ‖x n.2‖ ≤ exp (-(P.A * (P.length n : ℝ))) := by
  rw [along, eventually_curry_iff]
  exact Eventually.of_forall fun k => by
    simpa only [Scale.s_U, Scale.s_B, neg_mul, mul_assoc, length, Nat.cast_mul]
      using P.α.s.tiny_iff.mp hx (P.A * (k : ℝ))

lemma ev_sep : P.Sep P.s.ev := by
  intro x y h
  have he := linearIndependent_iffₛ.mp P.s.ev_indep
    (fun i => ((x i).val : ℚ)) (fun i => ((y i).val : ℚ)) (by
      simpa only [Rat.cast_natCast, Rat.smul_def, node, dotProduct, mul_comm] using h)
  funext i
  exact ZMod.val_injective _ (by exact_mod_cast he i)

namespace Feed
variable {P} (f : P.Feed)

lemma rep_node (x : P.Nodes) :
    P.α.Rep (fun r => P.node (f.E r) x) (P.node P.s.ev x) := by
  apply Scale.rep_sum
  intro i _
  exact (f.repE i).mul (P.α.rep_qbar (x i).val)

lemma tame {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, Grid.Tame (P.tick n / d) (P.node (f.E n.2)) := by
  have hu := eventually_all.mpr fun x => P.tick_for_mild (f.rep_node x).mild hd
  have hl :
      ∀ᶠ n in P.along, ∀ x y : P.Nodes, x ≠ y →
        exp (-(P.tick n / d)) ≤ ‖P.node (f.E n.2) x - P.node (f.E n.2) y‖ := by
    simp only [eventually_all]
    exact fun x y h => P.tick_for_sep
      (mt ((f.rep_node x).eq_iff_tiny (f.rep_node y)).mpr (P.ev_sep.ne h)) hd
  exact (hu.and hl).mono fun n h => ⟨div_nonneg (P.tick_nonneg _) hd.le, h.1, h.2⟩

private lemma soaks (P : Config) (c d : ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ n in P.along, c * (P.tick n / e) + d ≤ P.tick n / 3 := by
  obtain ⟨e, he⟩ := exists_gt (max (6*c) 0)
  obtain ⟨he, ep⟩ := max_lt_iff.mp he
  refine ⟨e, ep, ?_⟩
  filter_upwards [P.tick_top.eventually (eventually_ge_atTop (6*d))] with n hn
  have h : 6*c * (P.tick n / e) ≤ P.tick n := by
    rw [← mul_div_assoc, div_le_iff₀ ep, mul_comm _ e]
    exact mul_le_mul_of_nonneg_right he.le (P.tick_nonneg _)
  linarith

lemma sonde_ok :
    ∀ᶠ n in P.along, ∃ he : P.Sep (f.E n.2), ∀ M, (P.sonde he M).Small (P.tick n / 3) := by
  obtain ⟨e, ep, h⟩ := soaks P (card P.L.Cell * (P.pages * 2))
    (card P.L.Cell * (P.pages + log (card P.B.Label)))
  filter_upwards [h, f.tame ep] with n hn ht
  refine ⟨ht.injective, fun M =>
    (P.L.grid_small _ (P.wave_small ht.injective ht (P.freq M))).mono ?_⟩
  exact le_trans (le_of_eq (by ring)) hn

/-! ### Cost of tile gauges
Only finitely many different parameters can occur (apart from evaluation index).
-/

section Gauge
variable (a : GL P.T P.Zn) (c : P.Znˣ)

private def exactSys (r : ℕ) : P.L.System where
  C := P.C
  ℓ := P.link (f.E r)
  twist := a
  p := P.padC c
  padRep := P.padC_rep c

private abbrev MildMat (P : Config) (g : ℕ → Matrix P.L.Reg P.L.Reg ℂ) :=
  ∀ i j, P.α.s.Mild (fun r => g r i j)

private lemma mild_mat_mul {g h} (hg : MildMat P g) (hh : MildMat P h) :
    MildMat P (fun r => g r * h r) := by
  intro i j
  apply ExpScale.mild_sum
  exact fun k _ => (hg i k).mul (hh k j)

private lemma mild_XB (x y) :
    MildMat P (fun r => (f.exactSys a c r).XB x y) :=
  fun i j => (P.rep_xBlock (P.padC c)
    ((P.L.repeatRows a).val * castZ[P.Zn] x * y) (f.rep_exact x) i j).mild

private lemma mild_HB (g) :
    MildMat P (fun r => (f.exactSys a c r).HB g) :=
  fun i j => P.α.s.mild_const ((f.exactSys a c 0).HB g i j)

private lemma mild_YB (y) :
    MildMat P (fun r => (f.exactSys a c r).YB y) :=
  fun i j => P.α.s.mild_const ((f.exactSys a c 0).YB y i j)

private lemma here_eventually (s : P.L.Shell P.H) :
    ∀ᶠ n in P.along, (P.baseChart.here (f.exactSys a c n.2) s).Small (P.tick n / 3) := by
  let g r := P.baseChart.here (f.exactSys a c r) s
  let x := P.baseChart.repX (f.exactSys a c 0) s
  have h : MildMat P (fun r => (g r).mat) := mild_mat_mul (f.mild_HB a c (P.tile s.2))
    (mild_mat_mul (f.mild_YB a c (P.baseChart.lo s)) (f.mild_XB a c x (P.baseChart.hi s)))
  have h' : MildMat P (fun r => (g r).inv) := mild_mat_mul (f.mild_XB a c (-x) (P.baseChart.hi s))
    (mild_mat_mul (f.mild_YB a c (-P.baseChart.lo s)) (f.mild_HB a c (P.tile s.2)⁻¹))
  have low (m) (hm : MildMat P m) :
      ∀ᶠ n in P.along, MatSmall (P.tick n / 3) (m n.2) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => P.tick_for_mild (hm i j) (by norm_num)
  exact ((low _ h).and (low _ h')).mono fun _ h => ⟨h.1,h.2⟩

end Gauge

lemma gauges_ok :
    ∀ᶠ n in P.along, ∃ he : P.Sep (f.E n.2),
      (P.refDecoder (P.length n) he).Small (P.tick n) ∧
      ∀ M, (P.saveDecoder (P.length n) M he).Small (P.tick n) := by
  have hr := eventually_all.mpr fun a => eventually_all.mpr fun c =>
    eventually_all.mpr (f.here_eventually a c)
  filter_upwards [f.sonde_ok, hr,
    P.tick_top.eventually (eventually_ge_atTop (3 * log (card P.L.Reg)))] with n hg hn hd
  obtain ⟨he, hs⟩ := hg
  refine ⟨he, ?_, fun M => ?_⟩
  · apply Coord.Small.reindex
    apply Coord.Small.symm
    exact Coord.blockDiagonal_small fun _ => (hs P.home).mono (by linarith [P.tick_nonneg n])
  · apply Coord.Small.reindex
    apply Coord.Small.symm
    refine Coord.blockDiagonal_small fun s => ?_
    have hl :
        ((P.chart _ M.σ).here (P.sys (f.E n.2) M.σ) s).Small (P.tick n / 3) :=
      hn (P.twist M.σ) (P.cyc M.σ) (s.1, P.head _ M s.2)
    exact (hl.comp (hs M)).mono (by linarith)

/-- Simultaneous tuning for all letters. -/
lemma tune :
    ∀ᶠ n in P.along, P.Tuned (P.length n) (f.wireTap n.2) (f.E n.2) := by
  have low :
      ∀ᶠ n in P.along, ∀ c z d a b, MatSmall (P.tick n)
        (P.L.xBlock (P.padC c) z (f.heard d a b n.2)) := by
    simp only [MatSmall, eventually_all]
    intro c z d a b i j
    simpa using P.tick_for_mild (f.mild_heard d a b (P.padC c) z i j) one_pos
  have err :=
    eventually_all.mpr fun c => eventually_all.mpr fun z => eventually_all.mpr fun d =>
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
    P.tiny_along (f.residual d a b (P.padC c) z i j)
  filter_upwards [P.along_ultra.eventually f.stable, f.gauges_ok, low, err]
    with n h hg hl he
  obtain ⟨sep, h₁, h₂⟩ := hg
  refine ⟨sep, h₁, h₂, fun M d a b => ?_, fun M d a b => ?_⟩
  · rw [P.map_mechX _ _ _ _ _ _ (h M)]
    apply MatSmall.route
    exact fun _ => hl _ _ d a b
  · rw [P.map_mechX _ _ _ _ _ _ (h M), grad_X, exact_X]
    intro i j
    rw [Matrix.sub_apply, rawX, rawX, route_apply, route_apply]
    split_ifs
    · exact he _ _ d a b i.1 j.1
    · rw [sub_zero, norm_zero]; exact exp_nonneg _

end Feed

end

/-!
## Paying for and issuing instructions

Jets have growing lengths but all arithmetic data outside the drive
have controlled *joint* height as they simply replicate an
already fixed finite layout of height O(scale). Thus we can issue
column instructions at unbounded price scale once all numerical
resource bounds are verified.
-/

section

open Instructions Real

private lemma tick_matHeight {X m n : Type} [Fintype X] [Fintype m] [Fintype n]
    (g : ℕ → X → Matrix m n qbar)
    (h : ∀ x i j, P.α.s.HeightO (fun r => g r x i j)) :
    ∀ᶠ n in P.along, MatHeight (P.tick n) (g n.2) := by
  obtain ⟨c, _, hc⟩ := P.α.s.isBigO_B_iff.mp
    (ExpScale.affineHeightO (fun z : X × m × n => h z.1 z.2.1 z.2.2))
  filter_upwards [P.along_ultra.eventually hc, P.tick_gain c one_pos] with k hk he
  exact matHeight_iff.mpr ((le_abs_self _).trans (hk.trans (by simpa using he)))

private lemma height_magnetX (f : P.Feed) :
    ∀ᶠ n in P.along, ∀ d b,
      MatHeight (P.tick n) (fun a => P.mechX (P.length n) (f.wireTap n.2) d a b) := by
  simp only [eventually_all]
  intro d b
  let g r (x : d.Arg × P.L.ZDir P.Zn) :=
    P.L.xBlock P.padQ x.2 (P.readX (f.wireTap r) d x.1 b)
  filter_upwards [P.tick_matHeight g (fun _ => f.height_xBlock _ _ _ _ _)] with n hn
  refine hn.restrict fun a i j => ?_
  rw [mechX, rawX, route_apply]
  split_ifs
  · exact fun _ => ⟨(a,_), _, _, rfl⟩
  · simp

private lemma height_magnetY :
    ∀ᶠ n in P.along, ∀ d b, SmallHeight (P.tick n) (P.mechY (P.length n) d b) := by
  simp only [eventually_all]
  intro d b
  filter_upwards [P.tick_matHeight
    (fun _ (_ : Unit) => P.L.yBlock (castZ[qbar] (P.dirY d b)))
    (fun _ _ _ => P.α.s.heightO_const _)] with n hn
  refine hn.restrict fun _ i j => ?_
  rw [mechY, rawY, route_apply]
  split_ifs
  · exact fun _ => ⟨(), _, _, rfl⟩
  · simp

/-- Remaining resource bounds. -/
public structure CanIssue : Prop where
  timed : ∀ᶠ m in atTop, P.Timed m
  drive (m : ℕ) : P.cost * m * log ((P.B.n : ℝ) * P.repCost * P.A) ≤ P.allowance m / 16
  cost : 2 ≤ P.repCost
  rep : SmallRep P.repCost P.rep

variable {P} (W : P.CanIssue)
include W

private lemma height_mech {m} (g : P.Instrument m) (b) :
    SmallHeight (P.allowance m / 16) (P.mech g b) := by
  have hh : MatHeight (P.allowance m / 16) g.mat :=
    matHeight_iff.mpr (g.height.trans (W.drive m))
  rw [mech, inflate, ← add_zero (_ / _)]
  exact ((hh.eval _).kronecker SmallHeight.one).reindex _ _

private lemma issue (f : P.Feed) :
    ∀ᶠ n in P.along, ∃ C : Columns P.B, C.Valid P.s.β P.wtMax (P.price (P.length n)) := by
  have instr : ∀ᶠ m in atTop, Nonempty (P.Instrument m) :=
    ((eventually_ge_atTop _).and (eventually_ge_atTop _)).mono
      fun _ h => P.works.gate W.cost h.1 h.2 W.rep
  filter_upwards [P.height_magnetX f, P.height_magnetY, f.tune,
    P.length_top.eventually (eventually_gt_atTop 0), P.length_top.eventually W.timed,
    P.length_top.eventually instr] with n hX hY U hz T hg
  have : NeZero (P.length n) := ⟨hz.ne'⟩
  obtain ⟨g⟩ := hg
  refine ⟨_, valid_columns T U g ?_⟩
  intro d
  have le : P.tick n ≤ P.allowance (P.length n) / 16 := by
    unfold tick token; linarith [T.spend, T.length]
  have hh (l) : MatHeight (P.allowance (P.length n) / 16)
      (fun a => P.letter (f.wireTap n.2) g d a l) := by
    cases l <;> simp only [letter]
    case X => exact (hX _ _).mono le
    case Y => exact ((hY _ _).mono le).const
    case H => exact (height_mech W g _).const
  refine ((MatHeight.list_prod (l := word) (fun l _ => hh l)).mono ?_).affineHeight_le
  rw [word_length]
  linarith [T.dim]

/-- Column instructions occur at arbitrarily high price. -/
public lemma CanIssue.frequent :
    ∃ᶠ D in atTop, ∃ C : Columns P.B, C.Valid P.s.β P.wtMax D := by
  obtain ⟨f⟩ := P.exists_feed
  have hp : Tendsto (P.price ∘ P.length) P.along atTop :=
    (tendsto_natCast_atTop_atTop.comp P.length_top).const_mul_atTop
      (by have := NeZero.pos P.B.b; positivity)
  intro h
  obtain ⟨k,hk⟩ := (eventually_curry_iff.mp ((issue W f).and (hp.eventually h))).exists
  obtain ⟨r,h₁,h₂⟩ := hk.exists
  exact h₂ h₁

end

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
