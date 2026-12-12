module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.StripCopies
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.GraphData


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice CAT Circuit Filter JetCost
open scoped Topology Kronecker

open Matrix
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {ι J : Type} {n : ι → ℕ+} {M r : ℝ}

/-- Insert a fixed setpoint. -/
def fixAt (u : J → ℝ) : ι → J → ℂ := fun _ j => u j

lemma fixAt_neg (u : J → ℝ) :
    fixAt (-u) = -(fixAt u : ι → J → ℂ) :=
  funext fun _ => funext fun _ => Complex.ofReal_neg _

def RealPartLimit (w : ThermalScale ι) (e : ι → J → ℂ) (u : J → ℝ) :=
  Tendsto (fun b j => (e b j).re) w.U (𝓝 u)

variable {e f : ι → J → ℂ} {u v : J → ℝ}

section
variable {w : ThermalScale ι}

lemma aims_fix (w : ThermalScale ι) (u : J → ℝ) : RealPartLimit w (fixAt u) u :=
  tendsto_const_nhds

lemma RealPartLimit.neg (h : RealPartLimit w e u) : RealPartLimit w (-e) (-u) :=
  Tendsto.neg h

lemma RealPartLimit.sub (h : RealPartLimit w e u) (k : RealPartLimit w f v) : RealPartLimit w (e - f) (u - v) :=
  Tendsto.sub h k

end

lemma mode_le {n : ℕ} (d : Wing) (i : Fin n) :
    |(d.mode i : ℝ)| ≤ n := by
  norm_cast
  cases d <;> rw [Wing.mode, abs_le] <;> omega

variable [Fintype J] [DecidableEq J] [Nonempty J]

/-! ## Shared diagonal estimate

For sweeps here; also changes of annulus strikes.
-/

abbrev DiagonalExponent (J : Type) (n : ι → ℕ+) := ∀ b, J × Fin (n b) → ℂ

def DiagonalGrowth (w : ThermalScale ι) (g : DiagonalExponent J n) (r : ℝ) :=
  ∃ k : ι → ℝ, Toll w (fun b => Real.exp (k b)) r ∧ ∀ᶠ b in w.U, ∀ i, |(g b i).re| ≤ k b

namespace DiagonalGrowth

open scoped Matrix.Norms.L2Operator
variable {w : ThermalScale ι} {g : DiagonalExponent J n}

def box (g : DiagonalExponent J n) (b : ι) :=
  diagonal fun i => Complex.exp (g b i)

def liftBox (X : ThermalReg w) (g : DiagonalExponent J n) :
    PMat (letter X J n) (letter X J n) :=
  overX X (box g)

omit [Fintype J] [DecidableEq J] [Nonempty J] in
lemma neg (h : DiagonalGrowth w g r) : DiagonalGrowth w (-g) r := by
  simpa only [DiagonalGrowth, Pi.neg_apply, Complex.neg_re, abs_neg] using h

omit [Nonempty J] in
lemma norm_le {b : ι} {k : ℝ} (h : ∀ i, |(g b i).re| ≤ k) :
    ‖box g b‖ ≤ Real.exp k := by
  rw [box, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
  intro i
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (h i))

omit [Nonempty J] in
lemma fare (h : DiagonalGrowth w g r) : Fare w (box g) r :=
  let ⟨_,k,p⟩ := h
  k.of_eventually_le (p.mono fun _ hb => norm_le hb)

lemma cancel (X : ThermalReg w) (g : DiagonalExponent J n) (b : ι) :
    liftBox X g b * liftBox X (-g) b = 1 := by
  rw [liftBox, liftBox, overX_mul_apply]
  simp [overX, box, ← Complex.exp_add]

lemma floats (h : DiagonalGrowth w g r) (X : ThermalReg w) :
    BoundedSurj w (letter X J n) (letter X J n) (liftBox X g) r :=
  ⟨.refl _, fare_overX X h.fare, _, cancel X g, fare_overX X h.neg.fare⟩

variable [Sound] [HasCellAction] [HasInterchange] {W : Env ι} {X : ThermalReg W.thermalScale}

lemma sends (h : DiagonalGrowth W.thermalScale g r) (hn : Span W.thermalScale n M) (a : J → Cell W X) :
    Sends (sheet n a) (shift (sheet n a) r) (liftBox X g) :=
  sends_sheets hn hn h.fare a (.of_forall fun _ _ _ hij =>
    diagonal_apply_ne _ (fun k => hij (congrArg _ k)))

lemma pin (h : DiagonalGrowth W.thermalScale g r) (hn : Span W.thermalScale n M) (a : J → Cell W X) :
    let A := sheet n a
    let D := liftBox X g
    Pushes A (project _ A D) D ∧ Strip (project _ A D) A r := by
  have p := pushes_project (h.floats X) (sheet n a)
  exact ⟨p, p.le (h.sends hn a), (Pushes.refl _).le
    (((h.neg.sends hn a).trans (p.sends.shift r)).congr (cancel X g))⟩

end DiagonalGrowth

/-! ## Mode sweep -/

section
variable {w : ThermalScale ι}

def sweep (X : ThermalReg w) (n : ι → ℕ+) (e : ι → J → ℂ) (d : Wing) :
    PMat (letter X J n) (letter X J n) :=
  overX X (dial n e d)

def modeLog (n : ι → ℕ+) (e : ι → J → ℂ) (d : Wing) : DiagonalExponent J n :=
  fun b i => e b i.1 * (d.mode i.2 : ℂ)

omit [DecidableEq J] [Nonempty J] in
lemma mode_log (n : ι → ℕ+) (e : ι → J → ℂ) (d : Wing) (b i) :
    |(modeLog n e d b i).re| ≤ ‖fun j => (e b j).re‖ * (n b).val := by
  rw [modeLog, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, mul_zero,
    sub_zero, abs_mul]
  exact mul_le_mul (norm_le_pi_norm (fun j => (e b j).re) i.1)
    (mode_le d i.2) (abs_nonneg _) (norm_nonneg _)

omit [DecidableEq J] [Nonempty J] in
lemma RealPartLimit.winder (h : RealPartLimit w e u) (hn : Span w n M) (d : Wing) :
    DiagonalGrowth w (modeLog n e d) (‖u‖ * M) :=
  ⟨_, toll_exp (((Tendsto.norm h).mul hn.tendsto).congr fun _ => mul_left_comm ..),
    .of_forall (mode_log n e d)⟩

omit [Nonempty J] in
lemma RealPartLimit.fare_dial (h : RealPartLimit w e u) (hn : Span w n M) (d : Wing) :
    Fare w (dial n e d) (‖u‖ * M) :=
  (h.winder hn d).fare

lemma RealPartLimit.fare (h : RealPartLimit w e u) (hn : Span w n M) (X : ThermalReg w) (d : Wing) :
    Fare w (sweep X n e d) (‖u‖ * M) :=
  fare_overX X (h.fare_dial hn d)

lemma RealPartLimit.easy (h : RealPartLimit w e u) (hn : Span w n M) (X : ThermalReg w) (d : Wing) :
    Easy (letter X J n) (letter X J n) (sweep X n e d) :=
  .of (.refl _) (h.fare hn X d)

lemma sweep_mul (X : ThermalReg w) (n : ι → ℕ+) (e f : ι → J → ℂ) (d : Wing) (b : ι) :
    sweep X n e d b * sweep X n f d b = sweep X n (e + f) d b := by
  rw [sweep, sweep, sweep, overX_mul_apply, overX, overX, dial, dial, dial, diagonal_mul_diagonal]
  simp only [Pi.add_apply, add_mul, Complex.exp_add]

lemma sweep_zero (X : ThermalReg w) (n : ι → ℕ+) (d : Wing) (b : ι) :
    sweep (J := J) X n 0 d b = 1 := by
  simp [sweep, overX, dial, diagonal_one]

lemma as_sweep (X : ThermalReg w) (n : ι → ℕ+) (u : J → ℝ) (d : Wing) :
    wage X n u d = sweep X n (fixAt u) d := rfl

lemma wage_cancel (X : ThermalReg w) (n : ι → ℕ+) (u : J → ℝ) (d : Wing) (b : ι) :
    wage X n u d b * wage X n (-u) d b = 1 := by
  rw [as_sweep, as_sweep, fixAt_neg, sweep_mul, add_neg_cancel, sweep_zero]

lemma wage_cancel' (X : ThermalReg w) (n : ι → ℕ+) (u : J → ℝ) (d : Wing) (b : ι) :
    wage X n (-u) d b * wage X n u d b = 1 := by
  simpa only [neg_neg] using wage_cancel X n (-u) d b

lemma floats_wage (hn : Span w n M) (X : ThermalReg w) (u : J → ℝ) (d : Wing) :
    BoundedSurj w (letter X J n) (letter X J n) (wage X n u d) (‖u‖ * M) :=
  ((aims_fix w u).winder hn d).floats X

lemma easy_wage (hn : Span w n M) (X : ThermalReg w) (u : J → ℝ) (d : Wing) :
    Easy (letter X J n) (letter X J n) (wage X n u d) :=
  (aims_fix w u).easy hn X d

end

section
variable [Sound] [HasCellAction] {W : Env ι} {X : ThermalReg W.thermalScale}

lemma pushes_clip (hn : Span W.thermalScale n M)
    (a : J → Cell W X) (u : J → ℝ) (L : ℝ) (d : Wing) :
    Pushes (shift (sheet n a) (-L)) (clipped n a u L d) (wage X n (-u) d) :=
  (pushes_project (floats_wage hn ..) _).shift (-L)

variable [HasInterchange]

lemma RealPartLimit.sends (h : RealPartLimit W.thermalScale e u) (hn : Span W.thermalScale n M)
    (a : J → Cell W X) (d : Wing) :
    Sends (sheet n a) (shift (sheet n a) (‖u‖ * M)) (sweep X n e d) :=
  (h.winder hn d).sends hn a

lemma clip_le (hn : Span W.thermalScale n M)
    {a a' : J → Cell W X} {H L : ℝ}
    (ha : ∀ i, a' i ≤ shift (a i) r)
    (he : ∀ i, |u i| ≤ H) (hL : r + H * M ≤ L) (d : Wing) :
    clipped n a' u L d ≤ sheet n a := by
  apply (pushes_clip hn a' u L d).le
  refine shift_sends.mpr (((aims_fix _ (-u)).sends hn a' d).post ?_)
  have hu : ‖u‖ ≤ H := (pi_norm_le_iff_of_nonneg
    ((abs_nonneg _).trans (he (Classical.arbitrary _)))).mpr he
  have e : sheet n a' ≤ shift (sheet n a) r := by
    rw [shift_sheet]
    exact sheet_mono n ha
  refine (shift_mono_left _ e).trans ?_
  dsimp only
  rw [shift_shift, norm_neg, neg_neg]
  exact shift_mono_right _ ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hu hn.pos.le)).trans hL)

end

variable {s : MeromorphicJets.Seed S J} {P : J → Port S}

section
variable {w : ThermalScale ι}

/-- Rebased matrix. -/
def cash (s : MeromorphicJets.Seed S J) (P : J → Port S) (X : ThermalReg w) (n : ι → ℕ+) (e : ι → J → ℂ) :
    PMat (letter X J n) (letter X J n) :=
  fun b => sweep X n e .plus b * (graphMat s P X n b * sweep X n (-e) .minus b)

lemma easy_cash (hr : Decay s P r) (hn : Span w n M) (X : ThermalReg w) (h : RealPartLimit w e u) :
    Easy (letter X J n) (letter X J n) (cash s P X n e) :=
  (h.easy hn X .plus).mul ((hr.easy X n).mul (h.neg.easy hn X .minus))

lemma cash_step (s : MeromorphicJets.Seed S J) (P : J → Port S) (X : ThermalReg w)
    (n : ι → ℕ+) (e f : ι → J → ℂ) :
    cash s P X n e =
      fun b => sweep X n (e - f) .plus b *
        (cash s P X n f b * sweep X n (f - e) .minus b) := by
  funext b
  simp only [cash, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (sweep _ _ (_ - _) _ _), sweep_mul, sweep_mul, sub_add_cancel,
    show -f + (f - e) = -e by abel]

lemma cash_fix (h : MeromorphicJets.Current s P) (X : ThermalReg w) (n : ι → ℕ+) (u : J → ℝ) :
    cash s P X n (fixAt u) = graphMat s (widen P u) X n := by
  funext b
  rw [cash, graphMat, graphMat, sweep, sweep, overX_mul_apply, overX_mul_apply,
    overX, overX]
  refine congrArg _ ?_ -- scalar matrix
  ext i j
  rw [dial, dial, diagonal_mul, mul_diagonal]
  change _ * (s.G .. * _) = s.G _ _ _ _ _
  unfold widen
  rw [h.scale, mul_left_comm, ← Complex.exp_add, Complex.ofReal_exp]
  simp only [Wing.mode, fixAt, Pi.neg_apply]
  push_cast
  ring_nf

lemma clip_scale (h : MeromorphicJets.Current s P) (X : ThermalReg w) (n : ι → ℕ+) (u : J → ℝ) (b : ι) :
    wage X n u .plus b * graphMat s P X n b =
      graphMat s (widen P u) X n b * wage X n u .minus b := by
  rw [← cash_fix h, cash, as_sweep, as_sweep, Matrix.mul_assoc, Matrix.mul_assoc,
    sweep_mul, neg_add_cancel, sweep_zero, Matrix.mul_one]

omit [Nonempty J] in
lemma current_decay (h : MeromorphicJets.Current s P) : ∃ r, Decay s P r :=
  exists_decay_of_add h.decay

lemma easy_widen (h : MeromorphicJets.Current s P) (hn : Span w n M) (X : ThermalReg w) (u : J → ℝ) :
    Easy (letter X J n) (letter X J n) (graphMat s (widen P u) X n) := by
  rw [← cash_fix h]
  exact easy_cash (current_decay h).choose_spec hn X (aims_fix w u)

end

variable [Sound] {W : Env ι}

/-! ## Changing basis -/

section
variable {A : ThermalReg W.thermalScale} {x x' y y' : Cell W A}
    {P₁ P₂ U V V' : PMat A A}

lemma crop_basis (h₁ : Easy A A P₁) (h₂ : Easy A A P₂)
    (e : ∀ b, P₂ b * U b = V b * P₁ b)
    (hx : Sends x x' U) (hy : Sends y y' V) :
    Sends (crop x y P₁) (crop x' y' P₂) U :=
  h₂.sends_crop_iff.mpr
    ⟨hx.pre (h₁.crop_le ..), ((h₁.crop_sends x y).trans hy).congr (fun b => (e b).symm)⟩

lemma leak_basis (h₂ : Easy A A P₂)
    (hu : Easy A A U) (hv : Easy A A V')
    (e : ∀ b, P₂ b * U b = V b * P₁ b)
    (e' : ∀ b, V' b * V b = 1)
    (hx : Sends x x' U) (hy : Sends y' y V') :
    leak x y P₁ ≤ leak x' y' P₂ := by
  rw [show P₁ = fun b => V' b * (P₂ b * U b) by
    funext b; rw [e, ← Matrix.mul_assoc, e', Matrix.one_mul]]
  exact (leak_via hu h₂ hv hx hy).trans_eq (dLeak_self ..)

end

variable [HasCellAction] {X : ThermalReg W.thermalScale}

lemma clip_page_leak (h : MeromorphicJets.Current s P) (hn : Span W.thermalScale n M)
    (a : J → Cell W X) (u : J → ℝ) (L : ℝ) :
    let c := clipped n a u L
    Pushes (shift (page s (widen P u) n a) (-L))
      (crop (c .minus) (c .plus) (graphMat s P X n)) (wage X n (-u) .minus) ∧
    tally s (widen P u) n M a =
      2 * Real.pi * (Fintype.card J * M) * leak (c .minus) (c .plus) (graphMat s P X n) := by
  have k := (current_decay h).choose_spec.easy X n
  have k' := easy_widen h hn X u
  have F (d : Wing) := (pushes_clip hn a u L d).sends
  have B (d : Wing) := (pushes_clip hn a u L d).inverse_sends (wage_cancel X n u d)
  have bw (b) := (clip_scale h X n u b).symm
  have fw (b) : graphMat s P X n b * wage X n (-u) .minus b =
      wage X n (-u) .plus b * graphMat s (widen P u) X n b := by
    rw [← cash_fix h, cash, ← fixAt_neg, ← as_sweep, ← as_sweep,
      ← Matrix.mul_assoc (wage X n (-u) .plus b), wage_cancel', Matrix.one_mul]
  dsimp only
  constructor
  · rw [page, ← k'.crop_shift]
    exact .of_inverse (wage_cancel' X n u .minus)
      (crop_basis k' k fw (F _) (F _))
      (crop_basis k k' bw (B _) (B _))
  rw [tally, ← k'.leak_shift _ _ (-L)]
  apply congrArg _
  exact le_antisymm
    (leak_basis k (easy_wage hn ..) (easy_wage hn ..) fw (wage_cancel X n u _) (F _) (B _))
    (leak_basis k' (easy_wage hn ..) (easy_wage hn ..) bw (wage_cancel' X n u _) (B _) (F _))

variable [HasInterchange]

lemma records_of_current (h : MeromorphicJets.Current s P) (X : ThermalReg W.thermalScale)
    (hn : Span W.thermalScale n M) :
    Records s P X n M := by
  obtain ⟨_,hr⟩ := current_decay h
  exact {
    fare := hr.fare X n
    easy := hr.easy X n
    tail h' _ _ k := fare_overX _ (h'.tail hn k)
    strips ha :=
      ⟨sheet_strip n ha, hr.page_strip n ha, spill_strip (sheet_strip n ha) (sheet_strip n ha)
        (.refl _) (hr.fare X n)⟩
    negative := hr.tally_neg n M
    nonneg := hr.tally_nonneg n hn.pos.le
    const := hr.tally_const n M
    lip := hr.tally_lip hn
    cutoff d k hm hl _ ha := d.tally_eq hn k hm hl ha
    clip_le ha he hL := clip_le hn ha he hL
    clip_scale := clip_scale h X n
    clip_push := pushes_clip hn
    clip_page a e L := (clip_page_leak h hn a e L).1
    widen_eq a e L := by
      dsimp only
      rw [(clip_page_leak h hn a e L).2, (hr.easy X n).leak_crop, Pace.ratio_self, one_mul]
  }

/-! ## Complex rebasing -/

lemma leak_cash_step (hr : Decay s P r) (hn : Span W.thermalScale n M)
    (a : J → Cell W X) (he : RealPartLimit W.thermalScale e u) (hf : RealPartLimit W.thermalScale f v) :
    leak (sheet n a) (sheet n a) (cash s P X n e) ≤
      leak (sheet n a) (sheet n a) (cash s P X n f) + 2 * (‖u - v‖ * M) := by
  let A := sheet n a
  let b := ‖u - v‖ * M
  have hb : 0 ≤ b := mul_nonneg (norm_nonneg _) hn.pos.le
  have i : Sends A (shift A b) (sweep X n (f - e) .minus) := by
    unfold b; rw [norm_sub_rev]
    exact (hf.sub he).sends hn _ _
  have k := easy_cash hr hn X hf
  rw [cash_step s P X n e f]
  refine (leak_via ((hf.sub he).easy hn X _) k ((he.sub hf).easy hn X _)
    i (sends_shift.mp ((he.sub hf).sends hn a _))).trans ?_
  rw [dLeak_self]
  refine (k.leak_change _ A _ A).trans ?_
  rw [Pace.ratio_self, one_mul, gap_eq_sub (le_shift A hb),
    gap_eq_sub (shift_le A (neg_nonpos.mpr hb)), vol_shift, vol_shift]
  exact le_of_eq (by unfold b A; ring)

lemma leak_cash_eq (h : MeromorphicJets.Current s P) (hn : Span W.thermalScale n M)
    (a : J → Cell W X) (he : RealPartLimit W.thermalScale e u) :
    leak (sheet n a) (sheet n a) (cash s P X n e) =
      leak (sheet n a) (sheet n a) (graphMat s (widen P u) X n) := by
  obtain ⟨_,hr⟩ := current_decay h
  rw [← cash_fix h]
  apply le_antisymm
  · simpa using leak_cash_step hr hn a he (aims_fix _ u)
  · simpa using leak_cash_step hr hn a (aims_fix _ u) he

lemma continuous_widen (h : MeromorphicJets.Current s P) (hn : Span W.thermalScale n M) (a : J → Cell W X) :
    Continuous (fun u => tally s (widen P u) n M a) := by
  obtain ⟨_,hr⟩ := current_decay h
  have hm := hn.pos
  unfold tally
  simp only [← cash_fix h]
  refine continuous_const.mul ((LipschitzWith.of_dist_le_mul
    (K := ⟨2 * M, by positivity⟩) ?_).continuous)
  intro u v
  rw [Real.dist_eq, abs_sub_le_iff, dist_eq_norm]
  change _ ≤ 2 * M * _ ∧ _ ≤ 2 * M * _
  rw [mul_assoc, mul_comm M]
  constructor
  · exact sub_le_iff_le_add'.mpr (leak_cash_step hr hn a (aims_fix _ u) (aims_fix _ v))
  · rw [norm_sub_rev]
    exact sub_le_iff_le_add'.mpr (leak_cash_step hr hn a (aims_fix _ v) (aims_fix _ u))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths
