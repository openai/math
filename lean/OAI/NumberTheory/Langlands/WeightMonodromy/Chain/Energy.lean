module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Stencil.Barrier

/-!
# Input and pad energies

Nonnegative envelopes of barriers. Radial input profile G and
pad at output. The same functions will later give finite PL fees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square MT Set

namespace Stencil

variable {J : Job} (P : Stencil J)

/-- Nonnegative envelope over stencil points. -/
def env (f : P.points → ℝ) := max 0 (Finset.univ.sup' Finset.univ_nonempty f)

lemma env_nn (f) : 0 ≤ P.env f := le_max_left ..
lemma le_env (f) (i) : f i ≤ P.env f :=
  le_max_of_le_right (Finset.le_sup' f (Finset.mem_univ i))
lemma env_le {f} {c} (hn : 0 ≤ c) (h : ∀ i, f i ≤ c) : P.env f ≤ c :=
  max_le hn (Finset.sup'_le _ _ (fun i _ => h i))

lemma env_eq {f} (h : 0 < P.env f) : ∃ i, P.env f = f i := by
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨i,(max_choice .. |>.resolve_left h.ne').trans e⟩

lemma continuous_env {X : Type*} [TopologicalSpace X] {f : X → P.points → ℝ}
    (h : ∀ i, Continuous fun x => f x i) :
    Continuous fun x => P.env (f x) :=
  continuous_const.max (Continuous.finset_sup'_apply _ (fun i _ => h i))

variable {s : Spot} {v v' x w : ℝ} {i : P.points}

/-- Low line ensuring coverage on the anchor prior band. -/
def low (J : Job) (s : Spot) (x : ℝ) := J.E * (2*(x/s.q) - 1)


/-- Input energy, to be cut off at large radius.
With optional bonus v for later use in K4. -/
def G (s : Spot) (v x : ℝ) :=
  max (low J s x) (P.env fun i => P.ray s i x + v * i.val)

lemma G_nn (s v x) : 0 ≤ P.G s v x := le_max_of_le_right (P.env_nn _)

lemma G_ray (s v x i) : P.ray s i x + v * i.val ≤ P.G s v x :=
  le_max_of_le_right (P.le_env (fun i => P.ray s i x + v * i.val) i)

lemma G_zero_ray (s x i) : P.ray s i x ≤ P.G s 0 x := by simpa using P.G_ray s 0 x i

lemma G_prior (hs : J.Fit s) (hx : s.q ≤ x) (v) : J.E ≤ P.G s v x :=
  le_max_of_le_left (le_mul_of_one_le_right J.Epos.le
    (by linarith [ (one_le_div hs.pos).mpr hx ]))

lemma G_v (s) (h : v ≤ v') (x) : P.G s v x ≤ P.G s v' x := by
  apply max_le (le_max_left ..)
  apply P.env_le (P.G_nn ..)
  intro i
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (P.pos i).le)).trans (P.G_ray ..)

lemma G_bottom (hs : J.Fit s) (hv : v ≤ J.H) (hx : |x| ≤ J.bottom) : P.G s v x = 0 := by
  apply le_antisymm _ (P.G_nn ..)
  apply max_le
  · have hx' : x / s.q ≤ 1/4 := (div_le_iff₀ hs.pos).mpr (by
      unfold Job.bottom at hx; linarith only [(abs_le.mp hx).2,hs.lo])
    exact mul_nonpos_of_nonneg_of_nonpos J.Epos.le (by linarith only [hx'])

  · exact P.env_le le_rfl (fun i =>
      (add_le_add le_rfl (P.charge i hv)).trans (P.ray_low hs i hx).le)

lemma continuous_G (s v) : Continuous (P.G s v) := by
  refine Continuous.max ?_ (P.continuous_env fun i => ?_)
  · unfold low; fun_prop
  · unfold ray line dev; fun_prop

def top := P.L * J.Q * (2*J.Q) + J.E

def clamp (i : P.points) (x w : ℝ) :=
  (2 * P.top / P.d) * (P.d - P.guard J.γ J.last i x w 0)

/-- Pad energy, with optional bonus v as a function of the lateral
momentum coordinates (on the chosen face, x is radius, w angle times x). -/
def pad (v x w : ℝ) :=
  P.env (fun i => min (P.line J.last i x + v*i.val) (P.clamp i x w))

lemma top_pos : 0 < P.top := add_pos
  (mul_pos (mul_pos P.Lpos J.Qpos) (mul_pos (by norm_num) J.Qpos)) J.Epos

lemma scale_pos : 0 < 2 * P.top / P.d :=
  div_pos (mul_pos (by norm_num) P.top_pos) P.dpos

lemma pad_nn (v x w) : 0 ≤ P.pad v x w := P.env_nn _

lemma le_pad (v x w i) :
    min (P.line J.last i x + v*i.val) (P.clamp i x w) ≤ P.pad v x w :=
  P.le_env (fun i => min (P.line J.last i x + v*i.val) (P.clamp i x w)) i

lemma pad_v (h : v ≤ v') (x w) : P.pad v x w ≤ P.pad v' x w :=
  P.env_le (P.pad_nn ..) (fun i =>
    (min_le_min (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (P.pos i).le)) le_rfl).trans
      (P.le_pad ..))

lemma continuous_pad {X : Type*} [TopologicalSpace X] {x w : X → ℝ}
    (hx : Continuous x) (hw : Continuous w) (v : ℝ) :
    Continuous (fun t => P.pad v (x t) (w t)) := by
  apply P.continuous_env
  intro i
  unfold clamp guard dev line
  fun_prop

lemma pad_peak (h : 0 < P.pad v x w) :
    ∃ i, P.pad v x w ≤ P.line J.last i x + v*i.val ∧
      P.pad v x w ≤ P.clamp i x w ∧
      P.guard J.γ J.last i x w 0 ≤ J.last.q*P.d ∧
      P.Near J.last i x := by
  obtain ⟨i,e⟩ := P.env_eq h
  have c := e.le.trans (min_le_right ..)
  have k : P.guard J.γ J.last i x w 0 ≤ J.last.q*P.d := by
    rw [Job.last,one_mul]
    exact (sub_pos.mp (pos_of_mul_pos_right (h.trans_le c) P.scale_pos.le)).le
  exact ⟨i,e.le.trans (min_le_left ..),c,k,P.guard_near J.fit_last i k⟩

lemma last_guard {z : ℝ}
    (h : P.guard J.γ J.last i x w z ≤ J.last.q*P.d) :
    1 < x ∧ x < J.Q ∧ (J.face,w/x) ∈ J.home := by
  have n := P.guard_near J.fit_last i h
  refine ⟨n.gt,by simpa [Job.last] using n.lt,J.t.mem_zone.mpr ⟨rfl,?_⟩⟩
  have m : x*(w/x) = w := mul_div_cancel₀ _ n.x_pos.ne'
  rw [← m] at h
  exact (guard_angle J.fit_last ⟨J.γ_pos.le,J.γ_lt.le.trans J.angle_le⟩ h).trans P.dangle

lemma pad_support (h : 0 < P.pad v x w) :
    1 < x ∧ x < J.Q ∧ (J.face,w/x) ∈ J.home := by
  obtain ⟨_,_,_,g,_⟩ := P.pad_peak h
  exact P.last_guard g

lemma guard_pad {z : ℝ} (hv : v ≤ J.H)
    (h : P.guard J.γ J.last i x w z ≤ J.last.q*P.d / 2) :
    P.line J.last i x + v*i.val ≤ P.pad v x w := by
  apply le_trans _ (P.le_pad v x w i)
  apply le_min le_rfl
  have b := P.last_guard (h.trans (half_le_self (mul_nonneg J.fit_last.pos.le P.dpos.le)))
  apply le_trans (b := P.top)
  · apply add_le_add _ (P.charge i hv)
    exact mul_le_mul_of_nonneg (mul_le_mul_of_nonneg_left (P.bound i) P.Lpos.le)
      (by linarith only [b.2.1,mul_pos J.fit_last.pos (P.pos i)])
      (mul_nonneg P.Lpos.le (P.pos i).le) (by linarith only [J.Qpos])

  · have a : P.guard J.γ J.last i x w 0 ≤ P.d / 2 := by
      rw [P.guard_le] at h ⊢
      simp only [Job.last,one_mul] at h ⊢
      refine ⟨h.1,h.2.1,?_⟩
      rw [abs_zero]
      linarith only [P.pos i,P.dpos]
    unfold clamp
    linarith only [mul_le_mul_of_nonneg_left a P.scale_pos.le,
      div_mul_cancel₀ (2 * P.top) P.dpos.ne']

end Stencil

namespace Job

variable (J : Job)

/-- Allowance for prior reading at anchor. -/
def debit := J.h + J.ε * J.b
def chip := J.T / J.m

lemma debit_ge : J.h ≤ J.debit := le_add_of_nonneg_right (mul_nonneg J.εpos.le J.bpos.le)
lemma debit_nonneg : 0 ≤ J.debit := J.h0.trans J.debit_ge
lemma mpos : 0 < (J.m : ℝ) := by exact_mod_cast J.one
lemma chip_pos : 0 < J.chip := div_pos J.Tpos J.mpos
lemma chip_total : J.m * J.chip = J.T := mul_div_cancel₀ _ J.mpos.ne'
lemma chip_le : J.chip ≤ J.T :=
  div_le_self J.Tpos.le (by exact_mod_cast J.one)

lemma bonus_le : J.T ≤ J.H := J.T_le.trans J.b_le

lemma chip_bound : J.chip ≤ J.b * (1-J.τ) * J.β := by
  have eq : (J.m : ℝ) * J.β = 1 - J.α := by
    rw [← J.share_last,J.share_eq]
    ring
  apply (mul_le_mul_iff_right₀ J.mpos).mp
  rw [J.chip_total,T,mul_left_comm (J.m : ℝ),eq,mul_assoc,mul_comm _ J.b]
  apply mul_le_mul_of_nonneg_left _ J.bpos.le
  have ea : J.α ≤ J.ε :=
    J.α_small.trans (pow_le_of_le_one J.εpos.le (J.tiny.trans (by norm_num)) (by decide))
  linarith only [ea,J.εpos,J.τtiny,mul_pos J.τpos J.αpos]

lemma bonus_bound : J.T ≤ J.b * (1-J.τ) := by
  rw [T,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [J.τtiny,J.εpos]) J.bpos.le

lemma debit_box : J.h * (1+J.τ) ≤ J.debit := by
  unfold debit
  linarith only [mul_le_mul_of_nonneg_left J.gap.le J.τpos.le, J.τH]

lemma debit_end : J.debit + J.T ≤ (1-J.τ) * J.H * (1-J.τ) := by
  unfold debit T
  have h : J.H = J.h + J.b := by unfold b; ring
  linarith only [h,J.τH,mul_pos J.εpos J.bpos,
    mul_nonneg (sq_nonneg J.τ) J.Hpos.le]

end Job

namespace Stencil

variable {J : Job} {P : Stencil J} {x w : ℝ} {i : P.points}

lemma Near.chip (h : P.Near J.right i x) : J.chip * i.val ≤ J.b * x := by
  apply (mul_le_mul_of_nonneg_right J.chip_bound (P.pos i).le).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left h.err.1 J.bpos.le

lemma Near.debit (h : P.Near J.left i x) : x * J.prior ≤ J.debit * i.val := by
  apply (mul_le_mul_of_nonneg_right h.err.2 J.prior_nonneg).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right J.debit_box (P.pos i).le)
  have eq : J.left.q * J.prior = J.h := mul_div_cancel₀ _ J.αpos.ne'
  rw [← eq]; exact le_of_eq (by ring)


lemma Near.debit_end (h : P.Near J.last i x) :
    (J.debit + J.T) * i.val ≤ (1-J.τ) * J.H * x := by
  apply (mul_le_mul_of_nonneg_right J.debit_end (P.pos i).le).trans
  rw [mul_assoc ((1-J.τ)*J.H)]
  exact mul_le_mul_of_nonneg_left (by simpa [Job.last] using h.err.1)
    (mul_nonneg (sub_nonneg.mpr J.τle) J.Hpos.le)

lemma Near.gain (h : P.Near J.last i x) : J.T * i.val ≤ J.b * x := by
  apply (mul_le_mul_of_nonneg_right J.bonus_bound (P.pos i).le).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [Job.last] using h.err.1) J.bpos.le

lemma pad_gain (h : 0 < P.pad J.T x w) :
    P.pad J.T x w - P.pad 0 x w ≤ J.b * x := by
  obtain ⟨i,a,b,_,n⟩ := P.pad_peak h
  apply le_trans _ n.gain
  rw [sub_le_comm]
  apply le_trans _ (P.le_pad 0 x w i)
  exact le_min (by linarith only [a])
    (by linarith only [b,mul_pos J.Tpos (P.pos i)])

end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
