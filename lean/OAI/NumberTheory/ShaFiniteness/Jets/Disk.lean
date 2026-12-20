module
public import OAI.NumberTheory.ShaFiniteness.Section.Perturb
public import OAI.NumberTheory.ShaFiniteness.Jets.Conjugate
public import OAI.NumberTheory.RankCircuits.EC.DiskMax
public import Mathlib.Analysis.Complex.AbsMax

/-!
## Open disks and maximum principle, uniformly over all worlds

We always work on the algebraically closed field itself. At finite places,
including bad reduction, the maximum principle follows directly from
Green's kernel identity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Filter Topology

structure Disk (E : Geo) (w : World) where
  center : Pt
  r : ℝ
  pos : 0 < r
  small : w.loss 2 * r ≤ 1

namespace Disk

variable {E : Geo} {w : World} (D : Disk E w) {P Q : Pt} {f g : FF E} {A B : ℝ}

def dist (P) := E.rho w (P - D.center)
instance : Membership Pt (Disk E w) := ⟨fun D P => D.dist P < D.r⟩
lemma mem_iff : P ∈ D ↔ E.rho w (P - D.center) < D.r := Iff.rfl
lemma mem : D.center ∈ D := by simp [mem_iff, D.pos]
lemma le_one : D.r ≤ 1 := by mist only [D.small]

def shell : Filter Pt := comap D.dist (𝓝[<] D.r)

lemma near : ∀ᶠ P in D.shell, P ∈ D := tendsto_comap self_mem_nhdsWithin

lemma dist_lim : Tendsto D.dist D.shell (𝓝 D.r) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

lemma far {a : ℝ} (ha : a < D.r) : ∀ᶠ P in D.shell, a < E.rho w (P - D.center) :=
  D.dist_lim.eventually (lt_mem_nhds ha)

lemma avoid (Q) : ∀ᶠ P in D.shell, P ≠ Q := by
  by_cases h : Q ∈ D
  · exact (D.far (D.mem_iff.mp h)).mono fun P hp => by rintro rfl; exact lt_irrefl _ hp
  · exact D.near.mono fun P hp => by rintro rfl; exact h hp

lemma generic : D.shell ≤ cofinite := by
  exact le_cofinite_iff_eventually_ne.mpr D.avoid

section Ultra

variable [Mist.Ultra w.v]

lemma eq_disk (hp : P ∈ D) (Q) : Q ∈ D ↔ E.rho w (Q-P) < D.r := by
  rw [D.mem_iff] at *
  have h : Q-D.center = (Q-P)+(P-D.center) := by abel
  rw [h]
  constructor <;> intro h' <;> mist only [h', hp]

private lemma shell_neBot_fin : D.shell.NeBot := by
  have := E.rim_neBot w D.pos D.le_one
  apply Filter.Tendsto.neBot (f := fun z => pr z + D.center) (x := E.rim w D.r)
  rw [shell, tendsto_comap_iff]
  simpa [Function.comp_def, dist] using
    (show Tendsto (fun z => E.rho w (pr z)) (E.rim w D.r) (𝓝[<] D.r) from tendsto_comap)

lemma delta_const (hQ : Q ∉ D) (hp : P ∈ D) :
    E.delta w (P-Q) = E.delta w (D.center-Q) := by
  have h : D.r ≤ E.rho w (Q-D.center) := le_of_not_gt hQ
  have h' : D.r ≤ E.rho w (Q-P) := le_of_not_gt ((D.eq_disk hp Q).not.mp hQ)
  rw [D.mem_iff] at hp
  apply le_antisymm
  · rw [show P-Q = D.center-Q + (P-D.center) by abel]
    exact delta_add_lt (by rw [E.rho_sub_swap w D.center]; exact hp.trans_le h)
  · rw [show D.center-Q = P-Q + (D.center-P) by abel]
    exact delta_add_lt (by rw [E.rho_sub_swap w D.center, E.rho_sub_swap w P Q]; exact hp.trans_le h')

lemma delta_shell (hp : P ∈ D) (hQ : Q ∈ D) :
    ∀ᶠ X in D.shell, E.delta w (P-Q) ≤ E.delta w (X-Q) := by
  have hp' := (D.eq_disk hQ P).mp hp
  filter_upwards [D.near, D.far hp', D.far (D.mem_iff.mp hQ)] with X hx hx' hx''
  rw [E.delta_small w (hp'.trans_le D.le_one),
    E.delta_small w (((D.eq_disk hQ X).mp hx).trans_le D.le_one)]
  rw [show X-D.center = (X-Q)+(Q-D.center) by abel] at hx' hx''
  mist only [hx', hx'']

lemma max_shell_fin (hf : ∀ Q ∈ D, f.Reg Q) (hp : P ∈ D) :
    ∀ᶠ X in D.shell, w.v (f.eval P) ≤ w.v (f.eval X) := by
  rcases eq_or_ne (f.eval P) 0 with h|h
  · exact Eventually.of_forall fun X => by rw [h, map_zero]; exact w.v.nonneg _
  obtain ⟨d,hd⟩ := exists_div (jump_zero_iff.mpr h).ne
  have hp0 := (hd P).unique (jump_zero_iff.mpr h)
  obtain ⟨c,hc,hf'⟩ := hd.green_eq w
  let cost (Q X : Pt) := d Q • Real.log (E.delta w (X-Q))
  have : ∀ᶠ X in D.shell, ∀ Q ∈ d.support, cost Q P ≤ cost Q X := by
    rw [eventually_all_finset]
    intro Q hQ
    have ne : P ≠ Q := by rintro rfl; exact Finsupp.mem_support_iff.mp hQ hp0
    by_cases hQ' : Q ∈ D
    · filter_upwards [D.delta_shell hp hQ'] with X hx
      exact smul_le_smul_of_nonneg_left (Real.log_le_log
        (E.delta_pos w (sub_ne_zero.mpr ne)) hx) ((hd Q).van_iff.mp (hf Q hQ'))
    filter_upwards [D.near] with X hx
    simp only [cost, D.delta_const hQ' hp, D.delta_const hQ' hx, le_refl]
  filter_upwards [this, (Divisor.generic_zero d).filter_mono D.generic] with X hx hx0
  rw [hf' P hp0, hf' X hx0]
  apply mul_le_mul_of_nonneg_left _ hc.le
  simp only [Divisor.green, Real.exp_le_exp, Divisor.extend_apply]
  exact Finset.sum_le_sum hx

end Ultra

private lemma maximum_inf {s : ℂ ≃+* ℂ} (D : Disk E (.inf s))
    (hf : ∀ Q ∈ D, f.Reg Q) (hp : P ∈ D)
    (hb : ∀ᶠ X in D.shell, ‖s (f.eval X)‖ ≤ B) :
    ‖s (f.eval P)‖ ≤ B := by
  obtain ⟨r, hr, hr'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (eventually_comap.mp hb)
  obtain ⟨R, hrR, hR⟩ := exists_between (max_lt (D.mem_iff.mp hp) hr)
  obtain ⟨hpR, hrR⟩ := max_lt_iff.mp hrR
  have Rpos := (E.rho_nonneg ..).trans_lt hpR
  let C := E.T.chart.symm
  let U := C ⁻¹' Metric.closedBall 0 R
  have hU : IsCompact U := C.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall ..)
  let a := E.auto s D.center
  let Q (t : ℂ) := (E.auto s).symm (inc E a t)
  have q t : E.auto s (Q t) = inc E a t := (E.auto s).apply_symm_apply _
  have eq (t) (ht : ‖C t‖ ≤ R) : D.dist (Q t) = ‖C t‖ := by
    rw [dist, E.rho_inf, map_sub, q]
    simp only [inc, a, add_sub_cancel_left]
    apply norm_pr
    have h := D.small
    rw [World.loss_inf] at h
    exact ht.trans (by linarith)
  let F (t : ℂ) := (galois s f).eval (inc E a t)
  have hd : DifferentiableOn ℂ F (closure U) := by
    rw [hU.isClosed.closure_eq]
    intro t ht
    have ht' : ‖C t‖ ≤ R := by simpa [U] using ht
    have hq : D.dist (Q t) < D.r := by rw [eq t ht']; exact ht'.trans_lt hR
    have hf' : (galois s f).Reg (inc E a t) := by rw [← q, reg_galois]; exact hf _ hq
    exact (analytic hf').differentiableAt.differentiableWithinAt
  have hb' (t) (ht : t ∈ frontier U) : ‖F t‖ ≤ B := by
    have h := C.continuous.frontier_preimage_subset _ ht
    rw [frontier_closedBall _ Rpos.ne'] at h
    have ht' : ‖C t‖ = R := by simpa using h
    unfold F
    rw [← q, eval_galois]
    exact hr' (show R ∈ Set.Ioo r D.r from ⟨hrR,hR⟩) _ ((eq t ht'.le).trans ht')
  let t := C.symm (E.auto s (P-D.center)).up
  have ht : t ∈ U := by simpa [U, t, Pt.norm_up, E.rho_inf] using hpR.le
  have h : inc E a t = E.auto s P := by simp [inc, a, t, C, pr_up]
  have := Complex.norm_le_of_forall_mem_frontier_norm_le hU.isBounded
    ⟨hd.mono subset_closure, hd.continuousOn⟩ hb' (subset_closure ht)
  simpa only [F, h, eval_galois] using this

lemma maximum (hf : ∀ Q ∈ D, f.Reg Q) (hp : P ∈ D)
    (hb : ∀ᶠ X in D.shell, w.v (f.eval X) ≤ B) :
    w.v (f.eval P) ≤ B := by
  cases w with
  | inf => exact D.maximum_inf hf hp hb
  | fin =>
    have := D.shell_neBot_fin
    obtain ⟨_,a,b⟩ := ((D.max_shell_fin hf hp).and hb).exists
    exact a.trans b

instance : D.shell.NeBot := by
  by_contra! h
  have := D.maximum (fun Q _ => reg_one Q) D.mem (B := 0) (by simp [h])
  norm_num at this

/-- Regular and bounded on the disk. -/
structure Holds (f : FF E) (B : ℝ) : Prop where
  reg : ∀ {P}, P ∈ D → f.Reg P
  le : ∀ {P}, P ∈ D → w.v (f.eval P) ≤ B

lemma holds_of_shell (hf : ∀ Q ∈ D, f.Reg Q)
    (hb : ∀ᶠ X in D.shell, w.v (f.eval X) ≤ B) :
    D.Holds f B := ⟨hf _, fun hp => D.maximum hf hp hb⟩

variable {D}

lemma Holds.mono (h : D.Holds f A) (hab : A ≤ B) : D.Holds f B :=
  ⟨h.reg, fun hp => (h.le hp).trans hab⟩

lemma Holds.center (h : D.Holds f A) : w.v (f.eval D.center) ≤ A := h.le D.mem

lemma Holds.nonneg (h : D.Holds f A) : 0 ≤ A := (w.v.nonneg _).trans h.center

lemma Holds.mul (h : D.Holds f A) (k : D.Holds g B) : D.Holds (f*g) (A*B) := by
  refine ⟨fun hp => (h.reg hp).times (k.reg hp), ?_⟩
  intro P hp
  rw [eval_mul (h.reg hp) (k.reg hp), map_mul]
  exact mul_le_mul (h.le hp) (k.le hp) (w.v.nonneg _) h.nonneg

lemma Holds.pow (h : D.Holds f A) (n : ℕ) : D.Holds (f^n) (A^n) := by
  refine ⟨fun hp => (h.reg hp).power _, ?_⟩
  intro P hp
  rw [eval_pow, map_pow]
  exact pow_le_pow_left₀ (w.v.nonneg _) (h.le hp) _

lemma holds_constant {c} (hc : w.v c ≤ B) : D.Holds (constant c) B :=
  ⟨fun _ => reg_constant .., fun _ => by simpa⟩

lemma Holds.sub (h : D.Holds f A) (k : D.Holds g A) : D.Holds (f-g) (w.loss 2 * A) := by
  refine ⟨fun hp => (h.reg hp).sub (k.reg hp), ?_⟩
  intro P hp
  rw [eval_sub (h.reg hp) (k.reg hp)]
  exact (w.v_sub ..).trans (mul_le_mul_of_nonneg_left
    (max_le (h.le hp) (k.le hp)) (by mist only))

lemma Holds.restrict (h : D.Holds f A) {D' : Disk E w} (sub : ∀ P ∈ D', P ∈ D) : D'.Holds f A :=
  ⟨fun hp => h.reg (sub _ hp), fun hp => h.le (sub _ hp)⟩

lemma Holds.shift (h : D.Holds f A) (Q) {D' : Disk E w} (sub : ∀ P ∈ D', P+Q ∈ D) :
    D'.Holds (FF.shift Q f) A :=
  ⟨fun hp => (reg_shift ..).mpr (h.reg (sub _ hp)),
    fun hp => by simpa using h.le (sub _ hp)⟩

lemma Holds.over (h : D.Holds f A) {c : ℝ}
    (reg : ∀ P ∈ D, (f/g).Reg P) (hc : 0 < c)
    (hg : ∀ b, b < c → ∀ᶠ X in D.shell, b ≤ w.v (g.eval X)) :
    D.Holds (f/g) (A/c) := by
  refine ⟨reg _, ?_⟩
  intro P hp
  apply (le_div_iff₀ hc).mpr
  apply le_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
    Tendsto id (𝓝[<] c) (𝓝 c)).const_mul _)
  filter_upwards [Ioo_mem_nhdsLT hc] with b hb
  apply (le_div_iff₀ hb.1).mp
  apply D.maximum reg hp
  filter_upwards [D.near, hg b hb.2] with X hx hx'
  rw [eval_div (h.reg hx) (jump_zero_iff.mpr (w.v.pos_iff.mp (hb.1.trans_le hx'))), map_div₀]
  exact div_le_div₀ h.nonneg (h.le hx) hb.1 hx'

variable (D)

/-- Disk on the same center with radius divided by 2 at infinity. -/
def half : Disk E w :=
  ⟨D.center, D.r / w.loss 2, div_pos D.pos (by mist only), by mist only [D.small]⟩

@[simp] lemma half_r : D.half.r = D.r / w.loss 2 := rfl
@[simp] lemma half_center : D.half.center = D.center := rfl

lemma half_sub (P) (hp : P ∈ D.half) : P ∈ D := by
  rw [mem_iff, half_r, half_center] at hp
  rw [mem_iff]
  mist only [hp]

def recenter (P : Pt) : Disk E w := { D with center := P }

@[simp] lemma recenter_r (P) : (D.recenter P).r = D.r := rfl
@[simp] lemma recenter_center (P) : (D.recenter P).center = P := rfl

lemma half_sub' (hp : P ∈ D.half) (Q) (hq : Q ∈ D.half.recenter P) : Q ∈ D := by
  simp only [mem_iff, recenter_center, recenter_r, half_center, half_r] at hp hq ⊢
  rw [show Q-D.center = Q-P + (P-D.center) by abel]
  mist only [hp,hq]

end Disk

end OAI.NumberTheory.ShaFiniteness.Jets
