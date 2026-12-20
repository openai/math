module

public import OAI.NumberTheory.ShaFiniteness.Tape.Cuts

/-!
# Reading off vertical digits

The digit of an admissible register cut. This scales lengths exactly; gaps can only shrink.
By the rebate, their loss is summable over primes for small cuts; thus the loss vanishes
asymptotically even on admissible cuts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D} (t : Tape S) [t.Valid]
variable (q : Nat.Primes) {d : ℝ} {X Y : t.Cut}

theorem digAct_eq_send (d) {f : D.R} (hf : f.Good D.n) (hc : f.cost D.n ≤ 0) :
    t.digAct q d f = S.send f d d := by
  have h := t.digit_act q d hf (show d + f.cost D.n ≤ d by linarith)
  rw [t.digit_self] at h
  exact h.symm

@[simp] theorem digAct_one (d) : t.digAct q d 1 = 1 := by
  rw [t.digAct_eq_send q d Op.good_one (by simp), S.send_one_self]

theorem neutral_read (d) (h : t.Adm X) : (S.V d).Neutral (t.read q d X) :=
  t.deg_read q d h

theorem len_read' (d) (h : t.Adm X) : len (t.read q d X) = max d 0 * len X := by
  rcases le_total 0 d with hd|hd
  · rw [t.len_read q hd h, max_eq_left hd]
  · rw [S.zero_len_V hd, max_eq_right hd, zero_mul]

@[simp] theorem read_top (d) : t.read q d ⊤ = ⊤ :=
  eq_of_len_eq le_top (by rw [t.len_read' q d t.adm_top, t.len_top,mul_one, Stage.Obj.len_top, S.V_vol])

@[simp] theorem read_bot (d) : t.read q d ⊥ = ⊥ :=
  len_eq_zero.mp (by rw [t.len_read' q d t.adm_bot,Cut.len_bot,mul_zero])

theorem read_motion (d g) (h : t.Adm X) :
    t.read q d (t.motion g X) = S.sendMotion d g (t.read q d X) := by
  have k := t.read_map q d (Op.good_gate g) h (h.motion g) le_rfl
  rw [t.digAct_eq_send q d (Op.good_gate g) (by simp)] at k
  symm
  refine eq_of_len_eq (show S.sendMotion d g _ ≤ _ from k) ?_
  rw [(S.sendMotion d g).len_eq, t.len_read' q d h,t.len_read' q d (h.motion g), (t.motion g).len_eq]

theorem gap_read_le (hd : 0 ≤ d) (h : t.Adm X) (k : t.Adm Y) :
    gap (t.read q d X) (t.read q d Y) ≤ d * gap X Y := by
  rw [gap_eq,gap_eq,mul_sub,t.len_read q hd h,← t.len_read q hd (h.inf k)]
  exact sub_le_sub_left (len_mono (le_inf
    (t.read_mono q d (h.inf k) h inf_le_left)
    (t.read_mono q d (h.inf k) k inf_le_right))) _

theorem dist_read_le (hd : 0 ≤ d) (h : t.Adm X) (k : t.Adm Y) :
    dist (t.read q d X) (t.read q d Y) ≤ d * dist X Y := by
  rw [dist_eq_d1,dist_eq_d1,d1,d1,mul_add]
  exact add_le_add (t.gap_read_le q hd h k) (t.gap_read_le q hd k h)

theorem read_inf (d) (h : t.Cheap X) (k : t.Cheap Y) :
    t.read q d (X ⊓ Y) = t.read q d X ⊓ t.read q d Y := by
  rw [t.read_cheap q d (h.inf k), t.read_cheap q d h, t.read_cheap q d k, t.sat_inf]
  rfl

theorem gap_read (hd : 0 ≤ d) (h : t.Cheap X) (k : t.Cheap Y) :
    gap (t.read q d X) (t.read q d Y) = d * gap X Y := by
  rw [gap_eq,gap_eq,mul_sub,← t.read_inf q d h k,t.len_read q hd h.adm,t.len_read q hd (h.inf k).adm]

theorem read_sup (d) (h : t.Cheap X) (k : t.Cheap Y) :
    t.read q d (X ⊔ Y) = t.read q d X ⊔ t.read q d Y := by
  have a := (h.sup k).adm
  symm
  refine eq_of_len_eq (sup_le (t.read_mono q d h.adm a le_sup_left)
    (t.read_mono q d k.adm a le_sup_right)) ?_
  rcases le_total 0 d with hd|hd
  · have H := t.gap_read q hd h k
    rw [gap_eq_sup,gap_eq_sup,mul_sub,t.len_read q hd k.adm,sub_left_inj] at H
    rw [H,t.len_read q hd a]
  · rw [S.zero_len_V hd,S.zero_len_V hd]

theorem sum_gap_read_loss_le (s : Finset Nat.Primes) {d : Nat.Primes → ℝ}
    (hd : ∀ q ∈ s, 0 ≤ d q) (h : t.Small X) (k : t.Small Y) :
    ∑ q ∈ s, (d q * gap X Y - gap (t.read q (d q) X) (t.read q (d q) Y)) ≤ t.ht X + t.ht Y := by
  have H := t.read_rebate s Op.good_one h k d
  simp only [t.act_one,Hom.one_map,t.digAct_one,Op.cost_one,add_zero] at H
  refine Eq.trans_le (Finset.sum_congr rfl fun q hq => ?_) H
  have a := (h.sup k).adm
  rw [gap_eq_sup X Y, gap_eq_sup (t.read q (d q) X), gap_eq,
    inf_eq_right.mpr (sup_le (t.read_mono q _ h.adm a le_sup_left)
      (t.read_mono q _ k.adm a le_sup_right)),
    t.len_read q (hd q hq) k.adm, t.len_read q (hd q hq) a]
  ring

theorem tendsto_gap_read_small (hd : 0 ≤ d) (h : t.Small X) (k : t.Small Y) :
    Tendsto (fun q => gap (t.read q d X) (t.read q d Y)) cofinite (𝓝 (d * gap X Y)) := by
  have H : Summable (fun q => d * gap X Y - gap (t.read q d X) (t.read q d Y)) :=
    summable_of_sum_le (fun q => sub_nonneg.mpr (t.gap_read_le q hd h.adm k.adm))
      (fun s => t.sum_gap_read_loss_le s (d := fun _ => d) (fun _ _ => hd) h k)
  simpa using H.tendsto_cofinite_zero.const_sub (d * gap X Y)

theorem tendsto_gap_read (hd : 0 ≤ d) (h : t.Adm X) (k : t.Adm Y) :
    Tendsto (fun q => gap (t.read q d X) (t.read q d Y)) cofinite (𝓝 (d * gap X Y)) := by
  refine tendsto_order.mpr ⟨fun r hr => ?_, fun r hr =>
    Eventually.of_forall fun q => (t.gap_read_le q hd h k).trans_lt hr⟩
  have H : (X,Y) ∈ closure ({X | t.Small X} ×ˢ {Y | t.Small Y}) := by
    rw [closure_prod_eq]; exact ⟨h,k⟩
  have hopen : IsOpen {p : t.Cut × t.Cut |
      d * gap p.1 X + r + d * gap Y p.2 < d * gap p.1 p.2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨⟨U,V⟩, huv, hu, hv⟩ := mem_closure_iff.mp H _ hopen (by simpa)
  change t.Small U at hu
  change t.Small V at hv
  filter_upwards [(t.tendsto_gap_read_small hd hu hv).eventually_const_lt huv] with q hq
  linarith [t.gap_read_le q hd hu.adm h, t.gap_read_le q hd k hv.adm,
    gap_triangle (t.read q d U) (t.read q d X) (t.read q d V),
    gap_triangle (t.read q d X) (t.read q d Y) (t.read q d V)]

end OAI.NumberTheory.ShaFiniteness.Tape
