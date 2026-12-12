module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Grade

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

variable [Digit]

open Filter OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet unitInterval

namespace Raw

variable {ι : Type*} {B : Batch ι} {X Y Z : ι → Type}
variable [Arena.Facts]

@[expose] def run (e : ∀ i, X i ≃ Y i) (x : Raw B X) : Raw B Y :=
  fun i => OAI.NumberTheory.Transcendence.Schanuel.Circuit.run (e i) (x i)

/-- Scaled entropy. For Raw, not claiming descent to objects. -/
@[expose] def entropy (x : Raw B X) (f : ∀ i, X i → Y i) : Ht B.U :=
  B.eval fun i => Arena.entropy (x i) (f i)

omit [Arena.Facts] in
theorem length_run (e : ∀ i, X i ≃ Y i) (x : Raw B X) :
    length (run e x) = length x := by
  simp [run, length]

omit [Arena.Facts] in
theorem run_swap (x : Raw B X) (y : Raw B Y) :
    run (fun _ => Equiv.prodComm ..) (pack x y) = pack y x :=
  funext fun i => OAI.NumberTheory.Transcendence.Schanuel.Circuit.run_swap (x i) (y i)

theorem entropy_id (x : Raw B X) :
    entropy x (fun _ => id) = - length x := by
  simp only [entropy, Arena.entropy_id, length, Scale.eval_neg]

theorem entropy_snd (x : Raw B X) (y : Raw B Y) :
    entropy (pack x y) (fun _ => Prod.snd) = - length y := by
  rw [← entropy_id]
  exact B.eval_congr (Eventually.of_forall fun i => Arena.entropy_pack_right (x i) (y i) id)

theorem entropy_fst (x : Raw B X) (y : Raw B Y) :
    entropy (pack x y) (fun _ => Prod.fst) = - length x := by
  rw [← entropy_id]
  exact B.eval_congr (Eventually.of_forall fun i => Arena.entropy_pack_left (x i) (y i) id)

theorem entropy_run (e : ∀ i, X i ≃ Y i) (x : Raw B X) (f : ∀ i, Y i → Z i) :
    entropy (run e x) f = entropy x (fun i p => f i (e i p)) := by
  simp only [entropy, run, Arena.entropy_run]

theorem entropy_axes (x : Raw B X) (e : ∀ i, X i ≃ Y i × Z i) :
    - length x ≤ entropy x (fun i p => (e i p).1) +
      entropy x (fun i p => (e i p).2) := by
  simp only [entropy, length, ← Scale.eval_neg, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun _ => Arena.entropy_axes ..)

theorem gradeQ_length (x : Raw B X) (e : ∀ i, X i ≃ Y i × Z i) :
    length (gradeQ e x) = - entropy x (fun i p => (e i p).1) := by
  simp only [entropy, length, gradeQ, Arena.gradeQ_length, Scale.eval_neg]

variable [∀ i, AddCommGroup (Y i)]

omit [Arena.Facts] in
theorem defect_entropy (f : ∀ i, X i → Y i) (x : Raw B X) (y : Raw B Y) :
    defect f x y = entropy (pack x y) (fun i p => p.2 - f i p.1) + length y := by
  simp only [defect, Arena.defect, entropy, length, pack, Scale.eval_add]

theorem defect_run (e : ∀ i, X i ≃ Z i) (f : ∀ i, Z i → Y i) (x : Raw B X) (y : Raw B Y) :
    defect f (run e x) y = defect (fun i p => f i (e i p)) x y := by
  simp only [defect, run, Arena.defect_run]

/-- Quotient (lower output) of the graph comparator. -/
@[expose] def boxQ (f : ∀ i, X i → Y i) (x : Raw B X) (y : Raw B Y) :=
  gradeQ (fun i => mixQuot (f i)) (pack x y)

theorem length_boxQ (f : ∀ i, X i → Y i) (x : Raw B X) (y : Raw B Y) :
    length (boxQ f x y) = length y - defect (fun i p => -f i p) x y := by
  rw [boxQ, gradeQ_length, defect_entropy, ← sub_sub, sub_right_comm, sub_self, zero_sub]
  simp [add_comm]

private def plusGate {X Y : Type} [AddCommGroup Y] (e : X ≃ Y) :
    X × Y ≃ Y × Y where
  toFun p := (e p.1 + p.2, p.2)
  invFun p := (e.symm (p.1 - p.2), p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem length_boxQ_of_equiv (e : ∀ i, X i ≃ Y i) (x : Raw B X) (y : Raw B Y) :
    length (boxQ (fun i p => e i p) x y) ≤ length x := by
  rw [boxQ, gradeQ_length]
  have h : - length (pack x y) ≤
      entropy (pack x y) (fun i p => (mixQuot (e i) p).1) +
      entropy (pack x y) (fun _ => Prod.snd) :=
    entropy_axes (pack x y) (fun i => plusGate (e i))
  rw [entropy_snd, length_pack, neg_add] at h
  exact neg_le.mp ((add_le_add_iff_right _).mp h)

variable {x : Raw B X} {y : Raw B Y} {l u : ℝ}

theorem caps_boxQ (f : ∀ i, X i → Y i) (hx : ∀ᶠ i in B.U, Arena.Lower l (x i))
    (hy : Caps l u y) :
    Caps l u (boxQ f x y) :=
  (hx.and hy).mono fun _ h =>
    ⟨h.2.ordered, Arena.Lower.gradeQ (Arena.Lower.pack h.1 h.2.lower) _,
      Arena.upper_gradeQ_mix _ _ h.2.upper⟩

theorem defect_boxQ_out [∀ i, AddCommGroup (Z i)]
    (f : ∀ i, X i → Y i) (g : ∀ i, Y i → Z i)
    (x : Raw B X) (y : Raw B Y) (z : Raw B Z) :
    defect g (boxQ f x y) z ≤ defect (fun i p => g i (f i p.1 + p.2)) (pack x y) z :=
  defect_gradeQ_out (fun i => mixQuot (f i)) g _ _

variable [∀ i, AddCommGroup (X i)]

theorem Bounded.boxQ (hx : x.Bounded) (hy : y.Bounded) (f : ∀ i, X i → Y i) :
    (boxQ f x y).Bounded := by
  obtain ⟨_, _, hx, hy⟩ := hx.pair hy
  exact ⟨_, _, caps_boxQ f hx.lower hy⟩

theorem entropy_le_perturb (d : ∀ i, X i × Y i ≃ Y i × Z i)
    (f : ∀ i, X i → Y i) (hx : x.Bounded) (hy : y.Bounded)
    (h : B.Near (fun i p => (d i p).1) (fun i p => p.2 - f i p.1)) :
    entropy (pack x y) (fun i p => (d i p).1) ≤
      entropy (pack x y) (fun i p => p.2 - f i p.1) := by
  let := x.alphabet
  let := y.alphabet
  obtain ⟨l, u, hx, hy⟩ := hx.pair hy
  rw [← add_zero (entropy (pack x y) (fun i p => p.2 - f i p.1)),
    ← mul_zero (algebraMap ℝ (Ht B.U) (8 * (u-l))), ← h.thin_sub.eval_shannon_digit]
  simp only [entropy, ← Scale.eval_const_mul, ← Scale.eval_add]
  exact B.eval_mono ((hx.and hy).mono fun i hc =>
    Arena.entropy_le_perturb (d i) (f i) hc.1.lower hc.2)

private def mirrorGate {X Y : Type} [AddCommGroup X] (e : X ≃ Y) :
    X × Y ≃ Y × Y where
  toFun p := (e (-(p.1 - e.symm p.2)), p.2)
  invFun p := (-(e.symm p.1) + e.symm p.2, p.2)
  left_inv p := by simp only [Equiv.symm_apply_apply, neg_neg, sub_add_cancel, Prod.mk.eta]
  right_inv p := by simp only [add_sub_cancel_right, neg_neg, Equiv.apply_symm_apply, Prod.mk.eta]

variable {e : ∀ i, X i ≃ Y i}

private theorem reciprocity_le (he : B.QuasiAdditive (fun i p => e i p))
    (hx : x.Bounded) (hy : y.Bounded) :
    defect (fun i p => (e i).symm p) y x - length x ≤
      defect (fun i p => e i p) x y - length y := by
  rw [defect_entropy, defect_entropy, add_sub_cancel_right, add_sub_cancel_right,
    ← run_swap x y, entropy_run]
  have eq :
      entropy (pack x y) (fun i p => p.1 - (e i).symm p.2) =
      entropy (pack x y) (fun i p => (mirrorGate (e i) p).1) := by
    apply B.eval_congr
    filter_upwards with i
    exact Arena.entropy_congr _
      (fun _ _ h => congrArg (e i) (congrArg Neg.neg h))
      (fun _ _ h => neg_injective ((e i).injective h))
  refine eq.le.trans (entropy_le_perturb _ _ hx hy ?_)
  change B.Near (fun i (p : X i × Y i) => e i (-(p.1 - (e i).symm p.2))) _
  simp only [neg_sub]
  exact (he.map_sub _ _).congr_right fun _ _ => by simp

/-- Reciprocity of defect for a quasi-additive equivalence and its inverse. -/
theorem reciprocity (he : B.QuasiAdditive (fun i p => e i p))
    (hx : x.Bounded) (hy : y.Bounded) :
    defect (fun i p => e i p) x y - length y =
      defect (fun i p => (e i).symm p) y x - length x :=
  le_antisymm (reciprocity_le (e := fun i => (e i).symm) he.symm hy hx) (reciprocity_le he hx hy)

variable [∀ i, AddCommGroup (Z i)]

theorem defect_zero_comp {z : Raw B Z} {f : ∀ i, X i → Y i} {g : ∀ i, Y i → Z i}
    (hg : B.QuasiAdditive g) (hx : x.Bounded) (hy : y.Bounded) (hz : z.Bounded)
    (hf : defect f x y = 0) (hg' : defect g y z = 0) :
    defect (fun i p => g i (f i p)) x z = 0 :=
  le_antisymm (by simpa [hf, hg'] using defect_comp f hg hx hy hz) (defect_nonneg ..)

theorem Live.retract {f : ∀ i, X i → Y i} {g : ∀ i, Y i → X i}
    (hx : x.Live) (hy : y.Bounded)
    (hf : B.QuasiAdditive f) (hfg : B.Near (fun i p => f i (g i p)) (fun _ => id))
    (hf' : defect f x y = 0) (hg' : defect g y x = 0) : y.Live := by
  refine ⟨hy, ?_, ?_⟩
  · rw [← defect_near hfg hy hy]
    exact defect_zero_comp hf hy hx.bounded hy hg' hf'
  · refine (defect_near ((hf.map_neg g).trans hfg.neg) hy hy).symm.trans ?_
    exact defect_zero_comp hf hy hx.bounded hy
      (defect_zero_comp Scale.QuasiAdditive.id.neg hy hx.bounded hx.bounded hg' hx.self_neg) hf'

variable [∀ i, Alphabet (Y i)]

/-- Capped image candidate: comparator with spectator at u. -/
@[expose] def forward (f : ∀ i, X i → Y i) (u : ℝ) (x : Raw B X) :=
  boxQ f x (anchor B Y u)

omit [∀ i, AddCommGroup (X i)] in
theorem caps_forward (f : ∀ i, X i → Y i)
    (hx : ∀ᶠ i in B.U, Arena.Lower l (x i)) (h : l ≤ u) :
    Caps l u (forward f u x) :=
  caps_boxQ f hx (caps_anchor B Y h le_rfl)

theorem Caps.forward (hx : Caps l u x) (f : ∀ i, X i → Y i) :
    Caps l u (forward f u x) :=
  caps_forward f hx.lower hx.ordered

theorem Bounded.forward (hx : x.Bounded) (f : ∀ i, X i → Y i) (u : ℝ) :
    (forward f u x).Bounded :=
  hx.boxQ (live_anchor B Y u).bounded f

theorem Live.transit (hx : x.Live) (hc : Caps l u x)
    (he : B.QuasiAdditive (fun i p => e i p)) :
    let y := forward (fun i p => e i p) u x
    y.Live ∧ defect (fun i p => e i p) x y = 0 ∧ defect (fun i p => (e i).symm p) y x = 0 := by
  intro y
  have hy : y.Bounded := hx.bounded.forward _ _
  let g := fun i p => (e i).symm p
  let z := anchor B Y u
  have hz : z.Bounded := (live_anchor B Y u).bounded
  have hg : defect g y x = 0 := by
    apply le_antisymm _ (defect_nonneg ..)
    refine (defect_boxQ_out (fun i p => e i p) g x z x).trans ?_
    have near : B.Near (fun i (p : X i × Y i) => g i (e i p.1 + p.2))
        (fun i p => p.1 + g i p.2) :=
      (he.symm.map_add _ _).congr_right fun _ _ => by simp [g]
    rw [defect_near near (hx.bounded.pack hz) hx.bounded]
    refine (defect_row (fun _ => id) g x z x).trans ?_
    have zg : defect g z x = 0 :=
      defect_eq_zero_of_caps g (caps_anchor B Y le_rfl le_rfl).lower hc.upper
    rw [hx.self_id, zg, add_zero]
  have hf : defect (fun i p => e i p) x y = 0 := by
    apply le_antisymm _ (defect_nonneg ..)
    have hlen : y.length ≤ x.length := length_boxQ_of_equiv e x z
    have hr := reciprocity he hx.bounded hy
    dsimp only [g] at hg
    rw [hg] at hr
    exact (sub_le_sub_iff_right y.length).mp
      (by rw [hr]; exact sub_le_sub le_rfl hlen)
  exact ⟨hx.retract hy he (.of_forall fun _ _ => Equiv.apply_symm_apply ..) hf hg, hf, hg⟩

omit [∀ i, Alphabet (Y i)] in
theorem Live.move (hx : x.Live) (he : B.QuasiAdditive (fun i p => e i p))
    (h : (run e x).Bounded) :
    (run e x).Live ∧ defect (fun i p => e i p) x (run e x) = 0 ∧
      defect (fun i p => (e i).symm p) (run e x) x = 0 := by
  have hg : defect (fun i p => (e i).symm p) (run e x) x = 0 := by
    rw [defect_run]
    simp only [Equiv.symm_apply_apply]
    exact hx.self_id
  have hf : defect (fun i p => e i p) x (run e x) = 0 := by
    have hr := reciprocity he hx.bounded h
    rw [hg, length_run] at hr
    exact sub_left_inj.mp hr
  exact ⟨hx.retract h he (.of_forall fun _ _ => Equiv.apply_symm_apply ..) hf hg, hf, hg⟩

variable (e : ∀ i, X i ≃+ Y i)
omit [∀ i, Alphabet (Y i)]

theorem Caps.run (hx : Caps l u x) : Caps l u (run (fun i => (e i).toEquiv) x) :=
  hx.mono fun i h => h.run (e i)

theorem Bounded.run (hx : x.Bounded) : (run (fun i => (e i).toEquiv) x).Bounded := by
  obtain ⟨_, _, hx⟩ := hx
  exact ⟨_, _, hx.run e⟩

theorem Live.run (hx : x.Live) : (run (fun i => (e i).toEquiv) x).Live :=
  (hx.move (e := fun i => (e i).toEquiv) (.addEquiv e) (hx.bounded.run e)).1

end Raw
