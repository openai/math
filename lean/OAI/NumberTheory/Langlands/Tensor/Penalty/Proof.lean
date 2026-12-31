module

public import OAI.NumberTheory.Langlands.Tensor.Penalty.Pivot
public import OAI.NumberTheory.Langlands.Tensor.Penalty.Shear
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
public import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi

/-!
# Proof of the penalty estimate

Among scores below the starting price and with unchanged sums on each
leg, minimize a strictly convex energy. Pivoting cannot increase this
energy so fixes the minimizer, yielding rigidity.

Given pivoting matrices for one shear, apply transpose shear on the
output and pivoting matrices on inputs. The transformed multiplication
tensor is obtained equivalently by the upper-triangular action on
inputs. Hence it has the original tensor as a face, and scoring with
turned weights cannot cost more.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.Penalty

open Finset Classical

variable {X K I W : Type} [Field K] [Fintype I] [Fintype W] {d : I → ℕ}
variable {p : Price X K} {τ : Tariff K} {g f : Scores W d}

abbrev Matrices (K W : Type) [Fintype W] (d : I → ℕ) :=
  ∀ i, Matrix (Mon W (d i)) (Mon W (d i)) K

def kernel (A : Matrices K W d) (z : Args W d × Args W d) : K :=
  ∏ i, A i (z.2 i) (z.1 i)

def advance (A : Matrices K W d) (t : Index W d → K) (z : Index W d) : K :=
  ∑ a, t (z.1,a) * kernel A (a,z.2)

lemma advance_mul (A B : Matrices K W d) (t : Index W d → K) :
    advance A (advance B t) = advance (fun i => A i * B i) t := by
  funext z
  simp only [advance, kernel, sum_mul, Matrix.mul_apply]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_sum, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [prod_mul_distrib, mul_assoc, mul_comm (∏ i, B i _ _)]

def legFmt (y : I → X) : Format X (Args W d) :=
  Format.pi fun i => Format.single (y i)

lemma leg_same (y : I → X) (i : I) {a b : Args W d}
    (h : (legFmt y).eqAt (y i) a b) : a i = b i := by
  simpa using h i

def kerFmt (y : I → X) : Format X (Args W d × Args W d) :=
  (legFmt y).prod (legFmt y)

lemma leg_full (y : I → X) : (legFmt (W := W) (d := d) y).IsFull := by
  intro x a b
  refine ⟨fun i => if y i = x then a i else b i, ?_, ?_⟩
  · simp only [legFmt, Format.pi_eqAt, Format.single_eqAt]
    exact fun _ e => ite_eq_left e.symm
  · simp only [legFmt, Format.pi_eqAt, Format.single_eqAt]
    rintro _ ne i rfl
    exact ite_eq_right ne

lemma ker_full (y : I → X) : (kerFmt (W := W) (d := d) y).IsFull := by
  intro x a b
  obtain ⟨u,ux,uo⟩ := leg_full y x a.1 b.1
  obtain ⟨v,vx,vo⟩ := leg_full y x a.2 b.2
  exact ⟨(u,v), ⟨ux,vx⟩, fun _ h => ⟨uo _ h, vo _ h⟩⟩

lemma kernel_sep (y : I → X) (A : Matrices K W d) :
    (kerFmt y).Sep (kernel A) := by
  intro x a b c d' m n
  unfold kernel
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases e : y i = x
  · subst x
    rw [leg_same y i m.1.1, leg_same y i m.1.2, leg_same y i n.1.1, leg_same y i n.1.2]
  · rw [leg_same y i (m.2 _ e).1, leg_same y i (m.2 _ e).2, leg_same y i (n.2 _ e).1,
      leg_same y i (n.2 _ e).2, mul_comm]

def pay (g f : Scores W d) (z : Args W d × Args W d) : ℝ :=
  ∑ i, (f i (z.2 i) - g i (z.1 i))

lemma pay_local (g f : Scores W d) (y : I → X) : (kerFmt y).LocalSum (pay g f) := by
  apply Format.LocalSum.sum
  intro i _
  exact .site (y i) fun a b h => by rw [leg_same y i h.1, leg_same y i h.2]

lemma kernel_le (hp : p.ScoreLaw τ) (hτ : τ.side = 0) (y : I → X)
    (A : Matrices K W d) (h : ∀ i b a, τ.charge (A i b a) ≤ ↑(g i a - f i b)) :
    p.score (kerFmt y) (kernel A) (pay g f) ≤ 0 := by
  rw [hp.sep hτ (ker_full y) (kernel_sep y A) (pay_local g f y)]
  refine ciSup_le' fun z => ?_
  rw [kernel, τ.charge_prod]
  refine (add_le_add (sum_le_sum fun i _ => h i _ _) le_rfl).trans ?_
  rw [← WithBot.coe_sum, ← WithBot.coe_add, pay, ← sum_add_distrib]
  simp

lemma advance_le (hp : p.ScoreLaw τ) (hτ : τ.side = 0) (x : X) (y : I → X)
    (A : Matrices K W d) (h : ∀ i b a, τ.charge (A i b a) ≤ ↑(g i a - f i b))
    (t : Index W d → K) :
    p.score (fmt x y) (advance A t) (total f) ≤ p.score (fmt x y) t (total g) := by
  have c := hp.contract hτ (A := Format.single x) (B := legFmt y) (C := legFmt y)
    t (kernel A) (total f) (total_local g x y) (pay_local g f y)
    (fun _ _ _ _ => by simp [total, pay, sum_sub_distrib])
  simp only [finsum_eq_sum_of_fintype] at c
  exact c.trans (add_le_of_nonpos_right (kernel_le hp hτ y A h))

lemma advance_shear (K : Type) [Field K] (s t : W) (d : I → ℕ) :
    advance (fun i => shear K s t (d i)) mulK =
      act (shear K s t _).transpose mulK := by
  funext z
  simp only [advance, kernel, act, finsum_eq_sum_of_fintype, Matrix.transpose_apply]
  rw [shear_cov]
  exact sum_congr rfl fun _ _ => mul_comm ..

lemma advance_shear_le (hp : p.ScoreLaw τ) (hτ : τ.side = 0) (x : X) (y : I → X)
    (g : Scores W d) {s t : W} (h : s ≠ t) :
    p.score (fmt x y) (advance (fun i => shear K s t (d i)) mulK) (total g) ≤
      p.score (fmt x y) mulK (total g) := by
  rw [advance_shear]
  refine (hp.matrix_le hτ x (C := legFmt y) mulK _ _ 0 (total_local g x y) ?_).trans
    (le_of_eq (add_zero _))
  intro i j k _
  rw [add_zero, Matrix.transpose_apply]
  exact add_le_of_nonpos_left (shear_charge K h hτ _ _)

def weight (w : (W → ℕ) →+ ℝ) (z : Index W d) :=
  w z.1.val - ∑ i, w (z.2 i).val

lemma weight_local (x : X) (y : I → X) (w : (W → ℕ) →+ ℝ) :
    (fmt (d := d) x y).LocalSum (weight w) := by
  unfold weight
  simp only [sub_eq_add_neg]
  apply Format.LocalSum.add
  · exact .site x fun a b e => by rw [show a.1 = b.1 by simpa using e.1]
  · exact (total_local (fun i a => w a.val) x y).neg

lemma mulK_weight (w : (W → ℕ) →+ ℝ) {z : Index W d}
    (h : (mulK z : K) ≠ 0) : weight w z = 0 := by
  unfold mulK at h
  split at h
  next e => simp [weight, e]
  contradiction

lemma upper_term {w : (W → ℕ) →+ ℝ} (hi : Function.Injective w)
    {U : Matrices K W d} (hu : ∀ i a b, U i a b ≠ 0 → w a.val ≤ w b.val)
    (z : Index W d) (a : Args W d)
    (h : mulK (z.1,a) * kernel U (a,z.2) ≠ 0) :
    0 ≤ weight w z ∧ (weight w z = 0 → a = z.2) := by
  obtain ⟨hm,hk⟩ := mul_ne_zero_iff.mp h
  have l := mulK_weight w hm
  simp only [weight, sub_eq_zero] at l
  have le (i) : w (z.2 i).val ≤ w (a i).val :=
    hu _ _ _ (prod_ne_zero_iff.mp hk i (mem_univ _))
  rw [weight, l, sub_nonneg, sub_eq_zero]
  exact ⟨sum_le_sum (fun i _ => le i), fun e => funext fun i =>
    wt_inj hi _ (((sum_eq_sum_iff_of_le (fun i _ => le i)).mp e.symm i (mem_univ _)).symm)⟩

lemma upper_score (hp : p.ScoreLaw τ) (x : X) (y : I → X)
    {w : (W → ℕ) →+ ℝ} (hi : Function.Injective w)
    {U : Matrices K W d} (hu : ∀ i a b, U i a b ≠ 0 → w a.val ≤ w b.val)
    (hd : ∀ i a, U i a a = 1) (f : Scores W d) :
    p.score (fmt x y) mulK (total f) ≤
      p.score (fmt x y) (advance U mulK) (total f) := by
  have l := hp.face_le (advance U mulK) (total_local f x y) (weight_local x y w) 0
    (fun z hz => by
      obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hz
      exact (upper_term hi hu z a ha).1)
  have e : {z | weight w z = 0}.indicator (advance U mulK) = mulK := by
    funext z
    by_cases h : z ∈ {z | weight w z = 0}
    · rw [Set.indicator_of_mem h, advance, sum_eq_single_of_mem z.2 (mem_univ _)]
      · simp [kernel, hd]
      · intro a _ ne
        by_contra nz
        exact ne ((upper_term hi hu z a nz).2 h)
    · rw [Set.indicator_of_notMem h]
      symm
      by_contra nz
      exact h (mulK_weight w nz)
  rwa [e] at l

def value (p : Price X K) (x : X) (y : I → X) (g : Scores W d) :=
  p.score (fmt x y) mulK (total g)

lemma turn (hp : p.ScoreLaw τ) (hτ : τ.side = 0) (x : X) (y : I → X)
    (g : Scores W d) {s t : W} (h : s ≠ t) :
    ∃ f : Scores W d, value p x y f ≤ value p x y g ∧
      (∀ i, ∑ a, f i a = ∑ a, g i a) ∧
      (∀ i, ∑ a, f i a ^ 2 ≤ ∑ a, g i a ^ 2) ∧
      (f = g → ∀ i a b, τ.charge (shear K s t _ a b) ≤ ↑(g i b - g i a)) := by
  obtain ⟨w,hi,hw⟩ := shear_height s t
  choose f A ha using fun i =>
    exists_pivoted hτ (wt_inj hi (d i)) (shear_diag K h) (shear_lower K hw)
      (shear_charge K h hτ) (g i)
  refine ⟨f, ?_, fun i => (ha i).sum, fun i => (ha i).sq_le, fun e i =>
    (ha i).fixed (congrFun e i)⟩
  refine (upper_score hp x y hi (fun i => (ha i).rise) (fun i => (ha i).diag) f).trans ?_
  rw [← advance_mul]
  exact (advance_le hp hτ x y A (fun i => (ha i).fee) _).trans
    (advance_shear_le hp hτ x y g h)

end OAI.NumberTheory.Langlands.Tensor.Penalty

namespace OAI.NumberTheory.Langlands.Tensor.Penalty

open Finset Classical

variable {X K I W : Type} [Field K] [Fintype I] [Fintype W] {d : I → ℕ}
variable {p : Price X K} {τ : Tariff K} {g f : Scores W d}

open Filter Topology

lemma wb_eps {a b : WithBot ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ↑ε) : a ≤ b := by
  cases b with
  | bot => simpa using h 1 zero_lt_one
  | coe b =>
    cases a with
    | bot => exact bot_le
    | coe a =>
      simp only [← WithBot.coe_add, WithBot.coe_le_coe] at *
      exact le_of_forall_pos_le_add h

lemma closed_value (hp : p.ScoreLaw τ) (x : X) (y : I → X) (c : WithBot ℝ) :
    IsClosed {g : Scores W d | value p x y g ≤ c} := by
  apply isClosed_of_closure_subset
  intro g hg
  refine wb_eps fun ε hε => ?_
  have e : ∀ᶠ f in 𝓝 g, ∀ z, total g z ≤ total f z + ε := by
    refine eventually_all.mpr fun z => ?_
    have co : Continuous fun f : Scores W d => total f z + ε := by
      unfold total
      fun_prop
    exact (co.continuousAt.eventually (lt_mem_nhds
      (show total g z < total g z + ε by linarith))).mono fun _ h => h.le
  obtain ⟨f,hf,l⟩ := ((mem_closure_iff_frequently.mp hg).and_eventually e).exists
  exact (hp.mono (total_local f x y) ε (fun z _ => l z)).trans (add_le_add_left hf _)

def half (f g : Scores W d) : Scores W d :=
  fun i a => 2⁻¹ * f i a + 2⁻¹ * g i a

lemma wb_half {a b : WithBot ℝ} (h : a ≤ b) :
    ↑((2:ℝ)⁻¹) * a + ↑((2:ℝ)⁻¹) * b ≤ b := by
  cases a with
  | bot =>
    rw [WithBot.mul_bot, WithBot.bot_add]
    · exact bot_le
    · norm_num
  | coe a =>
    cases b with
    | bot => simp at h
    | coe b =>
      rw [WithBot.coe_le_coe] at h
      rw [← WithBot.coe_mul, ← WithBot.coe_mul, ← WithBot.coe_add, WithBot.coe_le_coe]
      linarith

lemma value_half (hp : p.ScoreLaw τ) (x : X) (y : I → X)
    (h : value p x y f ≤ value p x y g) :
    value p x y (half f g) ≤ value p x y g := by
  have e : total (half f g) = fun z => 2⁻¹ * total f z + 2⁻¹ * total g z := by
    funext z
    simp [total, half, sum_add_distrib, mul_sum]
  rw [value, e]
  exact (hp.convex mulK (total_local f x y) (total_local g x y)
    (by norm_num) (by norm_num) (by norm_num)).trans (wb_half h)

def energy (f : Scores W d) : ℝ :=
  ∑ i, ∑ a, f i a ^ 2

lemma energy_half (f g : Scores W d) :
    4 * energy (half f g) + energy (f - g) = 2 * energy f + 2 * energy g := by
  simp only [energy, half, Pi.sub_apply, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma sq_energy (f : Scores W d) (i) (a) : f i a ^ 2 ≤ energy f :=
  (single_le_sum (f := fun b => f i b ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)).trans
    (single_le_sum (f := fun j => ∑ b, f j b ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))

lemma exists_min_energy {S : Set (Scores W d)} (hc : IsClosed S) (hn : S.Nonempty) :
    ∃ g ∈ S, ∀ f ∈ S, energy g ≤ energy f := by
  obtain ⟨u,hu⟩ := hn
  let T := S ∩ {f | energy f ≤ energy u}
  have co : Continuous (energy : Scores W d → ℝ) := by unfold energy; fun_prop
  have hk : IsCompact T := by
    refine (isCompact_Icc (a := fun _ _ => -energy u - 1) (b := fun _ _ => energy u + 1)
      (α := Scores W d)).of_isClosed_subset (hc.inter (isClosed_le co continuous_const)) ?_
    rintro f ⟨-,(hf : energy f ≤ energy u)⟩
    constructor
    · intro i a
      linarith [sq_energy f i a, sq_nonneg (f i a + 1/2)]
    · intro i a
      linarith [sq_energy f i a, sq_nonneg (f i a - 1/2)]
  obtain ⟨g,hg,min⟩ := hk.exists_isMinOn ⟨u,hu,le_refl (energy u)⟩ co.continuousOn
  exact ⟨g,hg.1,fun f hf => (le_total (energy f) (energy u)).elim
    (fun h => min ⟨hf,h⟩) (fun h => le_trans hg.2 h)⟩

def legSum (f : Scores W d) (i : I) := ∑ a, f i a

lemma rigid_choice (hp : p.ScoreLaw τ) (hτ : τ.side = 0) (x : X) (y : I → X)
    (u : Scores W d) :
    ∃ g : Scores W d, value p x y g ≤ value p x y u ∧
      legSum g = legSum u ∧ ∀ i, Rigid τ (g i) := by
  let S : Set (Scores W d) := {g | value p x y g ≤ value p x y u} ∩ {g | legSum g = legSum u}
  have hc : IsClosed S := by
    have co : Continuous (legSum : Scores W d → I → ℝ) := by unfold legSum; fun_prop
    exact (closed_value hp x y _).inter (isClosed_eq co continuous_const)
  obtain ⟨g,⟨gv,gs⟩,min⟩ := exists_min_energy hc ⟨u,le_refl (value p x y u),rfl⟩
  change legSum g = legSum u at gs
  refine ⟨g,gv,gs,fun i s t a b k h m => ?_⟩
  obtain ⟨f,fv,fs,fe,fixed⟩ := turn hp hτ x y g h
  rw [← shear_move K h m]
  refine fixed ?_ i a b
  have av : half f g ∈ S := by
    refine ⟨(value_half hp x y fv).trans gv, ?_⟩
    change legSum _ = legSum _
    rw [← gs]
    funext j
    rw [legSum, legSum]
    simp only [half, sum_add_distrib, ← mul_sum, fs]
    ring
  have fen : energy f ≤ energy g := sum_le_sum fun j _ => fe j
  funext j c
  have e : (f j c - g j c)^2 ≤ energy (f - g) := sq_energy (f - g) j c
  have : (f j c - g j c)^2 ≤ 0 := by linarith only [e, fen, energy_half f g, min _ av]
  simpa [sub_eq_zero] using this

theorem api [ScoreAPI] : API where
  penalty := by
    intro I X W K _ _ _ _ d p τ C hp loss x y u
    obtain ⟨g,gv,gs,rig⟩ := rigid_choice hp.score loss.1 x y u
    rw [← hp.score.const]
    refine (hp.score.mono (total_local g x y)
      (∑ i, C * Real.sqrt (Fintype.card W * (d i : ℝ))) ?_).trans (add_le_add_left gv _)
    intro z _
    rw [total, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hs : ∑ a, g i a = ∑ a, u i a := congrFun gs i
    simpa only [expect_eq_sum_div_card, hs] using (rig i).expect_le loss (z.2 i)

end OAI.NumberTheory.Langlands.Tensor.Penalty
