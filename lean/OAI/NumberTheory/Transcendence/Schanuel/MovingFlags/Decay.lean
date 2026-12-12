module

public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.AuxiliaryEstimates
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Weights

/-!
# Generic exponents for exponential decay

For a monotone observable on scalar germs, the value at `exp (-a * K ^ β)` is independent of
`a > 0` for all but countably many exponents `0 < β < 1`. The open intervals of possible jumps
for distinct exponents are disjoint. The decay estimates also control changes of basis in both
flags.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix

variable {ι I J : Type*} {u : Ultrafilter ι}

lemma IntermediateScale.pow (K : LogScale u) {β : ℝ} (lo : 0 < β) (hi : β < 1) :
    IntermediateScale K (K.pow β lo) where
  lower c := by
    have h : (fun t : ℝ => c * Real.log t) =o[atTop] (fun t => t ^ β) :=
      (isLittleO_log_rpow_atTop lo).const_mul_left _
    filter_upwards [K.grows.eventually (h.bound one_pos),
      K.grows.eventually (eventually_ge_atTop 0)] with i hi hi'
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hi' _), one_mul] at hi
    exact (le_abs_self _).trans hi
  upper c := by
    filter_upwards [K.pow_gap hi c] with i h
    rw [Real.rpow_one] at h
    exact h

namespace LogScale

variable (S : LogScale u)

def shade (c : ℝ) : UltraGerm u ℂ :=
  seqGerm u (fun i => (Real.exp (-c * S.height i) : ℂ))

lemma shade_add (a b : ℝ) : S.shade (a+b) = S.shade a * S.shade b :=
  Germ.coe_eq.mpr (.of_forall fun i => by
    change (Real.exp _ : ℂ) = _ * _
    rw [neg_add, add_mul, Real.exp_add, Complex.ofReal_mul])

lemma shade_zero : S.shade 0 = 1 :=
  Germ.coe_eq.mpr (.of_forall fun i => by change (Real.exp _ : ℂ) = 1; simp)

lemma shade_neg_mul (a : ℝ) : S.shade (-a) * S.shade a = 1 := by
  rw [← shade_add, neg_add_cancel, shade_zero]

lemma bound_shade (a : ℝ) : S.Bound (S.shade a) (-a) :=
  (S.bound_seqGerm _ _).mpr (.of_forall fun _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])

lemma low_shade {a : ℝ} (ha : 0 < a) : S.Low (S.shade a) :=
  ⟨a, ha, S.bound_shade _⟩

lemma mild_shade (a : ℝ) : S.Mild (S.shade a) :=
  ⟨max (-a) 1, by positivity, (S.bound_shade _).mono (le_max_left _ _)⟩

variable {S} {K : LogScale u}

lemma Good.factor_shade {x : UltraGerm u ℂ} (hx : S.Low x) :
    ∃ a : ℝ, 0 < a ∧ ∃ y, S.Low y ∧ x = y * S.shade a := by
  obtain ⟨c, hc, h⟩ := hx
  refine ⟨c/2, half_pos hc, x * S.shade (-(c/2)), ⟨c/2, half_pos hc, ?_⟩, ?_⟩
  · exact (h.mul (S.bound_shade _)).mono (by linarith)
  · rw [mul_assoc, shade_neg_mul, mul_one]

lemma Good.shade {x : UltraGerm u ℂ} (hx : S.Mild x) :
    ∀ᶠ a in (atTop : Filter ℝ), S.Low (S.shade a * x) := by
  obtain ⟨c, _, h⟩ := hx
  filter_upwards [eventually_ge_atTop (c+1)] with a ha
  exact ⟨1, one_pos, ((S.bound_shade _).mul h).mono (by linarith)⟩

lemma All.shade [Finite I] [Finite J] {M : Matrix I J (UltraGerm u ℂ)} (h : S.All .mild M)
    (hs : IntermediateScale K S) :
    ∀ᶠ a in (atTop : Filter ℝ), K.log.All .sub (S.shade a • M) :=
  eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (h i j).shade.mono fun _ h => (h.stepDn hs.lower).toLow.toSub

lemma Guard.shade [Fintype I] [DecidableEq I] {g : GL I (UltraGerm u ℂ)}
    (h : S.Guard .mild g) (hs : IntermediateScale K S) :
    ∀ᶠ a in (atTop : Filter ℝ),
      K.log.All .sub (S.shade a • g.val) ∧ K.log.All .sub (S.shade a • g⁻¹.val) :=
  (h.val.shade hs).and (h.rev.shade hs)

lemma Good.shade_cross {r : LogScale u} {x : UltraGerm u ℂ} (hx : S.Low x)
    (h : ∀ c : ℝ, ∀ᶠ i in u, c * r.height i ≤ S.height i)
    (a : ℝ) :
    ∃ y, r.Tiny y ∧ x = y * r.shade a :=
  ⟨x * r.shade (-a), (hx.stepDn h).tiny_mul (r.mild_shade _),
    by rw [mul_assoc, shade_neg_mul, mul_one]⟩

lemma shade_sub (hs : IntermediateScale K S) {c : ℝ} (hc : 0 < c) :
    K.log.Sub (S.shade c) :=
  ((S.low_shade hc).stepDn hs.lower).toLow.toSub

/-- A subpower factor in a quotient of shades. -/
lemma shade_factor (hs : IntermediateScale K S) {a b : ℝ} (hle : a ≤ b) :
    ∃ y, K.log.Sub y ∧ S.shade b = y * S.shade a := by
  obtain h|rfl := hle.lt_or_eq
  · exact ⟨_, shade_sub hs (sub_pos.mpr h), by rw [← shade_add, sub_add_cancel]⟩
  · exact ⟨_, K.log.sub_one, (one_mul _).symm⟩

lemma pow_shade_factor {β γ : ℝ} (hβ : 0 < β) (hγ : γ < 1) (h : β < γ)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ y, K.log.Sub y ∧
      (K.pow γ (hβ.trans h)).shade b = y * (K.pow β hβ).shade a := by
  obtain ⟨y,hy,eq⟩ := ((K.pow γ (hβ.trans h)).low_shade hb).shade_cross
    (r := K.pow β hβ) (K.pow_gap h) a
  exact ⟨y,(hy.toLow.stepDn (IntermediateScale.pow K hβ (h.trans hγ)).lower).toLow.toSub,eq⟩

/-- A real-valued readout antitone with further multiplication by
subpower scalars cannot, for generic β, distinguish between the positive
powers of exp(−k^β). -/
lemma generic_shade
    (read : UltraGerm u ℂ → ℝ)
    (h : ∀ x y, K.log.Sub x → K.log.Sub y → read (y*x) ≤ read x) :
    ∃ E : Set ℝ, E.Countable ∧
      ∀ β ∉ E, ∀ lo : 0 < β, β < 1 →
        ∀ a : ℝ, 0 < a →
          read ((K.pow β lo).shade a) = read ((K.pow β lo).shade 1) := by
  -- Jump intervals are pairwise disjoint as β varies.
  let J (β : ℝ) : Set ℝ :=
    ⋃ (lo : 0 < β) (a : ℝ) (_ : 0 < a) (b : ℝ) (_ : 0 < b),
      Set.Ioo (read ((K.pow β lo).shade a)) (read ((K.pow β lo).shade b))
  let E := {β | β < 1 ∧ (J β).Nonempty}
  have dis {β γ : ℝ} (hlt : β < γ) (hγ : γ < 1) : Disjoint (J β) (J γ) := by
    rw [Set.disjoint_left]
    intro r h₁ h₂
    simp only [J, Set.mem_iUnion, Set.mem_Ioo] at h₁ h₂
    obtain ⟨lo, a, ha, _, _, ha', _⟩ := h₁
    obtain ⟨_, _, _, b, hb, _, hb'⟩ := h₂
    obtain ⟨y,hy,eq⟩ := pow_shade_factor (K := K) lo hγ hlt a hb
    rw [eq] at hb'
    exact (ha'.trans hb').not_ge
      (h _ _ (shade_sub (IntermediateScale.pow K lo (hlt.trans hγ)) ha) hy)
  refine ⟨E, Set.PairwiseDisjoint.countable_of_isOpen (s := J) ?_ ?_ (fun _ h => h.2),
    fun β hβ lo hi a ha => ?_⟩
  · intro β hβ γ hγ hne
    rcases hne.lt_or_gt with lt|gt
    · exact dis lt hγ.1
    · exact (dis gt hβ.1).symm
  · intro β _
    unfold J
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo
  · have ge (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
        read ((K.pow β lo).shade d) ≤ read ((K.pow β lo).shade c) := by
      by_contra! lt
      obtain ⟨r, hr⟩ := exists_between lt
      apply hβ
      refine ⟨hi, r, ?_⟩
      simp only [J, Set.mem_iUnion]
      exact ⟨lo,c,hc,d,hd,hr⟩
    exact (ge _ _ one_pos ha).antisymm (ge _ _ ha one_pos)

end LogScale

/-! ## The two modes in scaled coordinates

For each of the two modes (active/dormant) we have a "shade" function,
allowing us to multiply by small scalars to obtain subpower matrices even
when the profile uses bigger ones. The dormant shade is just unity, since
we have better frame control.
-/

inductive Mode
| active
| dormant

namespace Mode

open Specialization

variable (m : Mode) (K S : LogScale u)

def shade (m : Mode) (S : LogScale u) (a : ℝ) : UltraGerm u ℂ :=
  match m with
  | .active => S.shade a
  | .dormant => 1

lemma shade_add (a b : ℝ) :
    m.shade S (a+b) = m.shade S a * m.shade S b := by
  cases m
  · exact S.shade_add a b
  · exact (one_mul _).symm

/-- Allowed error. -/
def Noise (m : Mode) (K S : LogScale u) (x : UltraGerm u ℂ) : Prop :=
  match m with
  | .active => K.Tiny x
  | .dormant => S.Low x

lemma noise_zero : m.Noise K S 0 := by
  cases m
  · exact K.good_zero
  · exact S.good_zero

variable {K S}

lemma shade_sub (hs : IntermediateScale K S) {a : ℝ} (ha : 0 < a) :
    K.log.Sub (m.shade S a) := by
  cases m
  · exact LogScale.shade_sub hs ha
  · exact K.log.sub_one

variable {m}

lemma Noise.mul (hs : IntermediateScale K S) {x y : UltraGerm u ℂ}
    (hx : m.Noise K S x) (hy : K.log.Mild y) :
    m.Noise K S (y*x) := by
  cases m
  · exact (((hy.stepUp hs.lower).toMild.stepUp hs.upper).toMild).mul_tiny hx
  · exact (hy.stepUp hs.lower).mul_low hx

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Ready to use a scaled frame if multiplying by this shade works. -/
def Ready (m : Mode) (K S : LogScale u) (a : ℝ) (g : GL I (UltraGerm u ℂ)) : Prop :=
  0 < a ∧ K.log.All .sub (m.shade S a • g.val) ∧ K.log.All .sub (m.shade S a • g⁻¹.val)

lemma ready_active (hs : IntermediateScale K S) {g : GL I (UltraGerm u ℂ)} (h : S.Guard .mild g) :
    ∀ᶠ a in atTop, active.Ready K S a g :=
  (eventually_gt_atTop 0).and (h.shade hs)

lemma ready_dormant {g : GL I (UltraGerm u ℂ)} (h : K.log.Guard .sub g)
    {a} (ha : 0 < a) : dormant.Ready K S a g := by
  unfold Ready
  rw [shade, one_smul, one_smul]
  exact ⟨ha,h.val,h.rev⟩

lemma Ready.perturb {g h : GL I (UltraGerm u ℂ)} {a}
    (hg : m.Ready K S a g) (hh : K.log.Guard .sub h) :
    m.Ready K S a (g * h) := by
  refine ⟨hg.1,?_,?_⟩
  · rw [Units.val_mul, ← Matrix.smul_mul]
    exact hg.2.1.mul hh.val
  · rw [_root_.mul_inv_rev, Units.val_mul, ← Matrix.mul_smul]
    exact hh.rev.mul hg.2.2

/-- Scaled arrow criterion. -/
structure Arrow (m : Mode) (K S : LogScale u)
    (F : Frame I (UltraGerm u ℂ)) (G : Frame J (UltraGerm u ℂ))
    (M : Matrix J I (UltraGerm u ℂ)) : Prop where
  bound : K.log.All .sub M
  noise : ∀ i j, F.degree j < G.degree i → m.Noise K S (F.Twist G M i j)

lemma Arrow.strict {F : Frame I (UltraGerm u ℂ)} {G : Frame J (UltraGerm u ℂ)}
    {M : Matrix J I (UltraGerm u ℂ)}
    (hb : K.log.All .sub M) (h : F.Arrow G M) :
    m.Arrow K S F G M :=
  ⟨hb, fun i j hij => by rw [h (by beta_reduce; omega)]; exact noise_zero ..⟩

lemma Arrow.one {F : Frame I (UltraGerm u ℂ)} :
    m.Arrow K S F F 1 :=
  .strict LogScale.All.sub_one (by
    unfold Frame.Arrow
    rw [Frame.twist_one]
    exact ShiftGE.one)

/-- Original frame. -/
def frame (m : Mode) (X : Profile u I) : Frame I (UltraGerm u ℂ) :=
  match m with
  | .active => X.act
  | .dormant => X.dorm

/-- Scaled frame. -/
def scaled (m : Mode) (d : WeightScale K) (X : Profile u I) : Frame I (UltraGerm u ℂ) :=
  ⟨(m.frame X).degree, d.dress X.wt (m.frame X).basis⟩

variable {N : ℕ} {d : WeightScale K} {X : Profile u I} {Y : Profile u J}

lemma degree_le (m : Mode) (h : X.ScaledTame d S N) :
    ∀ i, (m.scaled d X).degree i ≤ N := by
  cases m
  · exact h.act_le
  · exact h.dorm_le

lemma ready_scaled (m : Mode) (hs : IntermediateScale K S)
    (h : X.ScaledTame d S N) :
    ∀ᶠ a in atTop, m.Ready K S a (m.scaled d X).basis := by
  cases m
  · have hD := ((d.mild_D X.wt).stepUp hs.lower).toMild
    exact ready_active hs ((hD.inv.mul h.act).mul hD)
  · exact (eventually_gt_atTop 0).mono fun _ ha => ready_dormant h.dorm ha

lemma twist_turn (m : Mode) (d : WeightScale K) (X : Profile u I) (Y : Profile u J)
    (M : Matrix J I (UltraGerm u ℂ)) :
    (m.scaled d X).Twist (m.scaled d Y) (d.turn X.wt Y.wt M) =
      d.turn X.wt Y.wt ((m.frame X).Twist (m.frame Y) M) := by
  change (d.dress Y.wt (m.frame Y).basis)⁻¹.val *
    d.turn X.wt Y.wt M * (d.dress X.wt (m.frame X).basis).val = _
  rw [← WeightScale.dress_inv, Frame.Twist, d.turn_mul _ _ X.wt,
    d.turn_mul _ _ Y.wt]
  rfl

lemma arrow_scaled (m : Mode) (hs : IntermediateScale K S)
    {M : Matrix J I (UltraGerm u ℤ)} (h : X.ScaledArrow d S Y M) :
    m.Arrow K S (m.scaled d X) (m.scaled d Y)
      (d.turn X.wt Y.wt (M.map (glow u))) := by
  refine ⟨h.bound,fun i j hij => ?_⟩
  rw [twist_turn, d.turn_apply, mul_right_comm]
  apply Noise.mul hs
  · cases m
    · exact h.act i j hij
    · exact h.dorm i j hij
  · have pow {x : UltraGerm u ℂ} (hx : K.log.Mild x) (n : ℕ) : K.log.Mild (x^n) := by
      induction n with
      | zero => rw [pow_zero]; exact K.log.mild_one
      | succ n ih => rw [pow_succ]; exact ih.mul hx
    exact (pow d.low_inv.toSub.toMild _).mul (pow d.mild _)

private lemma section_aux (m : Mode) (hs : IntermediateScale K S) (d : WeightScale K)
    (R : Matrix I J (UltraGerm u ℂ) → Prop)
    (ha : ∃ P, R P ∧ S.All .mild P ∧ Y.act.Arrow X.act P)
    (hd : ∃ P, R P ∧ K.log.All .sub P ∧ PreservesWeights Y.wt X.wt P ∧ Y.dorm.Arrow X.dorm P) :
    ∃ a > (0 : ℝ), ∃ P, R P ∧
      m.Arrow K S (m.scaled d Y) (m.scaled d X)
        (m.shade S a • d.turn Y.wt X.wt P) := by
  have : ∃ a > (0 : ℝ), ∃ P, R P ∧ (m.frame Y).Arrow (m.frame X) P ∧
      K.log.All .sub (m.shade S a • d.turn Y.wt X.wt P) := by
    cases m
    · obtain ⟨P,hP,gP,arr⟩ := ha
      have gY := ((d.mild_D Y.wt).stepUp hs.lower).toMild
      have gX := ((d.mild_D X.wt).stepUp hs.lower).toMild
      obtain ⟨a,hg,hpos⟩ := ((((gX.rev.mul gP).mul gY.val).shade hs).and
        (eventually_gt_atTop 0)).exists
      exact ⟨a,hpos,P,hP,arr,hg⟩
    · obtain ⟨P,hP,gP,hw,arr⟩ := hd
      refine ⟨1,one_pos,P,hP,arr,?_⟩
      rw [shade, one_smul]
      exact d.turn_sub _ _ gP hw
  obtain ⟨a,hpos,P,hP,arr,hg⟩ := this
  refine ⟨a,hpos,P,hP,.strict hg ?_⟩
  intro i j hij
  rw [← d.turn_smul, twist_turn, d.turn_apply]
  have zero := arr (i := i) (j := j) hij
  unfold Frame.Twist at zero ⊢
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, zero,
    smul_zero, mul_zero, zero_mul]

lemma section_scaled (m : Mode) (hs : IntermediateScale K S) (d : WeightScale K)
    {M : Matrix J I (UltraGerm u ℤ)} (h : X.Surj K S Y M) :
    ∃ a > (0 : ℝ), ∃ Q : Matrix I J (UltraGerm u ℂ),
      d.turn X.wt Y.wt (M.map (glow u)) * Q = m.shade S a • (1 : Matrix J J (UltraGerm u ℂ)) ∧
      m.Arrow K S (m.scaled d Y) (m.scaled d X) Q := by
  obtain ⟨a,hpos,P,hP,hQ⟩ := section_aux (X := X) (Y := Y) m hs d
    (fun P => M.map (glow u) * P = 1) h.act_split h.dorm_split
  exact ⟨a,hpos,_,by rw [Matrix.mul_smul, ← WeightScale.turn_mul, hP, WeightScale.turn_one],hQ⟩

lemma retract_scaled (m : Mode) (hs : IntermediateScale K S) (d : WeightScale K)
    {M : Matrix J I (UltraGerm u ℤ)} (h : X.Inj K S Y M) :
    ∃ a > (0 : ℝ), ∃ Q : Matrix I J (UltraGerm u ℂ),
      Q * d.turn X.wt Y.wt (M.map (glow u)) = m.shade S a • (1 : Matrix I I (UltraGerm u ℂ)) ∧
      m.Arrow K S (m.scaled d Y) (m.scaled d X) Q := by
  obtain ⟨a,hpos,P,hP,hQ⟩ := section_aux (X := X) (Y := Y) m hs d
    (fun P => P * M.map (glow u) = 1) h.act_split h.dorm_split
  exact ⟨a,hpos,_,by rw [Matrix.smul_mul, ← WeightScale.turn_mul, hP, WeightScale.turn_one],hQ⟩

end Mode

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
