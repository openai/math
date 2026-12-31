module

public import OAI.NumberTheory.Langlands.StepProfile.Fold
public import OAI.NumberTheory.Langlands.PhaseData.PhaseRel
public import OAI.NumberTheory.Langlands.PhaseData.Uniform

/-!
# Phase occupations and width cost

The ordinary fold applied after lumping by rows. Mass is unchanged on
an interval of length L. In particular cost controls mass (equality iff
uniform); watch the label normalization factor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory

variable {G H ι : Type*}

namespace StepProfile

variable (x y : StepProfile G) (π : G → H)

open Classical in
lemma lump_apply (s h) :
    x.lump π s h = ∑' g, if π g = h then x s g else 0 := rfl

@[simp] lemma zero_lump : (0 : StepProfile G).lump π = 0 := by ext; simp [lump_apply]

lemma scale_lump (t) : (x.scale t).lump π = (x.lump π).scale t := by
  ext
  simp only [lump_apply, scale_apply, ← tsum_mul_left]
  refine tsum_congr (fun _ => ?_)
  split <;> simp

lemma lump_of_injective (hπ : Function.Injective π) (s g) :
    x.lump π s (π g) = x s g := by
  rw [lump_apply, tsum_eq_single g]
  · simp
  · intro g' h
    exact ite_eq_right (mt (@hπ g' g) h)

lemma lump_support {a b} (h : x.support ≤ Band.Ico a b) :
    (x.lump π).support ≤ Band.Ico a b := by
  rw [Band.le_iff]
  intro s k hk
  by_contra hs
  have he (g) : x s g = 0 := by_contra fun hn => hs (h (x := (s,g)) hn)
  simp [lump_apply, he] at hk

variable [Finite G]

lemma add_lump : (x + y).lump π = x.lump π + y.lump π := by
  cases nonempty_fintype G
  ext
  simp only [add_apply, lump_apply, tsum_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  split <;> simp

lemma lump_mono {x y : StepProfile G} (h : x ≤ y) : x.lump π ≤ y.lump π := by
  obtain ⟨z, rfl⟩ := exists_add_of_le h
  rw [add_lump]
  exact le_self_add

lemma lump_fiber (s h) : x.lump π s h = ∑' g : {g // π g = h}, x s g := by
  classical
  cases nonempty_fintype G
  simp only [lump_apply, tsum_fintype, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

lemma le_lump (s g) : x s g ≤ x.lump π s (π g) := by
  rw [lump_fiber]
  let := Fintype.ofFinite {k // π k = π g}
  rw [tsum_fintype]
  exact Finset.single_le_sum (f := fun k : {k // π k = π g} => x s k)
    (fun _ _ => x.nonneg ..) (Finset.mem_univ ⟨g,rfl⟩)

lemma tsum_lump [Finite H] (s) : (∑' h, x.lump π s h) = ∑' g, x s g := by
  cases nonempty_fintype G
  cases nonempty_fintype H
  simp only [lump_apply, tsum_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single (π g)]
  · simp
  · exact fun _ _ h => ite_eq_right (Ne.symm h)
  · simp

lemma mass_eq_integral : x.mass = ∫ s, ∑' g, x s g := by
  cases nonempty_fintype G
  simp [mass, tsum_fintype, integral_finsetSum _ (fun g _ => x.integrable g)]

@[simp] lemma mass_lump [Finite H] : (x.lump π).mass = x.mass := by
  simp [mass_eq_integral, tsum_lump]

end StepProfile

namespace PhaseData

section
variable (P : PhaseData G) (x y : StepProfile G)

open Classical in
lemma raw_apply (s r) : P.raw x s r = ∑' g, if P.row g = r then x s g else 0 := rfl

@[simp] lemma raw_zero : P.raw 0 = 0 := StepProfile.zero_lump _

lemma raw_add [Finite G] : P.raw (x + y) = P.raw x + P.raw y := StepProfile.add_lump ..

lemma raw_scale (t) : P.raw (x.scale t) = (P.raw x).scale t := StepProfile.scale_lump ..

lemma raw_mono [Finite G] {x y : StepProfile G} (h : x ≤ y) : P.raw x ≤ P.raw y :=
  StepProfile.lump_mono _ h

lemma fold_period (s r) (i : ℤ) : P.fold x (s + i * P.L) ((P.step ^ i) r) = P.fold x s r :=
  (P.raw x).fold_period P.L P.step s r i

lemma fold_nonneg (s r) : 0 ≤ P.fold x s r := (P.raw x).fold_nonneg ..

@[simp] lemma fold_zero (s r) : P.fold 0 s r = 0 := by simp [fold]

lemma fold_scale (t s r) : P.fold (x.scale t) s r = max t 0 * P.fold x s r := by
  rw [fold, raw_scale, StepProfile.fold_scale]; rfl

lemma peak_nonneg (r) : 0 ≤ P.peak x r :=
  Real.iSup_nonneg (fun _ => P.fold_nonneg ..)

@[simp] lemma peak_zero (r) : P.peak 0 r = 0 := by simp [peak]
@[simp] lemma cost_zero : P.cost 0 = 0 := by simp [cost]

lemma peak_le {r t} (h : ∀ s, P.fold x s r ≤ t) : P.peak x r ≤ t :=
  ciSup_le h

/-- Peak-constant profile on the fundamental domain. -/
def envelope : StepProfile P.Row where
  toFun s r := if 0 ≤ s ∧ s < P.L then P.peak x r else 0
  compactStep' := by
    classical
    simpa [Set.mem_Ico] using
      (CompactStep.ico 0 P.L).map (fun p r => if p then P.peak x r else 0)
        (show _ = (fun _ => 0) from by simp)
  nonneg' s r := by split; exact P.peak_nonneg ..; exact le_rfl

lemma envelope_apply (s r) :
    P.envelope x s r = if 0 ≤ s ∧ s < P.L then P.peak x r else 0 := rfl

lemma Valid.L_pos {P : PhaseData G} (h : P.Valid) : 0 < P.L :=
  lt_of_lt_of_le (by norm_num) h.L_bound

end

variable (P : PhaseData G)
section

variable (hL : 0 < P.L) (x y : StepProfile G)

include hL

lemma finite_range_fold (r) : (Set.range (fun s => P.fold x s r)).Finite := by
  apply ((P.raw x).finite_range_fold hL P.step).subset
  rintro _ ⟨s, rfl⟩
  exact ⟨(s,r), rfl⟩

lemma exists_eq_peak (r) : ∃ s, P.fold x s r = P.peak x r :=
  (Set.range_nonempty _).csSup_mem (P.finite_range_fold hL x r)

lemma le_peak (s r) : P.fold x s r ≤ P.peak x r :=
  le_ciSup (P.finite_range_fold hL x r).bddAbove s

lemma peak_rel {r k} (h : P.Rel r k) : P.peak x r = P.peak x k := by
  have hle (r k) (h : P.Rel r k) : P.peak x r ≤ P.peak x k := by
    obtain ⟨i,rfl⟩ := h
    refine P.peak_le x fun s => ?_
    rw [← P.fold_period x s r i]
    exact P.le_peak hL ..
  exact (hle r k h).antisymm (hle k r h.symm)

lemma peak_scale (t r) : P.peak (x.scale t) r = max t 0 * P.peak x r := by
  obtain ⟨s, hs⟩ := P.exists_eq_peak hL x r
  apply le_antisymm
  · refine P.peak_le _ fun u => ?_
    rw [fold_scale]
    exact mul_le_mul_of_nonneg_left (P.le_peak hL ..) (le_max_right ..)
  rw [← hs, ← fold_scale]
  exact P.le_peak hL ..

lemma cost_nonneg : 0 ≤ P.cost x :=
  div_nonneg (mul_nonneg (tsum_nonneg (P.peak_nonneg x)) hL.le) (Nat.cast_nonneg _)

lemma cost_scale (t) : P.cost (x.scale t) = max t 0 * P.cost x := by
  simp [cost, P.peak_scale hL, tsum_mul_left, mul_assoc, mul_div_assoc]

lemma mass_envelope : (P.envelope x).mass = (∑' r, P.peak x r) * P.L := by
  rw [StepProfile.mass, ← tsum_mul_right]
  apply tsum_congr
  intro r
  have he : (fun s => P.envelope x s r) =
      (Set.Ico 0 P.L).indicator (fun _ => P.peak x r) := by
    classical
    ext
    simp [envelope_apply, Set.indicator]
  rw [he, integral_indicator measurableSet_Ico]
  simp [hL.le, mul_comm]

lemma turn_le_envelope : (P.raw x).turn P.L P.step 0 ≤ P.envelope x := by
  rw [StepProfile.le_iff]
  intro s r
  rw [StepProfile.turn_apply _ hL, envelope_apply]
  simp only [zero_add, Set.mem_Ico]
  split
  · exact P.le_peak hL ..
  · exact le_rfl

lemma turn_eq_envelope_iff :
    (P.raw x).turn P.L P.step 0 = P.envelope x ↔ P.Uniform x := by
  constructor
  · intro h
    have he (s r) : P.fold x s r = P.peak x r := by
      obtain ⟨i, hi⟩ := (existsUnique_add_zsmul_mem_Ico hL s 0).exists
      rw [zsmul_eq_mul] at hi
      rw [← P.fold_period x s r i, P.peak_rel hL x (.step r i)]
      have := DFunLike.congr_fun h (s + i * P.L)
      replace this := congrFun this ((P.step ^ i) r)
      rw [StepProfile.turn_apply _ hL, ite_eq_left hi, envelope_apply] at this
      rw [zero_add] at hi
      exact this.trans (ite_eq_left hi)
    exact fun s t r => (he s r).trans (he t r).symm
  · intro h
    ext s r
    rw [StepProfile.turn_apply _ hL, envelope_apply]
    simp only [zero_add, Set.mem_Ico]
    split
    · obtain ⟨t, ht⟩ := P.exists_eq_peak hL x r
      exact (h s t r).trans ht
    · rfl

variable [Finite G]

lemma fold_add (s r) : P.fold (x + y) s r = P.fold x s r + P.fold y s r := by
  simp [fold, raw_add, StepProfile.fold_add _ _ hL]

lemma fold_sum (S : Finset ι) (f : ι → StepProfile G) (s r) :
    P.fold (∑ i ∈ S, f i) s r = ∑ i ∈ S, P.fold (f i) s r := by
  classical
  induction S using Finset.induction_on <;> simp [P.fold_add hL, *]

lemma fold_mono {x y : StepProfile G} (h : x ≤ y) (s r) :
    P.fold x s r ≤ P.fold y s r :=
  StepProfile.fold_mono hL (P.raw_mono h) ..

lemma le_fold (s g) : x s g ≤ P.fold x s (P.row g) :=
  (x.le_lump P.row s g).trans ((P.raw x).le_fold hL ..)

lemma peak_mono {x y : StepProfile G} (h : x ≤ y) (r) : P.peak x r ≤ P.peak y r :=
  P.peak_le _ (fun _ => (P.fold_mono hL h ..).trans (P.le_peak hL ..))

lemma peak_add_le (r) : P.peak (x + y) r ≤ P.peak x r + P.peak y r := by
  refine P.peak_le _ fun s => ?_
  rw [P.fold_add hL]
  exact add_le_add (P.le_peak hL ..) (P.le_peak hL ..)

lemma cost_mono {x y : StepProfile G} (h : x ≤ y) : P.cost x ≤ P.cost y := by
  cases nonempty_fintype P.Row
  simp only [cost, tsum_fintype]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun _ _ => P.peak_mono hL h _) hL.le) (Nat.cast_nonneg _)

lemma cost_add_le : P.cost (x + y) ≤ P.cost x + P.cost y := by
  cases nonempty_fintype P.Row
  simp only [cost, tsum_fintype, ← add_div, ← add_mul, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun _ _ => P.peak_add_le hL ..) hL.le) (Nat.cast_nonneg _)

lemma peak_sup_le (r) : P.peak (x ⊔ y) r ≤ P.peak x r + P.peak y r :=
  le_trans (P.peak_mono hL (sup_le le_self_add le_add_self) _) (P.peak_add_le hL x y r)

lemma cost_sup_le : P.cost (x ⊔ y) ≤ P.cost x + P.cost y :=
  le_trans (P.cost_mono hL (sup_le le_self_add le_add_self)) (P.cost_add_le hL x y)

lemma mass_fold (a : ℝ) : (∑' r, ∫ s in Set.Ico a (a + P.L), P.fold x s r) = x.mass :=
  ((P.raw x).mass_fold hL P.step a).trans (StepProfile.mass_lump ..)

lemma mass_turn (a) : ((P.raw x).turn P.L P.step a).mass = x.mass :=
  ((P.raw x).mass_turn hL P.step a).trans (StepProfile.mass_lump ..)

variable [Nonempty G]

lemma card_mul_cost : Nat.card G * P.cost x = (P.envelope x).mass := by
  rw [P.mass_envelope hL]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

lemma mass_le : x.mass ≤ Nat.card G * P.cost x := by
  rw [P.card_mul_cost hL, ← P.mass_turn hL x 0]
  exact StepProfile.mass_mono (P.turn_le_envelope hL x)

lemma mass_eq_iff : x.mass = Nat.card G * P.cost x ↔ P.Uniform x := by
  rw [P.card_mul_cost hL, ← P.mass_turn hL x 0, ← P.turn_eq_envelope_iff hL]
  refine ⟨fun he => ?_, congrArg StepProfile.mass⟩
  by_contra hne
  exact (StepProfile.mass_strictMono ((P.turn_le_envelope hL x).lt_of_ne hne)).ne he

end

lemma row_step_zpow (e : Equiv.Perm G) (he : ∀ g, P.row (e g) = P.step (P.row g))
    (g) (i : ℤ) : P.row ((e ^ i) g) = (P.step ^ i) (P.row g) := by
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_add, zpow_one, zpow_one,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, he, ih]
  | pred i ih =>
    apply P.step.injective
    rw [← he, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply]
    nth_rw 1 [← zpow_one e]
    nth_rw 1 [← zpow_one P.step]
    rw [← zpow_add, ← zpow_add, add_comm 1, sub_add_cancel, ih]

lemma fold_fiber [Finite G] (hL : 0 < P.L) (e : Equiv.Perm G)
    (he : ∀ g, P.row (e g) = P.step (P.row g)) (x : StepProfile G) (s r) :
    P.fold x s r = ∑' g : {g // P.row g = r}, x.fold P.L e s g := by
  let A := {g // P.row g = r}
  let := Fintype.ofFinite A
  have h (i : ℤ) :
      P.raw x (s + i * P.L) ((P.step ^ i) r) =
        ∑ g : A, x (s + i * P.L) ((e ^ i) g) := by
    let f : A ≃ {g // P.row g = (P.step ^ i) r} :=
      (e ^ i).subtypeEquiv (fun g => by rw [P.row_step_zpow e he, Equiv.apply_eq_iff_eq])
    rw [raw, StepProfile.lump_fiber, ← f.tsum_eq, tsum_fintype]
    rfl
  change _ = ∑' g : A, x.fold P.L e s g
  rw [tsum_fintype, fold, StepProfile.fold, tsum_congr h]
  exact Summable.tsum_finsetSum (f := fun (g : A) i => x (s + (i : ℤ) * P.L) ((e ^ i) g))
    (fun _ _ => x.fold_summable hL ..)

lemma fold_row (hinj : Function.Injective P.row) (e : Equiv.Perm G)
    (he : ∀ g, P.row (e g) = P.step (P.row g)) (x : StepProfile G) (s g) :
    P.fold x s (P.row g) = x.fold P.L e s g := by
  apply tsum_congr
  intro i
  rw [← P.row_step_zpow e he, raw, x.lump_of_injective P.row hinj]

namespace Valid

variable [Finite G] {P} (h : P.Valid)

include h

lemma bijective_row (he : P.e = 1) : Function.Bijective P.row := by
  cases nonempty_fintype G
  cases nonempty_fintype P.Row
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨h.row_surj, ?_⟩
  simpa [he, Nat.card_eq_fintype_card] using h.card

variable {x : StepProfile G} {b a : ℝ}

lemma raw_le (hx : ∀ s g, x s g ≤ b) (s r) : P.raw x s r ≤ P.e * b := by
  classical
  cases nonempty_fintype G
  rw [raw, StepProfile.lump_fiber, tsum_fintype]
  apply le_trans (Finset.sum_le_sum (fun (g : {g // P.row g = r}) _ => hx s g))
  simp [← Nat.card_eq_fintype_card]
  exact le_of_eq (by rw [show Nat.card {g // P.row g = r} = P.e from h.card_fiber r])

lemma peak_short (hx : ∀ s g, x s g ≤ b)
    (hs : x.support ≤ Band.Ico a (a + P.L)) (r) : P.peak x r ≤ P.e * b :=
  P.peak_le _ fun _ => (P.raw x).fold_le_of_short h.L_pos _
    (x.lump_support P.row hs) (h.raw_le hx) _ _

variable [Nonempty G]

lemma cost_le (hp : ∀ r, P.peak x r ≤ P.e * b) : P.cost x ≤ b * P.L := by
  cases nonempty_fintype P.Row
  rw [cost, tsum_fintype, div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos)]
  apply le_trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun r _ => hp r)) h.L_pos.le)
  rw [Finset.sum_const, nsmul_eq_mul, h.card, Nat.cast_mul, Nat.card_eq_fintype_card,
    Finset.card_univ]
  exact le_of_eq (by ring)

lemma cost_short (hx : ∀ s g, x s g ≤ b)
    (hs : x.support ≤ Band.Ico a (a + P.L)) : P.cost x ≤ b * P.L :=
  h.cost_le (h.peak_short hx hs)

lemma cost_profile {J : Band G} (hw : 0 ≤ b) (hs : J.span ≤ P.L) :
    P.cost (J.profile b) ≤ b * P.L := by
  apply h.cost_short (a := J.left)
  · exact fun _ _ => le_trans (J.profile_apply_le ..) (max_le le_rfl hw)
  · unfold Band.span at hs
    exact (J.support_profile_le _).trans (J.le_hull.trans
      (Band.Ico_mono le_rfl (by linarith)))

end Valid
end PhaseData
end OAI.NumberTheory.Langlands
