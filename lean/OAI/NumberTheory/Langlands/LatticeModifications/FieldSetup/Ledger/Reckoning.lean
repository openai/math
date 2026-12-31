module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Book
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.RatScale

/-!
# Adjustments for folded clocks

`adjust_folded`: the centering coordinate is literally unchanged when
we use the correct degree. `account`: a rational scalar converts the
moved global datum to the folded readings up to units, except for the
expected p-power correction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

open Analysis.Langlands

open ArithmeticShtukas.Pulse Tori Matrix

def trace {n : ℕ} {Emb : Type} [Fintype Emb] : Cochar n Emb →+ ℤ where
  toFun c := ∑ e, ∑ r, c e r
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]

lemma trace_shift {n : ℕ} {Emb : Type} [Fintype Emb]
    (θ : Equiv.Perm Emb) (c : Cochar n Emb) :
    trace (shift θ c) = trace c :=
  θ.symm.sum_comp (fun e => ∑ r, c e r)

lemma trace_eq {n : ℕ} {Emb : Type} [Fintype Emb] {s : Step n Emb} {c}
    (h : s.Matches c) : trace c = -s.charge := by
  classical
  obtain ⟨hs,j,rfl⟩ := h
  simp [trace, Step.here, ite_and, Step.charge, hs]
  split <;> decide

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {J : Type}
variable {L : S.Ledger J} {B : Finset Nat.Primes}

lemma degree (h : L.OK B) (T : l.Stop J) :
    trace (-(L.D T)) = ∑ i, (L.step i).charge * T.k i := by
  rw [map_neg, D, disp, map_sum, ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  generalize T.k i = m
  induction m using int_ind with
  | zero => simp
  | succ n =>
    rw [osum_add_one, map_add, trace_shift, trace_eq (h.steps i), neg_add, neg_neg,
      mul_add, mul_one, add_left_inj]

lemma det_diag {n : ℕ} {R : Type} [CommRing R] (a : Fin n → Rˣ) :
    GeneralLinearGroup.det (MGL.diag a) = ∏ i, a i := by
  apply Units.ext
  simp [MGL.val_diag]

lemma logDet_negative_time {n : ℕ} (a : MGL n (Adele F)) :
    (MGL.logDet a).toAdd = -(Idele.time _ (GeneralLinearGroup.det a)).toAdd := by
  change (logEquiv _).toAdd = _
  simp [Idele.time_apply, logEquiv_apply, negLogEquiv_apply]

section
variable [ReflexLaws]

lemma logDet_shifted (h : L.OK B) (x) :
    (MGL.logDet (L.shifted x)).toAdd =
      (∑ i, (L.step i).charge * L.time x i) + (MGL.logDet L.h).toAdd := by
  rw [shifted, motion, map_mul, toAdd_mul]
  congr 1
  simp only [logDet_negative_time, left_apply, det_diag, translate_apply, Finset.prod_apply,
    map_prod, ReflexLaws.time_reflex, toAdd_prod, toAdd_zpow]
  rw [Finset.sum_comm, ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [zsmul_eq_mul]
  rw [←Finset.sum_mul, ←Int.cast_sum, Finset.sum_comm]
  change -((trace (-(L.η i)) : ℝ) * _) = _
  rw [map_neg, trace_eq (h.steps i), neg_neg, time, mul_neg]

lemma time_normMap (C : ℕ) (x : Idele S.E) :
    (Idele.time ℚ (normMap C x)).toAdd = C * (Idele.time _ x).toAdd := by
  refine (congrArg Multiplicative.toAdd (ReflexLaws.time_reflex
    (n := 1) (F := ℚ) (fun _ _ => (C : ℤ)) x 0)).trans ?_
  erw [Fintype.sum_eq_single (Algebra.ofId ℚ S.E)]
  · simp
  intro _ ne
  exact False.elim (ne (Subsingleton.elim ..))

lemma time_scale (L : S.Ledger J) (d x) :
    (Idele.time ℚ (L.scale d x)).toAdd = -(∑ i, d.total i * L.time x i) := by
  change (Idele.time ℚ (∏ i, normMap _ _)).toAdd = _
  rw [map_prod, toAdd_prod, ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [time_normMap, time, mul_neg, neg_neg]
  rfl

variable {T : l.Stop J} {d d' : S.Dial}

lemma adjust_folded (h : L.OK B) (hat : L.At T d d') :
    -(MGL.logDet (L.shifted T.x)).toAdd + Digit.logP p * trace (-(L.D T)) +
      d'.bias T.a.step = L.adjust d := by
  have eq i : (T.a.step i).charge = (L.step i).charge := by rw [hat.reads i]; rfl
  rw [adjust, logDet_shifted h, degree h, Int.cast_sum, neg_add_rev, add_assoc,
    add_assoc, add_right_inj, Finset.mul_sum]
  simp only [Dial.bias, eq, ←Finset.sum_neg_distrib, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [eq_sub_iff_add_eq.mpr (hat.t₁ i), Int.cast_mul]
  ring
end

def turns (T : l.Stop J) (d : S.Dial) : ℤ := ∑ i, d.total i * T.k i

variable {T : l.Stop J} {d d' : S.Dial}

lemma scalar_diff (hat : L.At T d d') :
    d.mainScale - d'.mainScale =
      turns T d * Digit.logP p - ∑ i, d.total i * L.time T.x i := by
  have eq i : d.t₁ i - d.t₃ i = d'.t₁ i - d'.t₃ i := by
    rw [eq_sub_iff_add_eq.mpr (hat.t₁ i), eq_sub_iff_add_eq.mpr (hat.t₃ i)]
    ring
  rw [Dial.mainScale, Dial.mainScale, sub_sub_sub_cancel_right]
  unfold Dial.mainR
  simp_rw [eq]
  rw [add_sub_add_right_eq_sub, turns, Int.cast_sum, Finset.sum_mul,
    ←Finset.sum_sub_distrib, ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [eq_sub_iff_add_eq.mpr (hat.t₂ i), eq_sub_iff_add_eq.mpr (hat.t₃ i),
    Int.cast_mul, Int.cast_natCast, Dial.total, Dial.extraR, Dial.extraR,
    ←hat.power i, Nat.cast_add, Nat.cast_ofNat]
  rcases (d.power (.inl i)).eq_zero_or_pos with he|hp
  · rw [he, Nat.cast_zero]; ring
  · rw [eq_sub_iff_add_eq.mpr (hat.extra i hp)]; ring


local notation "sc" => GeneralLinearGroup.scalar

lemma moved_eq (L : S.Ledger J) (x : J → Idele S.E) (d : S.Dial) (j r : ℝ) :
    (L.book d j).moved x =
      sc _ (L.scale d x * arch (d.mainScale - r)) *
        S.absAdele (L.shifted x) (L.adjust d) r := by
  have eq : Rep.oo S.Main d.mainScale = sc _ (arch (d.mainScale-r)) * Rep.oo S.Main r := by
    unfold arch Rep.oo
    rw [←map_mul, ←map_mul, ←map_mul, ←ofAdd_add, sub_add_cancel]
  change sc _ (L.scale d x) * S.W (left L.η (L.assign 1 x)) *
    S.absAdele L.h (L.adjust d) d.mainScale = _
  unfold FieldSetup.absAdele shifted motion
  simp only [eq, mul_assoc, map_mul]
  rw [←mul_assoc (S.W (left _ _)), ←GeneralLinearGroup.scalar_commute _
      (S.W (left _ _)), mul_assoc, ←mul_assoc (S.W (left _ _))]
  unfold Rep.oo
  rw [←GeneralLinearGroup.scalar_commute _ (S.W (left _ _)), mul_assoc,
    ←mul_assoc (S.W (left _ _)), ←map_mul, ←(MGL.split_commute ..).eq, map_mul, mul_assoc]


theorem account [ReflexLaws] (hat : L.At T d d') (j : ℝ) :
    ∃ (q : ℚˣ) (y : Idele ℚ), Compensated p (turns T d) y ∧
      sc _ (Idele.principal ℚ q) * (L.book d j).moved T.x =
        sc _ y * S.absAdele (L.shifted T.x) (L.adjust d) d'.mainScale := by
  let z := L.scale d T.x * arch (d.mainScale - d'.mainScale)
  have hz : (Idele.time ℚ z).toAdd = -(turns T d * Digit.logP p) := by
    unfold z
    rw [map_mul, toAdd_mul, time_arch, scalar_diff hat, time_scale]
    abel
  obtain ⟨q,hq⟩ := compensate p _ z hz
  exact ⟨q, _, hq, by rw [moved_eq _ _ _ _ d'.mainScale, ←mul_assoc, ←map_mul]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
