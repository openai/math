module

public import OAI.NumberTheory.RankCircuits.Bose.Model

/-! # Masks and universal increment -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Chip

open Polynomial

namespace Device
variable [CommRing A] [Algebra K A]

variable (r : Pair S) (F G : Finset (Pair S))

/-- Encode a split of z. The split parts may be taken as −X (row) and z+X. -/
abbrev mask (r : Pair S) (F G : Finset (Pair S)) (z : A) :=
  ((bundle F Polynomial.X).prod (bundle G (C z + Polynomial.X))).row r

lemma mask_zero :
    Same P (mask r F G (0:A)) (modelDevice A r (F∪G)) := by
  unfold mask
  rw [map_zero,zero_add]
  exact ((bundle_union ..).row _).symm

lemma bundle_inject (z : A) :
    Same P (bundle F (C z)) ((bundle F z).inject) :=
  (bundle_map ..).symm

lemma row_inject_right (D : Device S A[X]) (B : Device S A) :
    Same P ((D.prod B.inject).row r) ((D.row r).prod B) :=
  ((prod_comm ..).row r).trans ((row_inject ..).trans (prod_comm ..))

lemma mask_add_right (z w : A) :
    Le P (mask r F G (z+w)) ((mask r F G z).prod (bundle G w)) := by
  unfold mask
  rw [map_add, add_right_comm (C z) (C w)]
  apply Le.trans _ (row_inject_right ..).le
  apply Le.row
  apply Le.trans _ (prod_assoc ..).ge
  exact ((bundle_add ..).trans ((bundle_inject ..).le.prod_right _)).prod_right _

lemma row_slide' (D : Device S A[X]) (z : A) :
    Le P (D.row r)
      (((D.map (taylorAlgHom (-z))).row r).prod (tap r.site r.score z)) := by
  refine Le.trans ?_ (row_slide r z (D.map (taylorAlgHom (-z))))
  apply Le.row
  refine le_of id (fun _ _ _ h => h) ?_ (fun _ => le_rfl)
  simp [taylor_taylor]

lemma mask_add_left (z w : A) :
    Le P (mask r F G (w+z)) ((bundle (insert r F) w).prod (mask r F G z)) := by
  let y : A[X] := Polynomial.X
  have h : Le P
      (((bundle F y).prod (bundle G (C (w+z) + y))).map (taylorAlgHom (-w)))
      ((bundle F w).inject.prod ((bundle F y).prod (bundle G (C z+y)))) := by
    let φ := (taylorAlgHom (-w)).restrictScalars K
    have h₁ : φ y = C (-w) + y := by simp [φ,y,add_comm]
    have h₂ : φ (C (w+z)+y) = C z + y := by simp [φ,y]; abel
    refine (map_prod_device _ _ φ).le.trans ?_
    refine ((bundle_map ..).le.prod (bundle_map ..).le).trans ?_
    rw [h₁,h₂,map_neg]
    refine ((bundle_add ..).prod_left _).trans ?_
    refine (prod_assoc ..).le.trans ?_
    exact ((bundle_neg ..).trans (bundle_inject ..)).le.prod_left _

  refine (row_slide' P r _ w).trans ?_
  refine (((h.row r).trans (row_inject ..).le).prod_left _).trans ?_
  refine (prod_comm ..).le.trans ((prod_assoc ..).ge.trans ?_)
  exact ((stock_bundle ..).sup (tap_le_bundle (by simp))
    (bundle_mono (Finset.subset_insert ..))).prod_left _

lemma mask_le_left (x : A) :
    Le P (mask r F G x)
      ((bundle (insert r F) x).prod (modelDevice A r (F∪G))) :=
  (by simpa only [add_zero] using
    (mask_add_left P r F G 0 x).trans ((mask_zero ..).le.prod_right _))

omit [Algebra K A] in
lemma mask_val (x : A) (f : F → ℕ) (g : G → ℕ) (e : ℕ) :
    (mask r F G x).val ((f,g),e) =
      (Polynomial.X^(∑ p, f p) * (C x + Polynomial.X)^(∑ p, g p)).coeff e := by
  simp [Finset.prod_pow_eq_pow_sum]

/-- Lowest degree: release the right taps. -/
lemma mask_low (x : A) :
    Le P ((bundle G x).prod (modelDevice A r F)) (mask r F G x) := by
  refine le_deg _ _
    ((Equiv.prodAssoc ..).symm.trans (Equiv.prodCongr (.prodComm ..) (.refl _)))
    (fun _ _ _ h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩) ?_
    (fun p => p.2.2 - (↑(∑ q, p.2.1 q) : ℝ))
    ?_ ?_ ?_ ?_
  · intro p; exact (add_assoc ..).symm.trans (congrArg (· + _) (add_comm ..))

  · refine Layout.IsScore.sub (Layout.At.isScore (s:=r.site) ?_) ?_
    · exact fun _ _ h => congrArg _ (h.2.2 rfl)
    · simp_rw [Nat.cast_sum]
      exact Layout.IsScore.sum fun p _ =>
        Layout.At.isScore (s:=p.val.site) (fun _ _ h => congrArg _ (h.2.1 p rfl))
  · rintro ⟨g,f,e⟩ h
    have ne : e ≠ ∑ q, f q := by
      exact fun he => h (by rw [he,sub_self])
    simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow]
    intro eq; exact (ne eq).elim
  · rintro ⟨g,f,e⟩ h
    have lt : e < ∑ q, f q := Nat.cast_lt.mp (sub_neg.mp h)
    simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow_mul']
    intro ge; exact (lt.not_ge ge).elim
  · rintro ⟨g,f,e⟩ h
    have he : e = ∑ q, f q := Nat.cast_inj.mp (sub_eq_zero.mp h)
    subst e
    simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow_mul',coeff_X_pow]
    rw [← constantCoeff_apply,map_pow]; simp

/-- Highest degree: remove the signal. -/
lemma mask_high (x : A) :
    Le P (modelDevice A r (F∪G)) (mask r F G x) := by
  refine (mask_zero ..).ge.trans ?_
  have criterion := le_deg (P := P) (mask r F G 0) (mask r F G x)
  -- Expose projections before supplying identity equivalence (replay performance).
  dsimp only at criterion
  refine criterion (.refl _) (fun _ _ _ h => h) (fun _ => rfl)
    (fun p => ((↑(∑ q, p.1.1 q) : ℝ) + ↑(∑ q, p.1.2 q)) - p.2)
    ?_ ?_ ?_ ?_
  · simp_rw [Nat.cast_sum]
    exact Layout.IsScore.sub (.add
      (.sum (fun p _ => Layout.At.isScore (s:=p.val.site)
        (fun _ _ h => congrArg _ (h.1.1 p rfl))))
      (.sum (fun p _ => Layout.At.isScore (s:=p.val.site)
        (fun _ _ h => congrArg _ (h.1.2 p rfl)))))
      (Layout.At.isScore (s:=r.site) (fun _ _ h => congrArg _ (h.2 rfl)))
  · rintro ⟨⟨f,g⟩,e⟩ h
    simp only [id_eq, Finset.prod_pow_eq_pow_sum]
    rw [map_zero, zero_add, ← pow_add, coeff_X_pow, ite_eq_right]
    intro eq; exact h (by rw [eq,Nat.cast_add,sub_self])
  · rintro ⟨⟨f,g⟩,e⟩ h
    have h' : ∑ i, f i + ∑ i, g i < e := by exact_mod_cast sub_neg.mp h
    simp only [Equiv.refl_apply, id_eq, Finset.prod_pow_eq_pow_sum]
    rw [coeff_X_pow_mul',ite_eq_left (by omega),add_comm (C x),
      coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]

  · rintro ⟨⟨f,g⟩,e⟩ h
    have h' : ∑ i, f i + ∑ i, g i = e := by exact_mod_cast sub_eq_zero.mp h
    subst e
    simp only [Equiv.refl_apply, id_eq, Finset.prod_pow_eq_pow_sum]
    rw [coeff_X_pow_mul',coeff_X_pow_mul',
      ite_eq_left (Nat.le_add_right ..),ite_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left,
      add_comm (C x),coeff_X_add_C_pow]
    simp

/-- Universal increment. Supply a bundle including the row tap; acquiring
new taps costs at most the model increment. -/
lemma universal (R : Reader S K A) (z : A) :
    bill P R (bundle G z) + model P r F ≤
      bill P R (bundle (insert r F) z) + model P r (F∪G) := by
  have h := ((mask_low P r F G z).trans (mask_le_left ..)).test R
  rwa [(model_scalar ..).right,(model_scalar ..).right] at h

/-- Cost of mask lower bound. -/
lemma mask_bill_ge (R : Reader S K A) (z : A) :
    bill P R (pure 1) + model P r (F∪G) ≤ bill P R (mask r F G z) := by
  rw [← (model_scalar ..).bill]
  exact (mask_high ..).test _

/-- Free split relative to paid supplies. -/
lemma mask_bill_free (R : Reader S K A) (x y : A) :
    bill P R (mask r F G (x+y)) ≤
      bill P R ((bundle (insert r F) x).prod (bundle G y)) + model P r (F∪G) := by
  rw [← (model_scalar ..).right]
  refine ((mask_add_left ..).trans (Le.trans ?_ (prod_assoc ..).ge)).test R
  apply Le.prod_right
  simpa only [zero_add] using (mask_add_right P r F G 0 y).trans
    ((prod_comm ..).le.trans ((mask_zero ..).le.prod_right _))

lemma row_bundle_fold (D : Device S A[X]) :
    Same P (((bundle (insert r F) Polynomial.X).prod D).row r)
      (((bundle F Polynomial.X).prod D).row r) := by
  rw [← Finset.union_singleton]
  let Y : A[X] := Polynomial.X
  refine (((bundle_union P F _ Y).trans
    ((Same.refl _).prod (bundle_singleton ..))).prod (.refl D)).row r |>.trans ?_
  refine (Same.row ?_ _).trans (row_tap ..)
  exact (prod_assoc ..).trans (((Same.refl _).prod (prod_comm ..)).trans (prod_assoc ..).symm)

/-- Split bill, relative to old supplies on H. -/
lemma mask_bill_le (R : Reader S K A) (z : A) (s : Pair S) (H : Finset (Pair S))
    (h : ∀ p ∈ insert s H, ∃ q ∈ insert r F, Pair.Fits p q) :
    bill P R (mask r F G z) + model P s H ≤
      bill P R (bundle (insert s H) z) + model P r F + model P s (H∪G) := by
  let Y : A[X] := Polynomial.X
  let R' := rowRead R r
  have u := universal P s H G (extend R' (bundle (insert r F) Y)) (C z + Y)
  rw [← bill_prod,← bill_prod] at u
  unfold R' at u
  rw [← bill_row,← bill_row,(row_bundle_fold ..).test] at u
  refine u.trans (add_le_add ?_ le_rfl)
  rw [← (model_scalar ..).left]
  refine (Le.trans ?_ ((row_bundle_fold P r F _).trans
    (row_inject_right ..)).le).test R
  apply Le.row
  rw [add_comm (C z)]
  refine ((bundle_add ..).prod_right _).trans ((prod_assoc ..).ge.trans ?_)
  exact ((stock_bundle ..).sup (.refl _) (bundle_fit h)).prod (bundle_inject ..).le

end Device
