module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgMotion
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgLiftAction
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgMonomial

/-!
# Stabilizers not seen by normal directions

For the last part of `OrbitSpec`, work with a stabilizer that's "blind":
related lines always have the same derivatives mod W. This property
transports under the group actions. Using diagonalizability and equation
changes we normalize so that variables and equations are eigenvectors.
-/

@[expose] public section
noncomputable section

open scoped Matrix
open MvPolynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Blind

variable {P : Format}

abbrev liftBase (A : IVHS.Param) : GL P.J ℂ →* GL P.J A.R :=
  Matrix.GeneralLinearGroup.map (algebraMap ℂ A.R)

structure Condition (g : GL P.J ℂ) (f : Eqns P ℂ) : Prop where
  good : f.Good
  stab : f.Lift f g
  blind (d e : Eqns P ℂ) :
    (∀ A, (f.line d A).Lift (f.line e A) (liftBase A g)) → d - e ∈ f.W

variable {g : GL P.J ℂ} {f : Eqns P ℂ}

private theorem transport (h : Condition g f)
    (T : Eqns P ℂ →ₗ[ℂ] Eqns P ℂ) (hs : Function.Surjective T)
    (hw : ∀ d ∈ f.W, T d ∈ (T f).W)
    (B : GL P.J ℂ) (ht : (T f).Lift f B)
    (hl : ∀ d A, ((T f).line (T d) A).Lift (f.line d A) (liftBase A B)) :
    Condition (B⁻¹ * g * B) (T f) where
  good := ht.good_iff.mpr h.good
  stab := ht.trans (h.stab.trans ht.symm)
  blind d e a := by
    obtain ⟨d,rfl⟩ := hs d
    obtain ⟨e,rfl⟩ := hs e
    rw [← map_sub]
    apply hw
    apply h.blind
    intro A
    have := ((hl d A).symm.trans (a A)).trans (hl e A)
    rwa [map_mul, map_mul, map_inv, mul_inv_cancel_right, mul_inv_cancel_left] at this

theorem mix_line (f d : Eqns P ℂ) (A) {C : mixers P ℂ} (hC : IsUnit C) :
    ((mix C f).line (mix C d) A).Lift (f.line d A) 1 := by
  simp only [Eqns.line, map_mix]
  rw [← map_smul, ← map_add]
  exact Eqns.lift_mix _ (hC.map _)


private theorem Condition.mixer (h : Condition g f) {C : mixers P ℂ} (hC : IsUnit C) :
    Condition g (mix C f) := by
  have hs : Function.Surjective (mix C) := by
    obtain ⟨U,rfl⟩ := hC
    intro a
    exact ⟨mix U⁻¹.val a, by simpa only [inv_inv] using cancel_mix a U⁻¹⟩
  simpa using transport h (mix C) hs (fun _ => Eqns.mix_mem_W hC)
    1 (f.lift_mix hC) (fun d A => by rw [map_one]; exact mix_line _ _ _ hC)

theorem cv_line (f d : Eqns P ℂ) (A) (B : GL P.J ℂ) :
    ((changeVar P B.val f).line (changeVar P B.val d) A).Lift (f.line d A) (liftBase A B) := by
  simp only [Eqns.line, map_changeVar]
  rw [← map_smul, ← map_add]
  exact Eqns.lift_changeVar _ (liftBase A B)

private theorem Condition.cv (h : Condition g f) (B : GL P.J ℂ) :
    Condition (B⁻¹ * g * B) (changeVar P B.val f) :=
  transport h _ (fun a => ⟨changeVar P B⁻¹.val a, by
    simpa only [inv_inv] using cancel_changeVar a B⁻¹⟩)
    (fun _ => changeVar_mem_W f B)
    _ (f.lift_changeVar _) (fun d A => cv_line _ _ _ _)

section Weight

variable {J : Type} (w : J → ℂˣ)

def wt (s : Multiset J) := (s.map w).prod


@[simp] theorem wt_zero : wt w 0 = 1 := by simp [wt]
@[simp] theorem wt_cons (j s) : wt w (j ::ₘ s) = w j * wt w s := by simp [wt]
@[simp] theorem wt_add (s t) : wt w (s + t) = wt w s * wt w t := by simp [wt]

variable [Fintype J] [DecidableEq J]

abbrev diag : Matrix J J ℂ := Matrix.diagonal fun j => (w j).val

theorem sub_diag_X (j : J) : subVar (diag w) (X j) = (w j).val • X j := by
  unfold diag
  rw [subVar_X, mulX_apply, Finset.sum_eq_single j, Matrix.diagonal_apply_eq,
    smul_eq_C_mul]
  · intro k _ hk
    rw [Matrix.diagonal_apply_ne _ hk.symm, map_zero, zero_mul]
  · simp

theorem coeff_diag (p : MvPolynomial J ℂ) (m) :
    (subVar (diag w) p).coeff m = (wt w m.toMultiset).val * p.coeff m := by
  induction p using induction_on generalizing m with
  | C a =>
    rw [subVar_C, coeff_C]
    split
    · subst m; simp
    · simp
  | add p q ih jh =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, ih, jh, mul_add]
  | mul_X p j ih =>
    rw [map_mul, sub_diag_X, mul_smul_comm, coeff_smul, coeff_mul_X', coeff_mul_X']
    split
    · rename_i h
      obtain ⟨n,rfl⟩ := exists_add_of_le (show Finsupp.single j 1 ≤ m from
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)))
      rw [add_tsub_cancel_left, ih, map_add, Finsupp.toMultiset_single, one_smul,
        Multiset.singleton_add, wt_cons, Units.val_mul, mul_assoc, smul_eq_mul]
    · simp


end Weight

private theorem Condition.update (h : Condition g f) (A : mixers P ℂ) (i)
    (ha : A.val i i ≠ 0) :
    ∃ e : Eqns P ℂ, Condition g e ∧ e i = mix A f i ∧ ∀ j, j ≠ i → e j = f j := by
  let B : mixers P ℂ := ⟨Matrix.updateRow 1 i (A.val i), fun j k => by
    by_cases hj : j = i
    · subst j; rw [Matrix.updateRow_self]; exact A.property i k
    · rw [Matrix.updateRow_ne hj]; exact (1 : mixers P ℂ).property j k⟩
  have hu : IsUnit B := by
    have t := Matrix.det_updateRow_sum 1 i (A.val i)
    rw [Matrix.det_one, smul_eq_mul, mul_one] at t
    have s : (∑ k, A.val i k • (1 : Matrix P.I P.I (MvPolynomial P.J ℂ)) k) = A.val i := by
      funext j
      simp [Finset.sum_apply, Matrix.one_apply]
    rw [s] at t
    exact unit_mix (t ▸ ha)
  refine ⟨_, h.mixer hu, ?_, fun j hj => ?_⟩
  · rw [mix_apply, mix_apply, show B.val i = A.val i from Matrix.updateRow_self]
  · rw [mix_apply, show B.val j = (1 : mixers P ℂ).val j from Matrix.updateRow_ne hj,
      ← mix_apply, mix_one]


variable {w : P.J → ℂˣ}

private def size (f : Eqns P ℂ) := ∑ i, (f i).support.card

/-- With minimal support every weight occurring in equation i equals
the (i,i)-entry of the mixing matrix expressing stability. -/
private theorem weight_eq (h : Condition g f)
    (hmin : ∀ e, Condition g e → size f ≤ size e)
    {A : mixers P ℂ} (ha : mix A f = changeVar P (diag w) f)
    (i) (m) (hm : (f i).coeff m ≠ 0) :
    C (wt w m.toMultiset).val = A.val i i := by
  by_contra ne
  let z := (wt w m.toMultiset).val
  let B := A - z • (1 : mixers P ℂ)
  have hb : B.val i i ≠ 0 := by
    change A.val i i - z • (1 : Matrix P.I P.I (MvPolynomial P.J ℂ)) i i ≠ 0
    rw [Matrix.one_apply_eq, smul_eq_C_mul, mul_one]
    exact sub_ne_zero.mpr (Ne.symm ne)
  obtain ⟨e,he,hei,hej⟩ := h.update B i hb
  unfold B at hei
  rw [map_sub, LinearMap.sub_apply, ha, map_smul, LinearMap.smul_apply, mix_one,
    Eqns.sub_apply, Eqns.smul_apply, changeVar_apply] at hei
  have hsub : (e i).support ⊂ (f i).support := by
    constructor
    · intro n hn
      rw [mem_support_iff] at hn ⊢
      intro hh
      exact hn (by rw [hei, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_diag, coeff_smul, hh, mul_zero, smul_zero, sub_zero])
    · intro hle
      have := mem_support_iff.mp (hle (mem_support_iff.mpr hm))
      rw [hei, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_diag, coeff_smul, smul_eq_mul] at this
      exact this (sub_self _)
  apply not_lt_of_ge (hmin e he)
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, Finset.card_lt_card hsub⟩
  by_cases hj : j = i
  · subst j; exact Finset.card_le_card hsub.1
  · rw [hej _ hj]

structure Normal (P : Format) where
  w : P.J → ℂˣ
  diff : ∃ j k, w j ≠ w k
  g : GL P.J ℂ
  dg : g.val = diag w
  f : Eqns P ℂ
  cond : Condition g f
  coh : f.Cohom
  u : P.I → ℂˣ
  pure (i) (m) : (f i).coeff m ≠ 0 → wt w m.toMultiset = u i


section
variable [CICohom]

private theorem normalize_eqns (hm : 0 < P.m) (h : Condition g f)
    (dg : g.val = diag w) (diff : ∃ j k, w j ≠ w k) : Nonempty (Normal P) := by
  obtain ⟨e,he,hmin⟩ := (measure (size (P := P))).wf.has_min {e | Condition g e} ⟨f,h⟩
  change Condition g e at he
  have coh := CICohom.cohom hm he.good
  obtain ⟨A,ha⟩ := exists_mix e (changeVar P g.val e) (he.stab.membership coh)
  rw [dg] at ha
  have t (i) := weight_eq he (fun p hp => le_of_not_gt (hmin p hp)) ha i
  have ex (i) : ∃ a, ∀ m, (e i).coeff m ≠ 0 → wt w m.toMultiset = a := by
    by_cases h' : ∃ m, (e i).coeff m ≠ 0
    · obtain ⟨n,hn⟩ := h'
      exact ⟨wt w n.toMultiset, fun m hn' =>
        Units.ext (C_injective _ _ ((t i m hn').trans (t i n hn).symm))⟩
    · exact ⟨1,fun m hn => (h' ⟨m,hn⟩).elim⟩
  choose u huu using ex
  exact ⟨⟨w,diff,g,dg,e,he,coh,u,huu⟩⟩

theorem normalize (hm : 0 < P.m) (h : Condition g f) (hl : f.LieScalar)
    (hne : ¬ ∃ a : ℂˣ, g.val = a.val • (1 : Matrix P.J P.J ℂ)) :
    Nonempty (Normal P) := by
  obtain ⟨B,d,ed⟩ := f.diagonalizable (CICohom.cohom hm h.good) hl h.stab
  have hu : IsUnit (Matrix.diagonal d) := by rw [← ed]; exact Units.isUnit _
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff] at hu
  let w' (j) := (hu j).unit
  refine normalize_eqns (w := w') hm (h.cv B) ed ?_
  by_contra! h'
  apply hne
  let c := w' 0
  have de : d = c.val • (fun _ => 1 : P.J → ℂ) := by
    funext j
    change (w' j).val = c.val * 1
    rw [h' j 0, mul_one]
  rw [de, Matrix.diagonal_smul, Matrix.diagonal_one] at ed
  refine ⟨c,?_⟩
  calc
    g.val = (B * (B⁻¹ * g * B) * B⁻¹).val := by rw [← mul_assoc B, mul_inv_cancel_left, mul_inv_cancel_right]
    _ = _ := by rw [Units.val_mul, Units.val_mul, ed, mul_smul_comm, mul_one, smul_mul_assoc, Units.mul_inv]

end


/-- Zero-extension of coordinate vectors. -/
def spread {I : Type} (s : I → Prop) [DecidablePred s] :
    ({i // s i} → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun a i := if h : s i then a ⟨i,h⟩ else 0
  map_add' _ _ := by funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' _ _ := by funext i; simp only [Pi.smul_apply]; split <;> simp

namespace Normal

variable (N : Normal P)

def rescale : mixers P ℂ :=
  ⟨Matrix.diagonal (fun i => C (N.u i)⁻¹.val), fun i j => by
    by_cases h : i = j
    · subst j; rw [Matrix.diagonal_apply_eq]; exact HMap.const _
    · rw [Matrix.diagonal_apply_ne _ h]; exact HMap.zero⟩

theorem unit_rescale : IsUnit N.rescale := by
  apply unit_mix
  unfold rescale
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (map_ne_zero_iff _ (C_injective _ _)).mpr
    (Units.ne_zero _)

theorem mix_rescale (δ) (i) :
    mix N.rescale δ i = (N.u i)⁻¹.val • δ i := by
  rw [mix_apply, show N.rescale.val = Matrix.diagonal _ from rfl, Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq, smul_eq_C_mul]
  · intro j _ h
    rw [Matrix.diagonal_apply_ne _ h.symm, zero_mul]
  · simp

def op : Eqns P ℂ →ₗ[ℂ] Eqns P ℂ :=
  (mix N.rescale).comp (changeVar P N.g.val)

theorem op_f : N.op N.f = N.f := by
  ext i m
  rw [op, LinearMap.comp_apply, mix_rescale, changeVar_apply, N.dg,
    coeff_smul, coeff_diag, smul_eq_mul]
  by_cases h : (N.f i).coeff m = 0
  · rw [h, mul_zero, mul_zero]
  · rw [N.pure i m h, ← mul_assoc, Units.inv_mul, one_mul]

def jump := N.op - LinearMap.id

theorem jump_mem (δ) : N.jump δ ∈ N.f.W := by
  refine N.cond.blind _ _ (fun A => ?_)
  have t := (mix_line _ _ _ N.unit_rescale).trans (cv_line N.f δ A N.g)
  rw [mul_one] at t
  change ((N.op N.f).line (N.op δ) _).Lift _ _ at t
  rwa [N.op_f] at t

/-- Square of the jump operator, taken modulo ideal. -/
def test := N.f.bad.mkQ.comp (N.jump.comp N.jump)

abbrev Off := {p : P.J × P.J // N.w p.1 ≠ N.w p.2}

private def toMat : (N.Off → ℂ) →ₗ[ℂ] Matrix P.J P.J ℂ where
  toFun x := .of (fun i j => spread _ x (i,j))
  map_add' x y := Matrix.ext fun i j => congrFun (map_add (spread _) x y) (i,j)
  map_smul' c x := Matrix.ext fun i j => congrFun (map_smul (spread _) c x) (i,j)


private theorem mat_exists {B C : Matrix P.J P.J ℂ} (e : N.g.val * C = B * N.g.val) :
    ∃ x, N.toMat x = C - B := by
  refine ⟨fun p => (C - B) p.val.1 p.val.2, Matrix.ext fun i j => ?_⟩
  change (if _ : N.w i ≠ N.w j then (C - B) i j else 0) = _
  split
  · rfl
  rename_i h
  rw [N.dg] at e
  have t := congrArg (fun A : Matrix _ _ _ => A i j) e
  unfold diag at t
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (B i j), not_not.mp h] at t
  rw [Matrix.sub_apply, mul_left_cancel₀ (Units.ne_zero _) t, sub_self]

private theorem rank_arg :
    N.test.range ≤ (N.f.bad.mkQ.comp (N.f.jacAct.comp N.toMat)).range := by
  rintro _ ⟨δ,rfl⟩
  obtain ⟨B,hB⟩ := (N.f.mem_W_iff _).mp (N.jump_mem δ)
  let C := N.g⁻¹.val * (B * N.g.val)
  have hC : N.f.Witness (N.op (N.jump δ)) C :=
    Eq.mp (congrArg (fun f' : Eqns P ℂ => f'.Witness (N.op (N.jump δ)) C) N.op_f)
      ((hB.transport N.g).mix N.unit_rescale)
  have e : N.g.val * C = B * N.g.val := by unfold C; rw [← mul_assoc, Units.mul_inv, one_mul]
  obtain ⟨x,hx⟩ := N.mat_exists e
  refine ⟨x,?_⟩
  have eb : N.f.bad.mkQ (N.jump δ) = N.f.bad.mkQ (N.f.jacAct B) :=
    (Submodule.Quotient.eq _).mpr hB
  have ec : N.f.bad.mkQ (N.op (N.jump δ)) = N.f.bad.mkQ (N.f.jacAct C) :=
    (Submodule.Quotient.eq _).mpr hC
  change N.f.bad.mkQ (N.f.jacAct (N.toMat x)) =
    N.f.bad.mkQ (N.op (N.jump δ) - N.jump δ)
  rw [hx, map_sub, map_sub, map_sub, ec, eb]

theorem test_bound : Module.finrank ℂ N.test.range ≤ Fintype.card N.Off :=
  (Submodule.finrank_mono N.rank_arg).trans
    ((LinearMap.finrank_range_le _).trans (Module.finrank_pi _).le)


/-! ### Prefixing

Test a selection of coefficient directions. In each equation slot choose
a fixed monomial ("prefix"), so that all remaining slots degrees are equal
to some d. Thus we look at tuples of degree-d forms and can control losses
to the ideal: after cancelling prefixes, the only relations come from
the equations of degree d themselves. We need the more precise statement
by weights.
-/

def letter (s : Multiset P.J) : MvPolynomial P.J ℂ :=
  (s.map X).prod

@[simp] theorem letter_zero : letter (P := P) 0 = 1 := by simp [letter]
@[simp] theorem letter_cons (j : P.J) (s) : letter (j ::ₘ s) = X j * letter s := by
  simp [letter]

theorem homogeneous_letter (s : Multiset P.J) :
    (letter s).IsHomogeneous s.card := by
  induction s using Multiset.induction with
  | empty => rw [letter_zero]; exact isHomogeneous_one _ _
  | cons j s ih =>
    rw [letter_cons, Multiset.card_cons, add_comm]
    exact (isHomogeneous_X _ _).mul ih

private theorem diag_letter (s) :
    subVar (diag N.w) (letter s) = (wt N.w s).val • letter s := by
  induction s using Multiset.induction with
  | empty => simp
  | cons j s ih =>
    rw [letter_cons, wt_cons, map_mul, sub_diag_X, ih,
      smul_mul_assoc, mul_smul_comm, smul_smul, Units.val_mul]

/-- Cancellation property needed for testing directions with a common prefix. -/
def Cancel : Prop :=
  ∀ s (p : MvPolynomial P.J ℂ) d, p.IsHomogeneous d →
    letter s * p ∈ N.f.ideal → p ∈ N.f.ideal

variable (d : ℕ) (r : P.I → Multiset P.J)

def target (i) := N.u i / wt N.w (r i)

abbrev InIdx :=
  {x : P.I × Sym P.J d // wt N.w x.2.val ≠ N.target r x.1}

abbrev LossIdx :=
  {x : P.I × P.I // P.d x.2 = d ∧ N.u x.2 ≠ N.target r x.1}

private def step (i) (p) :=
  (N.target r i)⁻¹.val • subVar (diag N.w) p - p

private theorem jump_letter {δ i p} (e : δ.polys i = letter (r i) * p) :
    N.jump δ i = letter (r i) * N.step r i p := by
  change (mix N.rescale (changeVar P N.g.val δ) - δ) i = _
  rw [Eqns.sub_apply, mix_rescale, changeVar_apply, N.dg, e, map_mul, diag_letter]
  rw [smul_mul_assoc, smul_smul, step, mul_sub, mul_smul_comm, target, div_eq_mul_inv,
    mul_inv, inv_inv, Units.val_mul]

private theorem step_homog {p : MvPolynomial P.J ℂ} (hp : p.IsHomogeneous d) (i) :
    (N.step r i p).IsHomogeneous d :=
  (homogeneousSubmodule P.J ℂ d).sub_mem
    ((homogeneousSubmodule P.J ℂ d).smul_mem _ (homog_subVar _ hp)) hp

private def factor (i m) :=
  (N.target r i)⁻¹.val * (wt N.w m).val - 1

private theorem factor_ne {i m} (h : wt N.w m ≠ N.target r i) :
    N.factor r i m ≠ 0 := by
  rw [factor, sub_ne_zero]
  intro e
  exact h (Units.ext (mul_left_cancel₀ (Units.ne_zero _) (e.trans (Units.inv_mul _).symm)))

private theorem coeff_step (i) (p) (m : Sym P.J d) :
    (N.step r i p).coeff (monoIndex m) =
      N.factor r i m.val * p.coeff (monoIndex m) := by
  rw [step, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_smul, smul_eq_mul, coeff_diag, toMultiset_monoIndex,
    factor, sub_mul, one_mul, mul_assoc]

private abbrev Input := N.InIdx d r → ℂ

private def suffix (i : P.I) :
    N.Input d r →ₗ[ℂ] homogeneousSubmodule P.J ℂ d :=
  (monoCoeff ..).symm.toLinearMap.comp (LinearMap.pi fun m =>
    (LinearMap.proj (i,m)).comp (spread _))

private theorem coeff_suffix (x) (i m) (h : wt N.w m.val ≠ N.target r i) :
    (N.suffix d r i x).val.coeff (monoIndex m) = x ⟨(i,m),h⟩ := by
  rw [← monoCoeff_apply]
  simp [suffix]
  exact dite_eq_left h

variable (hlen : ∀ i, (r i).card + d = P.d i)

private def fill (hlen : ∀ i, (r i).card + d = P.d i) :
    N.Input d r →ₗ[ℂ] Eqns P ℂ where
  toFun x := ⟨fun i => letter (r i) * (N.suffix d r i x).val, fun i => by
    rw [← hlen i]
    exact (homogeneous_letter _).mul (N.suffix d r i x).property⟩
  map_add' _ _ := Eqns.ext (fun i => by simp [mul_add])
  map_smul' _ _ := Eqns.ext (fun i => by simp)

private def recover : (N.LossIdx d r → ℂ) →ₗ[ℂ] N.Input d r where
  toFun a x := (N.factor r x.val.1 x.val.2.val ^ 2)⁻¹ *
    ∑ j, spread _ a (x.val.1, j) * (N.f j).coeff (monoIndex x.val.2)
  map_add' a b := by
    funext x
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' z a := by
    funext x
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      ← Finset.mul_sum]
    rw [mul_left_comm]


private theorem ker_le (hc : N.Cancel) :
    (N.test.comp (N.fill d r hlen)).ker ≤ (N.recover d r).range := by
  intro x hx
  let δ := N.fill d r hlen x
  have hx' : N.jump (N.jump δ) ∈ N.f.bad := by
    rw [← N.f.bad.ker_mkQ]
    exact hx
  let p i := N.step r i (N.step r i (N.suffix d r i x).val)
  have hp (i) : (p i).IsHomogeneous d :=
    N.step_homog _ _ (N.step_homog _ _ (N.suffix d r i x).property _) _
  have mem (i) : p i ∈ N.f.ideal := by
    apply hc (r i) _ _ (hp i)
    have t : N.jump (N.jump δ) i = letter (r i) * p i :=
      N.jump_letter r (N.jump_letter r rfl)
    rw [← t]
    exact hx' i
  have low (i) : d ≤ P.d i := by rw [← hlen i]; exact Nat.le_add_left ..
  choose a ha e using fun i => N.f.exists_row_low (hp i) (mem i) low
  let b (k : N.LossIdx d r) := a k.val.1 k.val.2
  refine ⟨b, funext ?_⟩
  rintro ⟨⟨i,m⟩, h⟩
  change (N.factor r i m.val ^ 2)⁻¹ *
    ∑ j, spread _ b (i,j) * (N.f j).coeff (monoIndex m) = _
  apply (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (N.factor_ne _ h))).mpr

  refine Eq.trans (b := (p i).coeff (monoIndex m)) ?_ ?_
  · rw [e, coeff_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff_smul, smul_eq_mul]
    by_cases hz : (N.f j).coeff (monoIndex m) = 0
    · rw [hz, mul_zero, mul_zero]
    congr 1
    have wj := N.pure _ _ hz
    rw [toMultiset_monoIndex] at wj
    change (if _ : P.d j = d ∧ N.u j ≠ N.target r i then a i j else 0) = a i j
    split
    · rfl
    rename_i hf
    exact (ha i j (fun he => hf ⟨he.symm, wj ▸ h⟩)).symm
  · unfold p
    rw [coeff_step, coeff_step, coeff_suffix _ _ _ _ _ _ h, pow_two, mul_assoc]

include hlen in
theorem bound (hc : N.Cancel) :
    Fintype.card (N.InIdx d r) ≤ Fintype.card N.Off + Fintype.card (N.LossIdx d r) := by
  rw [← Module.finrank_pi ℂ, ← (N.test.comp (N.fill d r hlen)).finrank_range_add_finrank_ker]
  exact Nat.add_le_add
    ((Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans N.test_bound)
    ((Submodule.finrank_mono (N.ker_le _ _ _ hc)).trans
      ((LinearMap.finrank_range_le _).trans (Module.finrank_pi _).le))

end Normal
end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Blind
