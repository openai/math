module

public import OAI.NumberTheory.Transcendence.Deep.Hurwitz.Basic
public import OAI.NumberTheory.Transcendence.Deep.Hurwitz.AugDeriv
public import OAI.NumberTheory.Transcendence.Deep.Tray.Basic

/-!
# Hurwitz polynomials over a frame

The coefficientwise d gives a frame structure, with `D` an additional
derivation good for the divided powers and lowering filtration by one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Hurwitz
open Tray

def subgroup (T : Frame) (i : ℕ) : AddSubgroup (Hurwitz T) :=
  coeffsIn fun n => (T.F (i-n)).toAddSubgroup

variable {T : Frame} {i j : ℕ}

lemma subgroup_mul {x y} (hx : x ∈ subgroup T i) (hy : y ∈ subgroup T j) :
    x*y ∈ subgroup T (i+j) :=
  coeffsIn_mul (fun a b _ _ ha hb =>
    T.F_anti (show i+j-(a+b) ≤ (i-a)+(j-b) by omega) (T.F_mul ha hb)) hx hy

lemma subgroup_zero (x : Hurwitz T) : x ∈ subgroup T 0 :=
  fun n => by simp

/-- The filtration counts the degree in the divided power variable. -/
def F (T : Frame) (i : ℕ) : (cdga T).DGIdeal where
  toAddSubgroup := subgroup T i
  mul_mem_left' a _ hx := by simpa using subgroup_mul (subgroup_zero a) hx
  mul_mem_right' a _ hx := subgroup_mul hx (subgroup_zero a)
  sign_mem' hx n := (T.F _).sign_mem (hx n)
  d_mem' hx n := (T.F _).d_mem (hx n)

lemma mem_F {x : Hurwitz T} :
    x ∈ F T i ↔ ∀ n, cf n x ∈ T.F (i-n) := Iff.rfl

@[simp] lemma F_zero : F T 0 = ⊤ :=
  top_unique (fun x _ => subgroup_zero x)

lemma F_anti (h : i ≤ j) : F T j ≤ F T i :=
  fun _ hx n => T.F_anti (Nat.sub_le_sub_right h _) (hx n)

lemma F_mul {x y} (hx : x ∈ F T i) (hy : y ∈ F T j) : x*y ∈ F T (i+j) :=
  subgroup_mul hx hy

lemma term_mem_F {a : T} {n} (h : a ∈ T.F (i-n)) : term n a ∈ F T i :=
  term_mem h

lemma C_mem_F {a : T} (h : a ∈ T.F i) : C a ∈ F T i :=
  term_mem_F h

lemma aug_mem_F {x} (h : x ∈ F T i) : aug x ∈ T.F i := h 0

lemma D_mem_F {x} (h : x ∈ F T i) : D x ∈ F T (i-1) := by
  refine mem_F.mpr fun n => ?_
  rw [cf_D, Nat.sub_sub, add_comm 1 n]
  exact h _

lemma mem_F_iff {x : Hurwitz T} :
    x ∈ F T i ↔ aug x ∈ T.F i ∧ D x ∈ F T (i-1) := by
  refine ⟨fun h => ⟨aug_mem_F h, D_mem_F h⟩, fun h => mem_F.mpr ?_⟩
  rintro (_ | n)
  · exact h.1
  · rw [← cf_D, show i-(n+1) = i-1-n by omega]
    exact h.2 _

lemma prim_mem_F {x} (h : x ∈ F T (i-1)) : prim x ∈ F T i :=
  mem_F_iff.mpr ⟨by simp, by rwa [D_prim]⟩

lemma mem_F_one {x : Hurwitz T} : x ∈ F T 1 ↔ aug x ∈ T.F 1 :=
  mem_F_iff.trans (and_iff_left (subgroup_zero _))

/-! ## PD structure -/

def D0 (A : CDGA) : Derivation ℤ (cdga A).deg0 (cdga A).deg0 :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap {
    toFun := fun x => ⟨D x.val, D_mem_deg x.property⟩
    map_zero' := GA.Piece.ext (map_zero D)
    map_add' := fun _ _ => GA.Piece.ext (map_add D _ _)
  }) (by
    intro x y
    rw [smul_eq_mul, smul_eq_mul, mul_comm y, add_comm]
    exact GA.Piece.ext (D_mul _ _))

def augDeriv (A : CDGA) : AugDeriv (cdga A).deg0 A.deg0 where
  aug := (augHom A).f0
  D := D0 A
  bij := by
    constructor
    · intro x y h
      obtain ⟨h, k⟩ := Prod.mk.inj h
      exact GA.Piece.ext (ext_D (congrArg GA.Piece.val h) (congrArg GA.Piece.val k))
    · rintro ⟨a, x⟩
      refine ⟨⟨C a.val + prim x.val,
        add_mem (term_mem_deg _ a.property) (prim_mem_deg x.property)⟩,
        Prod.ext (GA.Piece.ext ?_) (GA.Piece.ext ?_)⟩
      · exact show aug (C a.val + prim x.val) = a.val by simp
      · exact show D (C a.val + prim x.val) = x.val by simp

lemma J_eq : (F T 1).deg0 = T.J.comap (augDeriv T).aug :=
  Ideal.ext fun _ => mem_F_one

def pd (T : Frame) : DividedPowers (F T 1).deg0 :=
  (augDeriv T).lift T.pd J_eq

lemma aug_dpow (n) (x) :
    aug (pd T n x).val = (T.pd n ((augHom T).f0 x)).val :=
  congrArg GA.Piece.val ((augDeriv T).aug_lift T.pd J_eq n x)

lemma D_dpow (n) (x) :
    D (pd T (n+1) x).val =
      @HMul.hMul (Hurwitz T) (Hurwitz T) (Hurwitz T) inferInstance
        (pd T n x).val (D x.val) :=
  congrArg GA.Piece.val ((augDeriv T).D_lift T.pd J_eq n x)

lemma F_dpow (n) {x} (hi : 1 ≤ i) (hx : x ∈ (F T i).deg0) :
    pd T n x ∈ (F T (i*n)).deg0 := by
  change (pd T n x).val ∈ F T _
  induction n with
  | zero => rw [mul_zero]; exact subgroup_zero _
  | succ n ih =>
    refine mem_F_iff.mpr ⟨?_, ?_⟩
    · rw [aug_dpow]
      exact T.F_dpow _ hi (aug_mem_F hx)
    · rw [D_dpow, Nat.mul_succ, Nat.add_sub_assoc hi]
      exact F_mul ih (D_mem_F hx)

lemma aug_d (x : Hurwitz T) : aug ((cdga T).d x) = T.d (aug x) := rfl

lemma d_dpow (n) {x} (hx : x ∈ (F T 1).deg0) :
    (cdga T).d (pd T (n+1) x).val = (pd T n x).val * (cdga T).d x.val := by
  induction n with
  | zero =>
    rw [(pd T).dpow_zero hx, (pd T).dpow_one hx]
    exact (one_mul _).symm
  | succ n ih =>
    apply ext_D
    · rw [aug_d, aug_dpow, T.d_dpow', map_mul, aug_dpow, aug_d]
      rfl
    · rw [D_d, D_dpow, D_mul, D_dpow, D_d, (cdga T).d_mul, ih,
        (cdga T).sign_deg_zero (pd T (n+1) x).property]
      rw [mul_assoc, mul_assoc, (cdga T).comm_deg_zero (D_mem_deg x.property)]

abbrev frame (T : Frame) : Frame where
  toCDGA := cdga T
  nonneg := nonneg T.nonneg
  F := F T
  F_zero := F_zero
  F_anti := fun _ _ => F_anti
  F_mul := F_mul
  deg_F hx := mem_F.mpr fun n => T.F_anti (Nat.sub_le _ _) (T.deg_F (hx n))
  shadow x := by
    obtain ⟨a, ha⟩ := T.shadow (aug x)
    refine ⟨(cHom T).f0 a, mem_F_one.mpr ?_⟩
    change aug (@HSub.hSub (Hurwitz T) (Hurwitz T) (Hurwitz T) inferInstance x (C a.val)) ∈ _
    rwa [map_sub, aug_C]
  pd := pd T
  F_dpow := fun _ => F_dpow _
  d_dpow := fun n _ => d_dpow n

def augFrame (T : Frame) : (frame T).Hom T where
  toCDGA := augHom T
  map_F := aug_mem_F
  map_dpow _ _ _ := GA.Piece.ext (aug_dpow ..)

def cFrame (T : Frame) : T.Hom (frame T) where
  toCDGA := cHom T
  map_F := C_mem_F
  map_dpow n x hx := by
    apply GA.Piece.ext
    change C (T.pd n x).val = (pd T n ((cHom T).f0 x)).val
    apply ext_D
    · rw [aug_C, aug_dpow,
        show (augHom T).f0 ((cHom T).f0 x) = x from GA.Piece.ext (aug_C _)]
    · rw [D_C]
      cases n with
      | zero =>
        rw [(pd T).dpow_zero (C_mem_F hx)]
        exact D_one.symm
      | succ n =>
        rw [D_dpow, show D ((cHom T).f0 x).val = 0 from D_C _, mul_zero]

/-! ## Generators -/

/-- Divided-power variable. -/
def X (T : Frame) : (frame T).deg0 := ⟨term 1 1, term_mem_deg 1 T.one_mem⟩

lemma X_mem : X T ∈ (frame T).J :=
  term_mem_F (by simp)

lemma aug_X : (augFrame T).f0 (X T) = 0 :=
  GA.Piece.ext (cf_term_ne (by decide) 1)

lemma D_X : D (X T).val = 1 :=
  D_term_succ 0 1

lemma dpow_X (n : ℕ) : ((frame T).pd n (X T)).val = term n 1 := by
  induction n with
  | zero => rw [(frame T).pd.dpow_zero X_mem]; rfl
  | succ n ih =>
    apply ext_D
    · have h := (augFrame T).map_dpow (n+1) X_mem
      rw [aug_X, T.pd.dpow_eval_zero n.succ_ne_zero] at h
      rw [aug_eq (term _ _), cf_term_ne n.succ_ne_zero]
      exact congrArg GA.Piece.val h
    · refine (D_dpow n (X T)).trans ?_
      rw [D_X, mul_one, D_term_succ]
      exact ih

def cf0 (n : ℕ) (x : (frame T).deg0) : T.deg0 := ⟨cf n x.val, x.property n⟩

lemma sum_dpow_X (x : (frame T).deg0) :
    ∑ n ∈ (finsupp x.val).support, (cFrame T).f0 (cf0 n x) * (frame T).pd n (X T) = x := by
  apply GA.Piece.ext
  rw [show GA.Piece.val = ⇑((frame T).incl0) from rfl, map_sum]
  refine (Finset.sum_congr rfl ?_).trans (sum_term x.val)

  intro n _
  change @HMul.hMul (Hurwitz T) (Hurwitz T) (Hurwitz T) inferInstance
    (C (cf n x.val)) ((frame T).pd n (X T)).val = _
  rw [dpow_X, C_mul_term, mul_one]

lemma J_le (I : Ideal (frame T).deg0)
    (hc : ∀ a, a ∈ T.J → (cFrame T).f0 a ∈ I)
    (hx : ∀ n, n ≠ 0 → (frame T).pd n (X T) ∈ I) :
    (frame T).J ≤ I := by
  intro y hy
  rw [← sum_dpow_X y]
  apply sum_mem
  rintro (_ | n) -
  · exact I.mul_mem_right _ (hc _ (aug_mem_F hy))
  · exact I.mul_mem_left _ (hx _ n.succ_ne_zero)

/-! ## Evaluation -/

variable (z : T.J)

def evAdd : Hurwitz T →+ T :=
  liftAdd fun n => DistribSMul.toAddMonoidHom T (T.pd n z)

lemma evAdd_term (n) (a : T) : evAdd z (term n a) = T.pd n z • a :=
  liftAdd_term ..

def eval : GA.Hom (frame T) T where
  f := {
    __ := evAdd z
    map_one' := by
      change evAdd z (term 0 1) = _
      rw [evAdd_term, T.pd.dpow_zero z.property, one_smul]
    map_mul' := by
      change ∀ x y : Hurwitz T, evAdd z (x*y) = evAdd z x * evAdd z y
      intro x y
      induction x using induction with
      | add _ _ h k => rw [add_mul, map_add, h, k, map_add, add_mul]
      | single i a =>
      induction y using induction with
      | add _ _ h k => rw [mul_add, map_add, h, k, map_add, mul_add]
      | single j b =>
        rw [term_mul_term, evAdd_term, evAdd_term, evAdd_term,
          smul_mul_assoc, mul_smul_comm, ← mul_smul, T.pd.mul_dpow z.property,
          mul_smul, Nat.cast_smul_eq_nsmul, smul_comm]
  }
  map_mem {i x} hx := by
    change evAdd z x ∈ T.deg i
    refine induction_mem hx ?_ ?_
    · intro n a ha
      rw [evAdd_term]
      exact T.deg0_smul_mem _ ha
    · rintro _ _ - - h k
      rw [map_add]; exact add_mem h k
  map_sign := by
    change ∀ x : Hurwitz T, evAdd z ((ga T).sign x) = T.sign (evAdd z x)
    intro x
    induction x using induction with
    | add _ _ h k => simp only [map_add, h, k]
    | single =>
      rw [sign_term, evAdd_term, evAdd_term, T.deg0_smul, T.deg0_smul, map_mul, T.sign_deg0]

lemma eval_term (n) (a : T) : (eval z).f (term n a) = T.pd n z • a :=
  evAdd_term ..

lemma eval_C (a : T) : (eval z).f (C a) = a := by
  rw [C_eq, eval_term, T.pd.dpow_zero z.property, one_smul]

lemma eval_cFrame (a : T.deg0) : (eval z).f0 ((cFrame T).f0 a) = a :=
  GA.Piece.ext (eval_C ..)

lemma eval_F {x} (h : x ∈ F T i) : (eval z).f x ∈ T.F i := by
  refine induction_mem h ?_ ?_
  · intro n a ha
    rw [eval_term]
    exact T.F_anti (show i ≤ n+(i-n) by omega) (T.F_mul (T.F_dpow_one n z.property) ha)
  · rintro _ _ - - h k
    rw [map_add]; exact add_mem h k

lemma eval_dpow_X (n : ℕ) :
    (eval z).f0 ((frame T).pd n (X T)) = T.pd n z := by
  apply GA.Piece.ext
  change (eval z).f ((frame T).pd n (X T)).val = _
  rw [dpow_X, eval_term, T.deg0_smul, mul_one]

lemma eval_X : (eval z).f0 (X T) = z := by
  rw [← (frame T).pd.dpow_one X_mem, eval_dpow_X, T.pd.dpow_one z.property]

lemma eval_dpow (n : ℕ) {x} (h : x ∈ (frame T).J) :
    (eval z).f0 ((frame T).pd n x) = T.pd n ((eval z).f0 x) := by
  have k : (frame T).J.map (eval z).f0 ≤ T.J :=
    Ideal.map_le_iff_le_comap.mpr fun _ ha => eval_F z ha
  suffices (frame T).J ≤ (frame T).pd.ideal_from_ringHom T.pd k from (this h).2 n
  apply J_le
  · intro a ha
    exact ⟨(cFrame T).map_F ha, fun _ => by
      rw [← (cFrame T).map_dpow _ ha, eval_cFrame, eval_cFrame]⟩
  · intro m hm
    exact ⟨(frame T).pd.dpow_mem hm X_mem, fun _ => by
      rw [eval_dpow_X, (frame T).pd.dpow_comp hm X_mem, map_mul, map_natCast,
        eval_dpow_X, T.pd.dpow_comp hm z.property]⟩

lemma d_eval (x : Hurwitz T) :
    T.d ((eval z).f x) = (eval z).f ((frame T).d x) + T.d z.val * (eval z).f (D x) := by
  induction x using induction with
  | add _ _ h k => simp only [map_add, h, k, mul_add]; exact add_add_add_comm ..
  | single n a =>
    change _ = (eval z).f ((cdga T).d _) + _
    rw [eval_term, d_term, eval_term]
    cases n with
    | zero =>
      rw [D_term_zero, map_zero, mul_zero, add_zero, T.pd.dpow_zero z.property, one_smul, one_smul]
    | succ n =>
      rw [D_term_succ, eval_term, T.d_smul, T.d_dpow n z.property,
        smul_mul_assoc, mul_smul_comm, add_comm]

end OAI.NumberTheory.Transcendence.Hurwitz
