module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Basic.Real.Basic

/-!
# Horizontal and vertical variables

For computing mixed fee moments. `Upright.induction` is homogeneous
polynomial division in a form suited to proving identities at fixed
degree (top intersection degree). It will serve both for powers in
the center-normal direction and for the additional weighted-projective
variable.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment

open MvPolynomial

variable {ι : Type}

@[expose] section

abbrev Leaf (ι : Type) := MvPolynomial ι ℝ
abbrev Plane (ι : Type) := MvPolynomial (Option ι) ℝ

def hor (i : ι) : Plane ι := X (some i)
def ver : Plane ι := X none
def place : Leaf ι →ₐ[ℝ] Plane ι := rename some
def readout {S : Type*} [CommSemiring S] [Algebra ℝ S] (x : ι → S) (y : S) :
    Plane ι →ₐ[ℝ] S :=
  aeval <| fun
    | some i => x i
    | none => y

@[simp] lemma place_X (i : ι) : place (X i) = hor i :=
  rename_X _ _

lemma homogeneous_hor (i : ι) : (hor i).IsHomogeneous 1 :=
  isHomogeneous_X _ _
lemma homogeneous_ver : (ver : Plane ι).IsHomogeneous 1 :=
  isHomogeneous_X _ _

lemma homogeneous_place {n : ℕ} {p : Leaf ι} (h : p.IsHomogeneous n) :
    (place p).IsHomogeneous n := by
  rw [← one_mul n]
  have eq : place = aeval (hor : ι → _) := by ext; simp
  rw [eq]
  exact h.aeval hor (fun _ => homogeneous_hor _)

section
variable {S : Type*} [CommSemiring S] [Algebra ℝ S] (x : ι → S) (y : S)

@[simp] lemma readout_hor (i : ι) : readout x y (hor i) = x i := by
  simp [readout, hor]

@[simp] lemma readout_ver : readout x y ver = y := by
  simp [readout, ver]

@[simp] lemma readout_place (p) : readout x y (place p) = aeval x p := by
  have h : (readout x y).comp place = aeval x := by
    ext
    simp
  exact DFunLike.congr_fun h p

end

/-- Homogeneous with monic leading vertical term. -/
structure Upright (n : ℕ) (p : Plane ι) : Prop where
  homogeneous : p.IsHomogeneous n
  apex : readout 0 ver p = (ver : Plane ι) ^ n

lemma upright_ver : Upright 1 (ver : Plane ι) :=
  ⟨homogeneous_ver, by simp⟩
lemma Upright.mul {m n} {p q : Plane ι} (hp : Upright m p) (hq : Upright n q) :
    Upright (m + n) (p * q) :=
  ⟨hp.homogeneous.mul hq.homogeneous, by rw [map_mul, hp.apex, hq.apex, pow_add]⟩

open scoped Pointwise in
@[elab_as_elim]
lemma list_induction {σ R : Type*} [CommSemiring R] {n : ℕ}
    {P : MvPolynomial σ R → Prop} {p} (hp : IsHomogeneous p n)
    (zero : P 0)
    (add : ∀ x y, IsHomogeneous x n → IsHomogeneous y n → P x → P y → P (x + y))
    (smul : ∀ (r : R) x, IsHomogeneous x n → P x → P (r • x))
    (prod : ∀ ls : List σ, ls.length = n → P (ls.map X).prod) : P p := by
  have h : homogeneousSubmodule σ R n =
      Submodule.span R ((Set.range X) ^ n) := by
    rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X, Submodule.span_pow]
  rw [← mem_homogeneousSubmodule, h] at hp
  refine Submodule.span_induction (p := fun x _ => P x) ?_ zero
    (fun x y hx hy => add x y (by rwa [← h] at hx) (by rwa [← h] at hy))
    (fun r x hx => smul r x (by rwa [← h] at hx)) hp
  rintro x hx
  obtain ⟨f, rfl⟩ := Set.mem_pow.mp hx
  choose g hg using fun i => (f i).property
  simpa [Function.comp_def, hg] using prod (List.ofFn g) (by simp)

@[elab_as_elim]
lemma band_induction {n : ℕ} {P : Plane ι → Prop} {p} (hp : IsHomogeneous p n)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (r : ℝ) x, P x → P (r • x))
    (prod : ∀ j (ls : List ι), j + ls.length = n → P (ver ^ j * (ls.map hor).prod)) : P p := by
  have sort (ls : List (Option ι)) : ∃ (j : ℕ) (hs : List ι), j + hs.length = ls.length ∧
      (ls.map X).prod = ver ^ j * (hs.map hor).prod := by
    induction ls with
    | nil => exact ⟨0, [], by simp⟩
    | cons i ls ih =>
      obtain ⟨j, hs, h, e⟩ := ih
      cases i with
      | none =>
        refine ⟨j + 1, hs, by simp only [List.length_cons]; omega, ?_⟩
        rw [List.map_cons, List.prod_cons, e, pow_succ', mul_assoc]
        rfl
      | some i =>
        refine ⟨j, i :: hs, by simp only [List.length_cons]; omega, ?_⟩
        rw [List.map_cons, List.prod_cons, e, mul_left_comm]
        rfl
  refine list_induction hp zero (fun x y _ _ => add x y) (fun r x _ => smul r x) ?_
  intro ls h
  obtain ⟨j, hs, len, e⟩ := sort ls
  rw [e]
  exact prod _ _ (len.trans h)

/-- The non-leading part is spanned by bands at lower vertical powers. -/
lemma Upright.tail {m} {q : Plane ι} (hq : Upright m q)
    (P : Plane ι → Prop)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (r : ℝ) x, P x → P (r • x))
    (prod : ∀ j (ls : List ι), j < m → j + ls.length = m → P (ver ^ j * (ls.map hor).prod)) :
    P (q - ver ^ m) := by
  rw [← hq.apex]
  have h := hq.homogeneous
  clear hq
  refine band_induction h ?_ ?_ ?_ ?_
  · simpa using zero
  · intro x y hx hy
    rw [map_add, add_sub_add_comm]
    exact add _ _ hx hy
  · intro r x hx
    rw [map_smul, ← smul_sub]
    exact smul _ _ hx
  · intro j ls e
    cases ls with
    | nil => simpa using zero
    | cons i ls =>
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, readout_hor, Pi.zero_apply,
        zero_mul, mul_zero, sub_zero]
      exact prod j (i :: ls) (by simp only [List.length_cons] at e; omega) e

/-- Spanning set of bands below the monic and bands times the monic. -/
@[elab_as_elim]
lemma Upright.induction {m} {q : Plane ι} (hq : Upright m q)
    {n : ℕ} {P : Plane ι → Prop} {p} (hp : IsHomogeneous p n)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (r : ℝ) x, P x → P (r • x))
    (below : ∀ j (ls : List ι), j < m → j + ls.length = n → P (ver ^ j * (ls.map hor).prod))
    (above : ∀ j (ls : List ι), m + j + ls.length = n →
      P (q * (ver ^ j * (ls.map hor).prod))) : P p := by
  refine band_induction hp zero add smul ?_
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro ls e
    rcases lt_or_ge j m with hj|hj
    · exact below j ls hj e
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    let f := ver ^ k * (ls.map hor).prod
    have h : P ((q - ver ^ m) * f) := by
      refine hq.tail (fun s => P (s * f)) (by simpa using zero) ?_ ?_ ?_
      · intro x y hx hy; simpa only [add_mul] using add _ _ hx hy
      · intro r x hx; simpa only [smul_mul_assoc] using smul r _ hx
      · intro j hs hj h
        dsimp [f]
        rw [mul_mul_mul_comm, ← pow_add, ← List.prod_append, ← List.map_append]
        apply ih _ (by omega)
        rw [List.length_append]
        omega
    simpa [pow_add, mul_assoc, sub_mul, f] using add _ _ (above k ls e) (smul (-1) _ h)

@[simp] lemma place_list_X (ls : List ι) :
    place (ls.map X).prod = (ls.map hor).prod := by
  simp [map_list_prod, List.map_map, Function.comp_def]

private lemma opt_mul (x : Leaf ι) (p : Plane ι) :
    optionEquivLeft ℝ ι (p * place x) = x • optionEquivLeft ℝ ι p := by
  have h : (optionEquivLeft ℝ ι).toAlgHom.comp place = Polynomial.CAlgHom := by
    ext
    simp [hor]
  rw [map_mul]
  have e : optionEquivLeft ℝ ι (place x) = Polynomial.C x := DFunLike.congr_fun h x
  rw [e, mul_comm, Polynomial.smul_eq_C_mul]

private lemma opt_ver :
    optionEquivLeft ℝ ι ver = Polynomial.X :=
  optionEquivLeft_X_none ..

end
section Division

open Polynomial hiding X

private lemma Upright.height {m} {q : Plane ι} (hq : Upright m q) :
    (optionEquivLeft ℝ ι q).Monic ∧ (optionEquivLeft ℝ ι q).degree = (m : WithBot ℕ) := by
  have h : (optionEquivLeft ℝ ι (q - ver ^ m)).degree < (m : WithBot ℕ) := by
    refine hq.tail (fun r => (optionEquivLeft ℝ ι r).degree < (m : WithBot ℕ)) ?_ ?_ ?_ ?_
    · simp
    · intro x y hx hy
      rw [map_add]
      exact (degree_add_le ..).trans_lt (max_lt hx hy)
    · intro c x hx
      rw [map_smul]
      exact (degree_smul_le ..).trans_lt hx
    · intro j ls hj _
      rw [← place_list_X, opt_mul, map_pow, opt_ver]
      exact (degree_smul_le ..).trans_lt (by simpa using hj)
  rw [show q = ver ^ m + (q - ver ^ m) by abel, map_add, map_pow, opt_ver]
  refine ⟨(monic_X_pow _).add_of_left (by simpa using h), ?_⟩
  rw [degree_add_eq_left_of_degree_lt (by simpa using h), degree_X_pow]

/-- Horizontal push: reduce modulo `q * ver`, then take the leading
(m-th vertical power) coefficient. -/
def lower (m : ℕ) (q : Plane ι) : Plane ι →ₗ[ℝ] Leaf ι :=
  (((lcoeff _ m).comp (modByMonicHom (optionEquivLeft ℝ ι (q * ver)))).restrictScalars ℝ).comp
    (optionEquivLeft ℝ ι).toLinearMap

lemma lower_place (m : ℕ) (q p : Plane ι) (x : Leaf ι) :
    lower m q (p * place x) = lower m q p * x := by
  simp only [lower, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AlgEquiv.toLinearMap_apply]
  rw [opt_mul, map_smul, map_smul, smul_eq_mul, mul_comm]

variable {m : ℕ} {q : Plane ι}

lemma Upright.lower_ver (hq : Upright m q) {j : ℕ} (hj : j ≤ m) :
    lower m q (ver ^ j) = if m = j then 1 else 0 := by
  change (optionEquivLeft ℝ ι (ver ^ j) %ₘ _ : Polynomial (Leaf ι)).coeff _ = _
  obtain ⟨h, deg⟩ := (hq.mul upright_ver).height
  rw [map_pow, opt_ver, (modByMonic_eq_self_iff h).mpr ?_, Polynomial.coeff_X_pow]
  rw [degree_X_pow, deg]
  exact_mod_cast Nat.lt_succ_of_le hj

lemma Upright.lower_zero (hq : Upright m q) (r : Plane ι) :
    lower m q (q * ver * r) = 0 := by
  change (optionEquivLeft ℝ ι (q * ver * r) %ₘ _).coeff _ = _
  rw [map_mul, (modByMonic_eq_zero_iff_dvd (hq.mul upright_ver).height.left).mpr
    (dvd_mul_right _ _), Polynomial.coeff_zero]

lemma Upright.lower_self (hq : Upright m q) :
    lower m q q = 1 := by
  have h : lower m q (q - ver ^ m) = 0 := by
    refine hq.tail (fun x => lower m q x = 0) (by simp)
      (by intros; simp_all) (by intros; simp_all) ?_
    intro j ls hj _
    rw [← place_list_X, lower_place, hq.lower_ver hj.le, ite_eq_right hj.ne', zero_mul]
  simpa [hq.lower_ver le_rfl, sub_eq_zero] using h

lemma homogeneous_list {σ R : Type*} [CommSemiring R]
    (ls : List (MvPolynomial σ R)) (h : ∀ p ∈ ls, p.IsHomogeneous 1) :
    ls.prod.IsHomogeneous ls.length := by
  induction ls with
  | nil => exact isHomogeneous_one _ _
  | cons p ls ih =>
    rw [List.length_cons, Nat.add_comm]
    exact (h _ (by simp)).mul (ih (fun q hq => h q (by simp [hq])))

lemma homogeneous_list_X {σ R : Type*} [CommSemiring R] (ls : List σ) :
    IsHomogeneous (R := R) (ls.map MvPolynomial.X).prod ls.length := by
  simpa using homogeneous_list (R := R) (ls.map MvPolynomial.X)
    (by simp [isHomogeneous_X])

lemma Upright.lower_small (hq : Upright m q) {n : ℕ} {p} (hp : IsHomogeneous p n) (hn : n < m) :
    lower m q p = 0 := by
  refine band_induction hp (by simp) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
    (fun r x hx => by rw [map_smul, hx, smul_zero]) ?_
  intro j ls e
  have hj : j < m := by omega
  rw [← place_list_X, lower_place, hq.lower_ver hj.le, ite_eq_right hj.ne', zero_mul]

lemma Upright.lower_homogeneous (hq : Upright m q) {n : ℕ} {p} (hp : IsHomogeneous p n) :
    IsHomogeneous (lower m q p) (n - m) := by
  refine (hq.mul upright_ver).induction hp ?_ ?_ ?_ ?_ ?_
  · rw [map_zero]; exact isHomogeneous_zero ..
  · intro x y hx hy; rw [map_add]; exact hx.add hy
  · intro r x hx; rw [map_smul]; exact (homogeneousSubmodule _ _ _).smul_mem r hx
  · intro j ls hj e
    rw [← place_list_X, lower_place, hq.lower_ver (by omega)]
    split
    · rw [one_mul, show n - m = ls.length by omega]
      exact homogeneous_list_X ls
    · rw [zero_mul]
      exact isHomogeneous_zero ..
  · intro j ls _
    rw [hq.lower_zero]
    exact isHomogeneous_zero ..

end Division
end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment
