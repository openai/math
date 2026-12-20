module

public import OAI.NumberTheory.ShaFiniteness.Jets.Read
public import OAI.NumberTheory.ShaFiniteness.Jets.Conjugate

/-! # Expansion in a uniformizer -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Polynomial Jet

@[ext] structure Chart (E : Geo) (P : Pt) where
  t : FF E
  jump : t.Jump P 1

variable {E : Geo} {P Q : Pt} {n : ℕ} {f g : FF E}

namespace Chart

/-- Standard charts, translates of `u`. -/
def std (E : Geo) (P) : Chart E P := ⟨_, jump_param E P⟩

@[simp] lemma std_t : (std E P).t = param E P := rfl

variable (L : Chart E P)

lemma van : L.t.Van P 1 := L.jump.van
lemma reg : L.t.Reg P := L.van.reg (by decide)
@[simp] lemma eval : L.t.eval P = 0 := L.van.eval_eq

lemma pow (n : ℕ) : (L.t ^ n).Jump P n := (L.jump.pow n).congr (mul_one _)

lemma poly_van (p : ℂ[X]) (n : ℕ) :
    (aeval L.t p).Van P n ↔ X ^ n ∣ p := by
  induction n generalizing p with
  | zero =>
    exact iff_of_true (by rw [Nat.cast_zero]; exact L.reg.poly p) (by simp)
  | succ n ih =>
    by_cases h : X ∣ p
    · obtain ⟨q,rfl⟩ := h
      rw [map_mul, aeval_X, L.jump.van_mul_iff, Nat.cast_succ, add_sub_cancel_right,
        ih, pow_succ', mul_dvd_mul_iff_left X_ne_zero]
    refine iff_of_false (fun g => h ?_) (fun g => h (dvd_trans (dvd_pow_self _ (by omega)) g))
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, ← L.eval, ← FF.eval_poly L.reg p, L.eval]
    exact (g.mono (by omega : (1:ℤ) ≤ _)).eval_eq

/-- Peeling the constant coefficient. -/
def tail (f : FF E) := (f - constant (f.eval P)) / L.t

lemma tail_reg (hf : f.Reg P) : (L.tail f).Reg P := hf.peel.div L.jump

lemma tail_eq (f) : L.tail f * L.t = f - constant (f.eval P) :=
  div_mul_cancel₀ _ L.jump.ne

lemma approx (hf : f.Reg P) (n : ℕ) :
    ∃ p : ℂ[X], (f - aeval L.t p).Van P n := by
  induction n generalizing f with
  | zero => exact ⟨0, by simpa⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih (L.tail_reg hf)
    refine ⟨C (f.eval P) + p * X, ?_⟩
    rw [map_add, aeval_C, FF.algebraMap_eq, map_mul, aeval_X, ← sub_sub,
      ← L.tail_eq, ← sub_mul, Nat.cast_succ]
    exact hp.mul L.van

open Classical in
private def readRaw (n : ℕ) (f : FF E) : Jet n ℂ :=
  if h : f.Reg P then Jet.trunc n (L.approx h n).choose else 0

private lemma raw {p : ℂ[X]} (h : (f - aeval L.t p).Van P n) :
    L.readRaw n f = Jet.trunc n p := by
  have hf : f.Reg P := by simpa using (h.reg (by omega)).add (L.reg.poly p)
  rw [readRaw, dite_eq_left hf, Jet.trunc_eq, ← L.poly_van, map_sub]
  simpa using h.sub (L.approx hf n).choose_spec

/-- Taylor expansion of length `n`. -/
@[no_expose] def jet (n : ℕ) : Read E P (Jet n ℂ) where
  get := L.readRaw n
  pole hf := by rw [readRaw, dite_eq_right hf]
  const c := by
    rw [Jet.algebraMap_eq, ← trunc_C]
    apply L.raw
    rw [aeval_C, FF.algebraMap_eq, sub_self]; exact van_zero ..
  add hf hg := by
    obtain ⟨p,hp⟩ := L.approx hf n
    obtain ⟨q,hq⟩ := L.approx hg n
    rw [L.raw hp, L.raw hq, ← map_add]
    apply L.raw
    rw [map_add, add_sub_add_comm]
    exact hp.add hq
  mul hf hg := by
    obtain ⟨p,hp⟩ := L.approx hf n
    obtain ⟨q,hq⟩ := L.approx hg n
    rw [L.raw hp, L.raw hq, ← map_mul]
    apply L.raw
    rw [map_mul]
    simpa only [sub_mul, mul_sub, sub_add_sub_cancel] using
      (hp.mul_left hg).add ((L.reg.poly p).mul_right hq)

lemma get_of_approx {p : ℂ[X]} (h : (f - aeval L.t p).Van P n) :
    (L.jet n).get f = Jet.trunc n p := L.raw h

@[simp] lemma get_poly (n : ℕ) (p : ℂ[X]) :
    (L.jet n).get (aeval L.t p) = Jet.trunc n p :=
  L.get_of_approx (by simp)

@[simp] lemma get_t (n : ℕ) : (L.jet n).get L.t = ind := by
  simpa using L.get_poly n X

lemma van_iff (hf : f.Reg P) :
    f.Van P n ↔ (L.jet n).get f = 0 := by
  refine ⟨fun h => ?_, fun e => ?_⟩
  · rw [← map_zero (Jet.trunc n)]
    exact L.get_of_approx (by simpa)
  obtain ⟨p,hp⟩ := L.approx hf n
  rw [L.get_of_approx hp, trunc_eq_zero, ← L.poly_van] at e
  simpa using hp.add e

lemma vanish (h : f.Van P n) : (L.jet n).get f = 0 := (L.van_iff (h.reg (by omega))).mp h

lemma get_eq_iff (hf : f.Reg P) (hg : g.Reg P) :
    (L.jet n).get f = (L.jet n).get g ↔ (f - g).Van P n := by
  rw [L.van_iff (hf.sub hg), Read.sub _ hf hg, sub_eq_zero]

lemma get_peel (hf : f.Reg P) (n : ℕ) :
    (L.jet n).get f = con n (f.eval P) + (L.jet n).get (L.tail f) * ind := by
  rw [← L.get_t, ← Read.mul _ (L.tail_reg hf) L.reg, L.tail_eq,
    Read.sub _ hf (reg_constant ..), Read.const, Jet.algebraMap_eq]
  abel

def realize (p : Jet n ℂ) : FF E := ∑ i, constant (cf i p) * L.t ^ i.val

lemma realize_reg (p : Jet n ℂ) : (L.realize p).Reg P :=
  van_sum fun i _ => (reg_constant ..).times (L.reg.power i.val)

variable {R : Type*} [CommRing R] [Algebra ℂ R]

lemma read_realize (A : Read E P R) (p : Jet n ℂ) :
    A.get (L.realize p) = ∑ i, algebraMap ℂ R (cf i p) * A.get L.t ^ i.val := by
  rw [realize, A.sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [A.mul (reg_constant ..) (L.reg.power i.val), A.const, A.pow L.reg]
  exact fun i _ => (reg_constant ..).times (L.reg.power i.val)

@[simp] lemma get_realize (p : Jet n ℂ) : (L.jet n).get (L.realize p) = p := by
  rw [L.read_realize, L.get_t, Jet.algebraMap_eq]
  exact (expand p).symm

lemma realize_approx (hf : f.Reg P) (n : ℕ) :
    (f - L.realize ((L.jet n).get f)).Van P n := by
  rw [← L.get_eq_iff hf (L.realize_reg _), get_realize]

lemma read_dvd (A : Read E P R) (hf : f.Van P n) :
    (A.get L.t) ^ n ∣ A.get f := by
  have hr := (hf.div (L.pow n)).reg (by omega)
  refine ⟨A.get (f / L.t ^ n), ?_⟩
  rw [mul_comm, ← A.pow L.reg, ← A.mul hr (L.reg.power n), div_mul_cancel₀ _ (L.pow n).ne]

lemma read_via (A : Read E P R) (h : (A.get L.t) ^ n = 0) (f) :
    subst h ((L.jet n).get f) = A.get f := by
  by_cases hf : f.Reg P
  · have e := L.read_dvd A (L.realize_approx hf n)
    rw [h, zero_dvd_iff, A.sub hf (L.realize_reg _), sub_eq_zero, L.read_realize] at e
    exact (subst_apply ..).trans e.symm
  rw [Read.pole _ hf, A.pole hf, map_zero]

lemma read_ext {A B : Read E P R} (h : (A.get L.t)^n = 0)
    (e : A.get L.t = B.get L.t) : A = B := by
  apply Read.ext
  intro f _
  rw [← L.read_via A h, ← L.read_via B (e ▸ h), subst_apply, subst_apply, e]

lemma path_ext {A B : Read E P (Jet n ℂ)} (e : A.get L.t = B.get L.t) : A = B :=
  L.read_ext (A.nil L.van) e

@[simp] lemma lower_jet {m} (h : m ≤ n) (f) :
    lower h ((L.jet n).get f) = (L.jet m).get f :=
  Read.get_eq (A := (L.jet n).post (lower h)) (L.path_ext (by simp)) f

def via (A : Read E P (Jet n ℂ)) : Jet n ℂ →ₐ[ℂ] Jet n ℂ :=
  subst (A.nil L.van)

@[simp] lemma via_get (A : Read E P (Jet n ℂ)) (f) :
    L.via A ((L.jet n).get f) = A.get f :=
  L.read_via A (A.nil L.van) f

@[simp] lemma via_ind (A : Read E P (Jet n ℂ)) :
    L.via A ind = A.get L.t := subst_ind _

lemma via_ind_pow (A : Read E P (Jet n ℂ)) (i : ℕ) :
    L.via A (ind ^ i) = A.get (L.t ^ i) := by rw [map_pow, via_ind, A.pow L.reg]

@[simp] lemma via_inv (M : Chart E P) (p : Jet n ℂ) :
    L.via (M.jet n) (M.via (L.jet n) p) = p := by
  rw [← M.get_realize p, via_get, via_get]

/-- Change of parameter. -/
def changeParam (M : Chart E P) (n : ℕ) : Jet n ℂ ≃ₐ[ℂ] Jet n ℂ :=
  AlgEquiv.ofAlgHom (L.via (M.jet n)) (M.via (L.jet n))
    (DFunLike.ext _ _ (L.via_inv M)) (DFunLike.ext _ _ (M.via_inv L))

def atPoint (Q : Pt) : Chart E Q :=
  ⟨shift (P-Q) L.t, by simpa using L.jump⟩

@[simp] lemma atPoint_t (Q) : (L.atPoint Q).t = shift (P-Q) L.t := rfl

@[simp] lemma std_atPoint (Q) : (std E P).atPoint Q = std E Q := by ext; simp

@[simp] lemma atPoint_jet (Q) (n : ℕ) :
    (L.jet n).atPoint Q = (L.atPoint Q).jet n := by
  apply (L.atPoint Q).path_ext
  rw [get_t, Read.atPoint_get, atPoint_t, shift_shift]
  simp

end Chart

abbrev taylorAt (E : Geo) (n : ℕ) (P) := (Chart.std E P).jet n

@[simp] lemma taylor_param : (taylorAt E n P).get (param E P) = ind :=
  (Chart.std E P).get_t n

@[simp] lemma taylor_u : (taylorAt E n 0).get (u E) = ind := by
  rw [← param_zero, taylor_param]

@[simp] lemma taylor_atPoint (Q) :
    (taylorAt E n P).atPoint Q = taylorAt E n Q := by
  simp [taylorAt]

lemma taylor_shift (Q) (f) :
    (taylorAt E n P).get (shift Q f) = (taylorAt E n (P+Q)).get f := by
  rw [← taylor_atPoint (P := P) (P+Q), Read.atPoint_get, add_sub_cancel_left]

lemma Read.vanish (A : Read E P (Jet n ℂ)) (hf : f.Van P n) :
    A.get f = 0 := by
  let L := Chart.std E P
  rw [← L.via_get A, L.vanish hf, map_zero]

end OAI.NumberTheory.ShaFiniteness.Jets
