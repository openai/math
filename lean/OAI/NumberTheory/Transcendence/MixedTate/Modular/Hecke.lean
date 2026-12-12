module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Series
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Hecke operators on forms

We show that our Hecke operators give cusp forms (at the same level with
same character). We also work out interaction with Fricke away from
level primes. Both are proved using determinant-t matrices; to reindex,
one needs a pointwise calculation, then injectivity is automatic by
uniqueness of upper triangular representatives.
-/

@[expose] public section
noncomputable section

open CongruenceSubgroup ModularForm UpperHalfPlane
open Matrix
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight

variable {t N : ℕ}

/-! ### Upper triangular representatives -/

namespace Index

def intMat (i : Index t) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(i.a : ℤ), i.b; 0, i.d]

theorem det (i : Index t) : i.intMat.det = t := by
  simp [intMat, ← Nat.cast_mul, mul]

abbrev toQ : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℚ :=
  (Int.castRingHom ℚ).mapMatrix

theorem cast_mat (i : Index t) :
    toQ i.intMat = i.mat.val := by
  rw [mat, val_B i.pos_q]
  change Matrix.map i.intMat Int.cast = _
  rw [Matrix.eta_fin_two (Matrix.map _ _)]
  simp [intMat]

theorem ext {i j : Index t} (ha : i.a = j.a) (hb : i.b = j.b) : i = j := by
  rcases i with ⟨⟨a, _⟩, b⟩
  rcases j with ⟨⟨a', _⟩, b'⟩
  change a = a' at ha
  subst a'
  have : b = b' := Fin.ext hb
  subst b'
  rfl

private theorem of_upper_nat (ht : 0 < t) {a b d : ℕ} (e : a*d = t) (h : b < d) :
    ∃ i : Index t, i.intMat = !![(a : ℤ), b; 0, d] := by
  have ha : a ∈ t.divisors := Nat.mem_divisors.mpr ⟨⟨d, e.symm⟩, ht.ne'⟩
  have he : t/a = d := by
    subst t
    exact Nat.mul_div_cancel_left _ (Nat.pos_of_mul_pos_right ht)
  let i : Index t := ⟨⟨a, ha⟩, b, he.symm ▸ h⟩
  refine ⟨i, congr_two rfl rfl rfl ?_⟩
  exact congrArg Nat.cast he

private theorem of_upper (ht : 0 < t) {a b d : ℤ}
    (e : a*d = (t : ℤ)) (ha : 0 < a) (hb : 0 ≤ b) (hd : |b| < |d|) :
    ∃ i : Index t, i.intMat = !![a, b; 0, d] := by
  have hd' : 0 < d := pos_of_mul_pos_right (by rw [e]; positivity) ha.le
  rw [abs_of_nonneg hb, abs_of_pos hd'] at hd
  lift a to ℕ using ha.le
  lift b to ℕ using hb
  lift d to ℕ using hd'.le
  exact of_upper_nat ht (by exact_mod_cast e) (by exact_mod_cast hd)

open FixedDetMatrices in
/-- Existence of upper triangular representative. -/
theorem reps (ht : 0 < t) (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det = t) :
    ∃ (δ : SL(2, ℤ)) (i : Index t), A = δ.val * i.intMat := by
  let P (A : FixedDetMatrix (Fin 2) ℤ t) :=
    ∃ (δ : SL(2, ℤ)) (i : Index t), A.1 = δ.val * i.intMat
  have step (γ : SL(2, ℤ)) (A) (h : P A) : P (γ • A) := by
    obtain ⟨δ, i, e⟩ := h
    refine ⟨γ * δ, i, ?_⟩
    rw [smul_coe, e, ← mul_assoc]
    rfl
  change P ⟨A, h⟩
  refine FixedDetMatrices.induction_on (C := P) (by exact_mod_cast ht.ne') ?_ (step _) (step _)
  rintro ⟨B, det⟩ hc ha hb hd
  change B 1 0 = 0 at hc
  rw [det_fin_two, hc, mul_zero, sub_zero] at det
  obtain ⟨i, hi⟩ := of_upper ht det ha hb hd
  refine ⟨1, i, ?_⟩
  change B = 1 * _
  rw [one_mul, hi, ← hc]
  exact Matrix.eta_fin_two B

variable {i j : Index t} {δ : SL(2, ℤ)}

private theorem a_int (e : i.intMat = δ.val * j.intMat) :
    (i.a : ℤ) = δ 0 0 * j.a := by
  have := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℤ => B 0 0) e
  simpa [intMat, mul_apply, Fin.sum_univ_two] using this

private theorem a_dvd (e : i.intMat = δ.val * j.intMat) : j.a ∣ i.a :=
  have : (j.a : ℤ) ∣ (i.a : ℤ) := by rw [a_int e]; exact dvd_mul_left _ _
  by exact_mod_cast this

theorem unique_int (e : i.intMat = δ.val * j.intMat) : i = j := by
  have e' : j.intMat = (δ⁻¹).val * i.intMat := by
    have hx : (δ⁻¹).val * δ.val = 1 := congrArg Subtype.val (inv_mul_cancel δ)
    rw [e, ← mul_assoc, hx, one_mul]
  have ha := Nat.dvd_antisymm (a_dvd e') (a_dvd e)
  apply ext ha
  have hd : i.d = j.d := by unfold d; rw [ha]
  have hδ : δ 0 0 = 1 :=
    mul_right_cancel₀ (show (j.a : ℤ) ≠ 0 by exact_mod_cast j.a_pos.ne')
      (by rw [← a_int e, ha, one_mul])
  have hb : (i.b : ℤ) = j.b + δ 0 1 * j.d := by
    simpa [intMat, mul_apply, Fin.sum_univ_two, hδ] using
      congrArg (fun B : Matrix (Fin 2) (Fin 2) ℤ => B 0 1) e
  have eq : (i.b : ZMod j.d) = j.b := by
    simpa using congrArg (fun z : ℤ => (z : ZMod j.d)) hb
  simpa only [ZMod.val_cast_of_lt (i.lt.trans_eq hd), ZMod.val_cast_of_lt j.lt]
    using congrArg ZMod.val eq

/-- Uniqueness of upper triangular representative. -/
theorem unique (e : i.mat = qsl δ * j.mat) : i = j := by
  suffices h : toQ i.intMat = toQ (δ.val * j.intMat) by
    apply unique_int (δ := δ)
    ext k l
    exact (Int.cast_injective (α := ℚ)) (congrArg (fun B : Matrix (Fin 2) (Fin 2) ℚ => B k l) h)
  rw [map_mul, cast_mat, cast_mat, e]
  rfl

end Index

/-! ### Transport -/

variable {m : ℕ} {f g : ℍ → ℂ} {ε : DirichletCharacter ℂ N}

private theorem perm_inj (A B : G) (s : Index t → Index t) (δ : Index t → SL(2, ℤ))
    (e : ∀ i, i.mat * A = qsl (δ i) * (B * (s i).mat)) :
    Function.Injective s := by
  intro i j h
  apply Index.unique (δ := δ i * (δ j)⁻¹)
  apply mul_right_cancel (b := A)
  rw [mul_assoc, e j, ← mul_assoc, ← map_mul, inv_mul_cancel_right, e i, h]

theorem det_pos_mul {A B : G} (hA : 0 < A.det.val) (hB : 0 < B.det.val) :
    0 < (A * B).det.val := by
  rw [map_mul]
  exact mul_pos hA hB

private theorem op_transport (hf : HasCharacter m f ε)
    (A B : G) (hA : 0 < A.det.val) (hB : 0 < B.det.val)
    (c : ℂ) (ε' : DirichletCharacter ℂ N)
    (h : ∀ i : Index t, ∃ (j : Index t) (δ : SL(2, ℤ)),
      i.mat * A = qsl δ * (B * j.mat) ∧ (ε i.a ≠ 0 → δ ∈ Gamma0 N) ∧
      ε i.a * ε (δ 1 1) = c * ε' j.a) :
    op m ε t f ∣[wt m] A = c • op m ε' t (f ∣[wt m] B) := by
  choose s δ hA' hδ hε using h
  rw [op_eq_sum, op_eq_sum, Finset.smul_sum, SlashAction.sum_slash]
  refine Fintype.sum_bijective s ((Finite.injective_iff_bijective).mp (perm_inj A B s δ hA'))
    _ _ (fun i => ?_)
  rw [rat_smul_slash hA, ← mul_smul, ← hε]
  by_cases hi : ε i.a = 0
  · rw [hi, zero_mul, zero_smul, zero_smul]
  rw [← SlashAction.slash_mul, hA', SlashAction.slash_mul, slash_qsl, hf _ (hδ i hi),
    rat_smul_slash (det_pos_mul hB (s i).det_pos), ← mul_smul, SlashAction.slash_mul]

private theorem col {X : Matrix (Fin 2) (Fin 2) ℤ} {δ : SL(2, ℤ)} {j : Index t}
    {x : ZMod N} (e : X = δ.val * j.intMat) (hx : (X 0 0 : ZMod N) = x)
    (hz : (X 1 0 : ZMod N) = 0) :
    (δ 0 0 : ZMod N) * j.a = x ∧ x * (δ 1 1 : ZMod N) = j.a ∧
      (IsUnit x → δ ∈ Gamma0 N) := by
  subst X
  simp [mul_apply, Fin.sum_univ_two, Index.intMat] at hx hz
  have h := congrArg (fun z : ℤ => (z : ZMod N)) δ.property
  rw [det_fin_two] at h
  push_cast at h
  refine ⟨hx, ?_, fun hux => Gamma0_mem.mpr ?_⟩
  · rw [← hx]
    linear_combination (j.a : ZMod N) * h + (δ 0 1 : ZMod N) * hz
  · apply hux.mul_left_cancel
    rw [mul_zero, ← hx, mul_assoc, mul_comm (j.a : ZMod N), hz, mul_zero]

/-- Character preservation. -/
theorem HasCharacter.hecke (hf : HasCharacter m f ε) (t : ℕ) :
    HasCharacter m (op m ε t f) ε := by
  intro γ hγ
  rw [← slash_qsl]
  have h := op_transport (t := t) hf (qsl γ) 1 (by rw [qsl_det]; exact one_pos)
    (by simp) (ε (γ 1 1)) ε
  rw [SlashAction.slash_one] at h
  refine h fun i => ?_
  obtain ⟨δ, j, e⟩ := Index.reps i.pos (i.intMat * γ.val) (by
    rw [det_mul, i.det, γ.property, mul_one])
  obtain ⟨-, e₁, e₂⟩ := col (x := (i.a : ZMod N) * (γ 0 0 : ZMod N)) e
    (by simp [mul_apply, Fin.sum_univ_two, Index.intMat, Gamma0_mem.mp hγ])
    (by simp [mul_apply, Fin.sum_univ_two, Index.intMat, Gamma0_mem.mp hγ])
  refine ⟨j, δ, ?_, ?_, ?_⟩
  · rw [one_mul]
    have g := congrArg Index.toQ e
    rw [map_mul, map_mul, i.cast_mat, j.cast_mat] at g
    exact Units.ext g
  · intro hi
    exact e₂ ((MulChar.apply_ne_zero_iff.mp hi).mul (IsUnit.of_mul_eq_one _ (gamma0_ad hγ)))
  · rw [← map_mul, ← map_mul, ← e₁]
    congr 1
    linear_combination - ((i.a : ZMod N) * (δ 1 1 : ZMod N)) * (gamma0_ad hγ)

namespace HasCharacter

theorem inv (hf : HasCharacter m f ε) : InvAt (wt m) (Gamma1 N) f := by
  intro γ hγ
  rw [hf _ (Gamma1_in_Gamma0 _ hγ), ((Gamma1_mem ..).mp hγ).2.1, map_one, one_smul]

theorem add (hf : HasCharacter m f ε) (hg : HasCharacter m g ε) :
    HasCharacter m (f + g) ε := by
  intro γ hγ
  rw [SlashAction.add_slash, hf _ hγ, hg _ hγ, smul_add]

theorem smul (hf : HasCharacter m f ε) (a : ℂ) :
    HasCharacter m (a • f) ε := by
  intro γ hγ
  rw [SL_smul_slash, hf _ hγ, smul_comm]

theorem neg (hf : HasCharacter m f ε) : HasCharacter m (-f) ε := by
  simpa using hf.smul (-1)

theorem sub (hf : HasCharacter m f ε) (hg : HasCharacter m g ε) :
    HasCharacter m (f - g) ε :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

variable [NeZero N] {f : Forms m N}

/-- Bundled Hecke transform. -/
def transform (hf : HasCharacter m f ε) (t : ℕ) : Forms m N :=
  Global.bundle (by
    rw [op_eq_sum]
    exact Global.sum fun _ _ => ((of_gamma1 f).slash _).smul _) (hf.hecke t).inv

theorem coe_transform (hf : HasCharacter m f ε) (t : ℕ) :
    ⇑(hf.transform t) = op m ε t f := rfl

theorem transform_char (hf : HasCharacter m f ε) (t : ℕ) :
    HasCharacter m (hf.transform t) ε := hf.hecke t

theorem coeff_transform (hf : HasCharacter m f ε) (ht : 0 < t) (n : ℕ) :
    coeff (hf.transform t) n = heckeCoeff (neb m ε) (coeff f) t n :=
  (hasQ (hf.transform t)).unique (hasQ_op m ε (hasQ f) ht) one_pos n

theorem coeff_transform_one (hf : HasCharacter m f ε) (ht : 0 < t) :
    coeff (hf.transform t) 1 = coeff f t := by rw [coeff_transform _ ht, heckeCoeff_one]

end HasCharacter

/-! ### Fricke -/

theorem inv_eps_eval (ε : DirichletCharacter ℂ N) (u : ZMod N) :
    ε⁻¹ u = (ε u)⁻¹ := by
  rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv]

theorem fricke_eq (m N : ℕ) (f : ℍ → ℂ) :
    fricke m N f = f ∣[wt m] W N := rfl

theorem HasCharacter.slash_W (hf : HasCharacter m f ε) (h : 0 < N) :
    HasCharacter m (f ∣[wt m] W N) ε⁻¹ := by
  intro γ hγ
  obtain ⟨δ, hδ, e, hd⟩ := W_conj h hγ
  rw [← slash_qsl, ← SlashAction.slash_mul, e, SlashAction.slash_mul,
    slash_qsl, hf δ hδ, rat_smul_slash (pos_W h), hd, inv_eps_eval]
  congr 1
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, gamma0_ad hγ, map_one])

private def wmat (N : ℕ) (i : Index t) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(i.d : ℤ), 0; -N * i.b, i.a]

private theorem wmat_det (N : ℕ) (i : Index t) :
    (wmat N i).det = t := by
  simp [wmat]
  rw [mul_comm, ← Nat.cast_mul, i.mul]

private theorem wmat_mul (h : 0 < N) (i : Index t) :
    i.mat.val * (W N).val = (W N).val * Index.toQ (wmat N i) := by
  have e : Index.toQ (wmat N i) = !![(i.d : ℚ), 0; -N * i.b, i.a] := by
    change (wmat N i).map Int.cast = _
    rw [Matrix.eta_fin_two (Matrix.map _ _)]
    simp [wmat]
  rw [val_W h, e, Index.mat, val_B i.pos_q, mul_fin_two, mul_fin_two]
  apply congr_two <;> ring

/-- Fricke compatibility at indices prime to the level. -/
theorem op_W (hf : HasCharacter m f ε) (h : 0 < N) (ht : t.Coprime N) :
    op m ε t f ∣[wt m] W N =
      ε t • op m ε⁻¹ t (f ∣[wt m] W N) := by
  refine op_transport hf _ _ (pos_W h) (pos_W h) _ _ (fun i => ?_)
  obtain ⟨γ, j, e⟩ := Index.reps i.pos (wmat N i) (wmat_det ..)
  obtain ⟨hx, -, hγ⟩ := col (x := (i.d : ZMod N)) e (by simp [wmat]) (by simp [wmat])
  have unit {a : ℕ} (ha : a ∣ t) : IsUnit (a : ZMod N) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (ht.of_dvd_left ha)
  obtain ⟨δ, hδ, e', hd⟩ := W_conj h (hγ (unit (Dvd.intro_left _ i.mul)))
  refine ⟨j, δ, ?_, fun _ => hδ, ?_⟩
  · rw [← mul_assoc, ← e', mul_assoc]
    apply Units.ext
    rw [Units.val_mul, wmat_mul h, e, map_mul, j.cast_mat]
    rfl
  · rw [hd, inv_eps_eval, eq_mul_inv_iff_mul_eq₀ (MulChar.apply_ne_zero_iff.mpr (unit j.dvd)),
      mul_assoc, ← map_mul, hx, ← map_mul, ← Nat.cast_mul, i.mul]

/-! ### At a prime -/

variable {p : ℕ}

/-- Adjugate of V. -/
def adj (t : ℕ) := Bmat 1 0 t

theorem adj_val (ht : 0 < t) : (adj t).val = !![(1 : ℚ), 0; 0, t] :=
  val_B (by positivity) _

theorem adj_det (ht : 0 < t) : (adj t).det.val = t := by simp [adj_val ht]
theorem adj_pos (ht : 0 < t) : 0 < (adj t).det.val := by rw [adj_det ht]; positivity

theorem adj_mul_V (ht : 0 < t) : adj t * Vmat t = Zmat t := by
  apply Units.ext
  rw [Units.val_mul, adj_val ht, val_V ht, val_Z (by positivity), mul_fin_two]
  simp

theorem adj_mul_U (ht : 0 < t) (b : ℚ) : adj t * Umat b = Bmat 1 b t := by
  apply Units.ext
  rw [Units.val_mul, adj_val ht, val_U, val_B (by positivity), mul_fin_two]
  simp

theorem op_prime (m : ℕ) (ε : DirichletCharacter ℂ N) (hp : p.Prime) (f : ℍ → ℂ) :
    op m ε p f =
      (∑ b ∈ Finset.range p, (f ∣[wt m] adj p) ∣[wt m] Umat b)
        + ε p • f ∣[wt m] Vmat p := by
  rw [op, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  simp [Nat.div_self hp.pos, ← SlashAction.slash_mul, adj_mul_U hp.pos, Vmat]

/-- Relation between the two diagonal slashes. -/
theorem adj_slash (hf : HasCharacter m f ε) (ht : 0 < t) (h : t.Coprime N) :
    ∃ γ ∈ Gamma1 N, (f ∣[wt m] adj t) ∣[wt m] γ = ε t • f ∣[wt m] Vmat t := by
  obtain ⟨a, b, e⟩ : ∃ a b : ℤ, (t : ℤ) * a - b * N = 1 := by
    have e := Nat.gcd_eq_gcd_ab t N
    rw [h, Int.natCast_one] at e
    exact ⟨_, - t.gcdB N, by rw [neg_mul, sub_neg_eq_add, mul_comm (t.gcdB N)]; exact e.symm⟩
  let γ : SL(2, ℤ) := ⟨!![t * a, b; N, 1], by simpa using e⟩
  let δ : SL(2, ℤ) := ⟨!![a, b; N, t], by simpa [mul_comm a] using e⟩
  have e' : adj t * qsl γ = qsl δ * Vmat t := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, adj_val ht, val_V ht, val_qsl, val_qsl,
      mul_fin_two, mul_fin_two]
    simp [γ, δ, mul_comm]
  have hδ : δ ∈ Gamma0 N := Gamma0_mem.mpr (by simp [δ])
  refine ⟨γ, gamma1_of_gamma0 (Gamma0_mem.mpr (by simp [γ])) (by simp [γ]), ?_⟩
  rw [← slash_qsl, ← SlashAction.slash_mul, e', SlashAction.slash_mul,
    slash_qsl, hf δ hδ, rat_smul_slash (pos_V ht)]
  simp [δ]

/-! ### Cusp action at a prime congruent to one -/

theorem index_card (hp : p.Prime) : Fintype.card (Index p) = p + 1 := by
  change Fintype.card (Σ a : p.divisors, Fin (p/a.val)) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [show (Finset.univ : Finset ↥p.divisors) = p.divisors.attach from rfl,
    Finset.sum_attach p.divisors (fun a => p/a), hp.divisors,
    Finset.sum_pair hp.ne_one.symm, Nat.div_self hp.pos, Nat.div_one]

private abbrev matRed (N : ℕ) : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod N) :=
  (Int.castRingHom (ZMod N)).mapMatrix

namespace Index

variable (hp : p.Prime) (hc : (p : ZMod N) = 1)
include hp hc

theorem dvd_cast {a : ℕ} (ha : a ∣ p) : (a : ZMod N) = 1 := by
  rcases (Nat.dvd_prime hp).mp ha with rfl|rfl
  · exact Nat.cast_one
  · exact hc

private theorem intMat_red (i : Index p) :
    matRed N i.intMat = (red N (ModularGroup.T ^ (i.b : ℤ))).val := by
  ext k l
  rw [red_apply, ModularGroup.coe_T_zpow]
  have e₁ := dvd_cast hp hc i.dvd
  have e₂ := dvd_cast hp hc (Dvd.intro_left _ i.mul)
  change (i.intMat k l : ZMod N) = _
  fin_cases k <;> fin_cases l <;> simp [intMat, e₁, e₂]

/-- Each matrix occurring in this Hecke operator sends a cusp into the
same orbit (written here as a matrix identity with an upper triangular matrix). -/
theorem endpoint (i : Index p) (γ : SL(2, ℤ)) :
    ∃ δ ∈ Gamma1 N, ∃ a b d : ℚ, 0 < a*d ∧
      i.mat * qsl γ = qsl δ * qsl γ * Bmat a b d := by
  obtain ⟨s, j, e⟩ := reps hp.pos (i.intMat * γ.val)
    (by rw [det_mul, i.det, γ.property, mul_one])
  let Ti := ModularGroup.T ^ (i.b : ℤ)
  let Tj := ModularGroup.T ^ (j.b : ℤ)
  let δ := s * Tj * γ⁻¹
  have ed : red N Ti = red N δ := by
    have h := congrArg (matRed N) e
    rw [map_mul, map_mul, intMat_red hp hc, intMat_red hp hc] at h
    dsimp only [δ]
    rw [map_mul, map_mul, map_inv, eq_mul_inv_iff_mul_eq]
    exact Subtype.ext h
  have hδ := gamma_le_gamma1 N (gamma_of_red_eq ed.symm)
  refine ⟨δ, ?_, j.a, j.b - (j.b : ℚ)*j.d, j.d, j.pos_q, ?_⟩
  · rw [← inv_mul_cancel_right δ Ti]
    exact (Gamma1 N).mul_mem hδ (T_zpow_mem ..)
  have ej : qsl Tj * Bmat j.a (j.b - (j.b : ℚ)*j.d) j.d = j.mat := by
    apply Units.ext
    rw [qsl_T_zpow, Int.cast_natCast, Units.val_mul, val_U, mat, val_B j.pos_q,
      val_B j.pos_q, mul_fin_two]
    apply congr_two <;> ring
  have dg : δ * γ = s * Tj := inv_mul_cancel_right ..
  rw [← map_mul, dg, map_mul, mul_assoc, ej]
  have q := congrArg toQ e
  rw [map_mul, map_mul, cast_mat, cast_mat] at q
  exact Units.ext q

end Index

theorem op_mod_one (m : ℕ) (ε : DirichletCharacter ℂ N) (hp : p.Prime)
    (hc : (p : ZMod N) = 1) (f : ℍ → ℂ) :
    op m ε p f = ∑ i : Index p, f ∣[wt m] i.mat := by
  rw [op_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Index.dvd_cast hp hc i.dvd, map_one, one_smul]

/-! ### Arithmetic of the good Hecke eigenspaces

We record a useful multiplicativity property of an eigenform at almost all
primes, even without normalization. Like the eigenproperty itself, it is
preserved by Hecke operators.
-/

open Filter

/-- At positive indices away from a finite set of primes. -/
def good : Filter ℕ where
  sets := {s | ∃ B : ℕ, 0 < B ∧ ∀ n, 0 < n → B.Coprime n → n ∈ s}
  univ_sets := ⟨1, one_pos, fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨B, hB, h⟩ hst
    exact ⟨B, hB, fun n hn hc => hst (h n hn hc)⟩
  inter_sets := by
    rintro s t ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    refine ⟨B*B', by positivity, fun n hn hc => ?_⟩
    obtain ⟨hc, hc'⟩ := Nat.coprime_mul_iff_left.mp hc
    exact ⟨h n hn hc, h' n hn hc'⟩

variable {P : ℕ → Prop} {a x y b c c' : ℕ → ℂ}

theorem good_iff : (∀ᶠ n in good, P n) ↔
    ∃ B : ℕ, 0 < B ∧ ∀ n, 0 < n → B.Coprime n → P n := Iff.rfl

theorem good_coprime (ht : 0 < t) : ∀ᶠ n in good, t.Coprime n :=
  good_iff.mpr ⟨_, ht, fun _ _ => id⟩

theorem good_factors (h : ∀ᶠ p in atTop, p.Prime → P p) :
    ∀ᶠ n in good, 0 < n ∧ ∀ p, p.Prime → p ∣ n → P p := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp h
  refine good_iff.mpr ⟨b.factorial, Nat.factorial_pos b, fun n hn hc =>
    ⟨hn, fun p hp hd => hb p ?_ hp⟩⟩
  by_contra! h
  exact hp.coprime_iff_not_dvd.mp (hc.symm.of_dvd_left hd) (Nat.dvd_factorial hp.pos h.le)

/-- Coefficient-wise condition. Compare a module eigenvector for translation
by good indices on multiplicative monoid. -/
def Like (a c : ℕ → ℂ) : Prop := ∀ t, 0 < t → ∀ᶠ n in good, c (t*n) = c t * a n

namespace Like

theorem event (h : Like a c) : ∀ᶠ n in good, c n = c 1 * a n := by simpa using h 1 one_pos

theorem mul (h : Like a c) (z : ℂ) : Like a (fun n => z * c n) := by
  intro t ht
  filter_upwards [h t ht] with n hn
  rw [hn, mul_assoc]

theorem sub (h : Like a c) (h' : Like a c') : Like a (fun n => c n - c' n) := by
  intro t ht
  filter_upwards [h t ht, h' t ht] with n hn hn'
  rw [hn, hn', sub_mul]

theorem hecke (h : Like a c) (b : ℕ → ℂ) (ht : 0 < t) : Like a (heckeCoeff b c t) := by
  intro k hk
  have hsum : ∀ᶠ n in good, ∀ d ∈ (t.gcd k).divisors,
      c (t/d*(k*n/d)) = c (t/d*(k/d))*a n := by
    rw [eventually_all_finset]
    intro d hd
    obtain ⟨hdt, hdk⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hd).1
    have hd' := Nat.pos_of_dvd_of_pos hdt ht
    filter_upwards [h (t/d*(k/d)) (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd ht hdt) hd')
      (Nat.div_pos (Nat.le_of_dvd hk hdk) hd'))] with n hn
    rwa [mul_comm k, Nat.mul_div_assoc n hdk, mul_comm n, ← mul_assoc]
  filter_upwards [good_coprime ht, hsum] with n hn hs
  rw [heckeCoeff, Nat.gcd_comm, hn.symm.gcd_mul_right_cancel, Nat.gcd_comm,
    heckeCoeff, Finset.sum_mul]
  exact Finset.sum_congr rfl fun d hd => by rw [hs d hd, mul_assoc]

theorem transform [NeZero N] {f : Forms m N} (h : Like a (coeff f))
    (hf : HasCharacter m f ε) (ht : 0 < t) :
    Like a (coeff (hf.transform t)) := by
  rw [funext (hf.coeff_transform ht)]
  exact h.hecke _ ht

end Like

def Recurs (c : ℕ → ℂ) (p : ℕ) (x b : ℂ) : Prop :=
  ∀ n, c (p*n) = x * c n - b * if p ∣ n then c (n/p) else 0

def GoodEigen (x b c : ℕ → ℂ) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → Recurs c p (x p) (b p)

namespace Recurs

variable {z w : ℂ}

theorem sub (h : Recurs c p z w) (h' : Recurs c' p z w) :
    Recurs (fun n => c n - c' n) p z w := by
  intro n
  beta_reduce
  rw [h n, h' n]
  split <;> ring

theorem mul (h : Recurs c p z w) (r : ℂ) :
    Recurs (fun n => r * c n) p z w := by
  intro n
  beta_reduce
  rw [h n]
  split <;> ring

theorem scale (h : Recurs c p z w) (hc : p.Coprime t) :
    Recurs (fun n => c (t*n)) p z w := by
  intro n
  beta_reduce
  rw [mul_left_comm, h]
  simp only [hc.dvd_mul_left]
  split
  · rename_i hn
    rw [Nat.mul_div_assoc t hn]
  · rfl

theorem twist (h : Recurs c p z w) (a : ℕ → ℂ) (ha : ∀ n, a (p*n) = a p * a n) :
    Recurs (fun n => a n * c n) p (a p*z) (a p^2*w) := by
  intro n
  beta_reduce
  rw [ha, h n]
  split
  · rename_i hn
    have hn' := ha (n/p)
    rw [Nat.mul_div_cancel' hn] at hn'
    rw [hn']
    ring
  · ring

end Recurs

theorem vanishing (h₁ : c 1 = 0) (n : ℕ) (hn : 0 < n)
    (h : ∀ p, p.Prime → p ∣ n → Recurs c p (x p) (b p)) : c n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n = 1
    · exact e.symm ▸ h₁
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd e
    obtain ⟨k, rfl⟩ := hd
    have hk : 0 < k := Nat.pos_of_mul_pos_left hn
    have hk' : k < p*k := lt_mul_of_one_lt_left hk hp.one_lt
    have hk0 := ih k hk' hk (fun q hq hd => h q hq (hd.trans (dvd_mul_left _ _)))
    rw [h p hp (dvd_mul_right ..), hk0]
    split
    · rename_i hd
      have d := Nat.div_dvd_of_dvd hd
      rw [ih _ ((Nat.div_le_self k p).trans_lt hk')
        (Nat.div_pos (Nat.le_of_dvd hk hd) hp.pos)
        (fun q hq hd => h q hq (hd.trans (d.trans (dvd_mul_left ..))))]
      simp
    · simp

theorem eventually_coprime (ht : 0 < t) :
    ∀ᶠ p : ℕ in atTop, p.Prime → p.Coprime t := by
  filter_upwards [eventually_gt_atTop t] with p hp hp'
  exact hp'.coprime_iff_not_dvd.mpr (fun h => hp.not_ge (Nat.le_of_dvd ht h))

namespace GoodEigen

theorem sub (h : GoodEigen x b c) (h' : GoodEigen x b c') : GoodEigen x b (fun n => c n - c' n) := by
  unfold GoodEigen at *
  filter_upwards [h, h'] with p hp hp' pr
  exact (hp pr).sub (hp' pr)

theorem vanishes (h : GoodEigen x b c) (h₁ : c 1 = 0) : ∀ᶠ n in good, c n = 0 := by
  filter_upwards [good_factors h] with n hn
  exact vanishing h₁ n hn.1 hn.2

theorem agrees (h : GoodEigen x b c) (h' : GoodEigen x b c') (h₁ : c 1 = c' 1) :
    ∀ᶠ n in good, c n = c' n := by
  filter_upwards [(h.sub h').vanishes (sub_eq_zero.mpr h₁)] with n hn using sub_eq_zero.mp hn

theorem mul (h : GoodEigen x b c) (z : ℂ) : GoodEigen x b (fun n => z * c n) :=
  Filter.Eventually.mono h fun _ hp pr => (hp pr).mul z

theorem scale (h : GoodEigen x b c) (ht : 0 < t) : GoodEigen x b (fun n => c (t*n)) := by
  unfold GoodEigen at *
  filter_upwards [h, eventually_coprime ht] with p hp hc pr using (hp pr).scale (hc pr)

theorem like (h : GoodEigen x b c) (ha : GoodEigen x b a) (h₁ : a 1 = 1) :
    Like a c :=
  fun t ht => (h.scale ht).agrees (ha.mul (c t)) (by simp [h₁])

theorem congr (h : GoodEigen x b c) (e : ∀ᶠ p : ℕ in atTop,
    p.Prime → x p = y p ∧ b p = a p) : GoodEigen y a c := by
  unfold GoodEigen at *
  filter_upwards [h, e] with p hp he pr
  rw [← (he pr).1, ← (he pr).2]
  exact hp pr

theorem twist (h : GoodEigen x b c) (χ : DirichletCharacter ℂ N) :
    GoodEigen (fun p => χ p * x p) (fun p => χ p ^ 2 * b p) (fun n => χ n * c n) :=
  Filter.Eventually.mono h fun _ hp pr => (hp pr).twist (fun n => χ n) (by simp)

end GoodEigen

theorem recurs_of_op (hf : HasQ 1 f c) (hp : p.Prime) (z : ℂ)
    (h : op m ε p f = z • f) : Recurs c p z (neb m ε p) := by
  intro n
  rw [← (op_eigen_iff hf hp.pos z).mp h n, heckeCoeff_prime _ _ (neb_one ..) hp,
    add_sub_cancel_right]

theorem Newform.goodEigen (f : Newform m) : GoodEigen f.a (neb m f.eps) f.a :=
  Filter.Eventually.of_forall fun _ hp =>
    recurs_of_op (hasQ f.form) hp _ (f.op_eq hp.pos)

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
