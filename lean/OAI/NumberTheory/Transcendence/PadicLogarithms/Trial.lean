module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.PolyRep
public import OAI.NumberTheory.Transcendence.PadicLogarithms.TorusData
public import OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp

/-!
# Setup of a hypothetical counterexample

We reduce the local law to excluding a single kind of configuration. It includes
a sequence of bad polynomials. We will use these as de Rham rows on the monomial
representation; they almost kill the evaluation vector at the p-adic log.

Convenient harmless features: row zeroes in the constant coordinate (multiply
by a variable); and a height budget tending to infinity so all constants can
be absorbed into it.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open Filter
open Real (exp)
open Box

variable {I : Type} [Fintype I]

structure Trial (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ ℂ) (d : I →₀ ℕ) where
  logData : LogData K I
  independent : ∀ e : I → ℤ, ∏ i, logData.alpha i ^ e i = 1 → e = 0
  z : I → ℂ_[p]
  tau : qbar →+* ℂ_[p]
  small (i : I) : ‖z i‖ < ((p : ℝ)^4)⁻¹
  exp_z (i : I) : NormedSpace.exp (z i) = tau (logData.alpha i)
  b : ℕ → ℝ
  tendsto_b : Tendsto b atTop atTop
  f : ℕ → Box d → ℤ
  f_ne (m) : f m ≠ 0
  f_zero (m) : f m 0 = 0
  f_bound (m u) : ‖f m u‖ ≤ exp (b m)
  tiny (C : ℝ) : ∀ᶠ m in atTop, ‖(fun i => (f m i : ℂ_[p])) ⬝ᵥ pt d z‖ ≤ exp (-(C * b m))

namespace Trial

variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ ℂ} {d : I →₀ ℕ}
variable (T : Trial p K d)

def row (R : Type) [CommRing R] (m : ℕ) : Box d → R := fun i => T.f m i

lemma row_apply (R : Type) [CommRing R] (m : ℕ) (i : Box d) :
    T.row R m i = T.f m i := rfl

lemma map_row {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) (i : Box d) :
    f (T.row R m i) = T.row S m i := by simp [row_apply]

lemma row_ne (R : Type) [CommRing R] [CharZero R] (m : ℕ) : T.row R m ≠ 0 := by
  intro h
  apply T.f_ne
  ext i; simpa [row_apply] using congrFun h i

@[simp] lemma row_zero (R : Type) [CommRing R] (m : ℕ) : T.row R m 0 = 0 := by
  simp [row_apply, f_zero]

/-- Period of the box representation. -/
def P := (rep d).period T.logData

include hp in
private lemma radius_le : ((p : ℝ)^4)⁻¹ ≤ PadicComplex.expRadius p := by
  refine le_trans ?_ (PadicComplex.inv_p_le_expRadius p)
  have : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  exact inv_anti₀ (by positivity) (le_self_pow₀ this.le (by decide))

lemma norm_z_lt_one (i : I) : ‖T.z i‖ < 1 :=
  (T.small i).trans (radius_le.trans_lt (PadicComplex.expRadius_lt_one p))

lemma exists_split (n : ℕ) (hn : n.Coprime p) :
    ∃ S : T.logData.Split p n, S.tau = T.tau ∧ S.ell = T.z := by
  have : NeZero n := by
    refine ⟨fun h => ?_⟩
    subst n; exact hp.out.ne_one (by simpa using hn)
  have hnorm : ‖(n : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff]
    exact hn.symm
  suffices h : ∀ i, ∃ s, T.tau (T.logData.root n i) =
      NormedSpace.exp (T.z i / n) * T.tau (tateChar n s) by
    choose shift hs using h
    exact ⟨⟨_, _, shift, T.small, T.exp_z, hs, hn⟩, rfl, rfl⟩
  intro i
  have hi : ‖T.z i / (n : ℂ_[p])‖ < PadicComplex.expRadius p := by
    rw [norm_div, hnorm, div_one]; exact (T.small i).trans_le radius_le
  have h : (T.tau (T.logData.root n i) / NormedSpace.exp (T.z i / n)) ^ n = 1 := by
    rw [div_pow, ← PadicComplex.LogTheory.exp_nat_mul hi, ← map_pow,
      mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n), LogData.root_pow, exp_z]
    simp
  obtain ⟨s, -, hs⟩ := ((isPrimitiveRoot_tateRoot n).map_of_injective
    T.tau.injective).eq_pow_of_pow_eq_one h
  exact ⟨s, by rw [tateChar_natCast, map_pow, hs,
    mul_div_cancel₀ _ (PadicComplex.exp_ne_zero hi)]⟩

private lemma exists_log (a : I → ℂ_[p]) (ha : ∀ i, IsAlgebraic ℚ (a i)) (hn : ∀ i, a i ≠ 0) :
    ∃ (K : IntermediateField ℚ ℂ), NumberField K ∧
      ∃ (L : LogData K I) (tau : qbar →+* ℂ_[p]), ∀ i, tau (L.alpha i) = a i := by
  let F := algebraicClosure ℚ ℂ_[p]
  have : IsAlgClosure ℚ F := algebraicClosure.isAlgClosure ..
  let e := IsAlgClosure.equiv ℚ qbar F
  let tau := (F.val.comp e.toAlgHom).toRingHom
  let α (i : I) := e.symm ⟨_, mem_algebraicClosure_iff.mpr (ha i)⟩
  have he (i : I) : tau (α i) = a i :=
    congrArg Subtype.val (e.apply_symm_apply _)
  let K := IntermediateField.adjoin ℚ (Set.range (fun i => (α i : ℂ)))
  have hK : FiniteDimensional ℚ K := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact (α i).property
  refine ⟨K, @NumberField.mk _ _ _ hK, ⟨α, ?_, fun i => Complex.log (α i), ?_⟩, tau, he⟩
  · exact fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  · intro i; refine Complex.exp_log fun h => hn i ?_
    have : α i = 0 := Subtype.ext h
    rw [← he, this, map_zero]

open MvPolynomial

private lemma bad_step [Nonempty I] (z : I → ℂ_[p]) (hz : ∀ i, ‖z i‖ ≤ 1) (k : ℕ)
    (h : ∀ C : ℝ, 0 < C → ∃ H : ℝ, 2 ≤ H ∧ ∃ A : MvPolynomial I ℤ, A ≠ 0 ∧
      A.totalDegree ≤ k ∧ (∀ m, ‖A.coeff m‖ ≤ H) ∧ ‖aeval z A‖ < H ^ (-C))
    (r : ℝ) (hr : 0 < r) :
    ∃ b : ℝ, r ≤ b ∧ ∃ f : Box (cube I (k+1)) → ℤ, f ≠ 0 ∧ f 0 = 0 ∧
      (∀ u, ‖f u‖ ≤ exp b) ∧ ‖(fun i => (f i : ℂ_[p])) ⬝ᵥ pt _ z‖ ≤ exp (-(r*b)) := by
  classical
  let s := 1 + r / Real.log 2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  obtain ⟨H, hH, A, hA, hd, ha, hv⟩ := h (r * s) (by positivity)
  have hH' : 0 < H := by linarith
  have hl := Real.log_le_log (by norm_num) hH
  let i : I := Classical.ofNonempty
  have hdeg : totalDegree (X i * A) ≤ k + 1 := by
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_X, add_comm]
    omega
  let f (u : Box (cube I (k+1))) := coeff u.val (X i * A)
  have hf : poly f = X i * A := poly_coeff_cube hdeg
  refine ⟨s * Real.log H, ?_, f, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s))
    unfold s; rw [add_mul, div_mul_cancel₀ _ h2.ne']
    linarith
  · intro h0
    apply mul_ne_zero (X_ne_zero i) hA
    rw [← hf, h0]
    simp [poly]
  · simp [f, coeff_X_mul_apply]
  · intro u
    have : H ≤ exp (s * Real.log H) := by
      rw [← Real.log_le_iff_le_exp hH']
      exact le_mul_of_one_le_left (by linarith) hs
    unfold f; rw [coeff_X_mul_apply]
    split
    · exact (ha _).trans this
    · rw [norm_zero]; positivity
  · have he : aeval z (poly f) = (fun i => (f i : ℂ_[p])) ⬝ᵥ pt _ z := by
      simpa using! eval₂Hom_poly f (algebraMap ℤ ℂ_[p]) z
    rw [← he, hf, map_mul, aeval_X, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hz i)).trans (hv.le.trans ?_)
    rw [Real.rpow_def_of_pos hH', mul_comm, neg_mul, mul_assoc]

end Trial

theorem localLaw_of_no_trial
    (h : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ ℂ) [NumberField K]
        (I : Type) [Fintype I] [DecidableEq I] (d : I →₀ ℕ) [Nontrivial (Box d)],
        Trial p K d → False) :
    LocalLaw := by
  intro p hp s hs a ha hsmall hind k _
  by_contra! hbad
  have hrad i := (hsmall i).trans_le Trial.radius_le
  have hn (i) : a i ≠ 0 := by
    have := (hrad i).trans (PadicComplex.expRadius_lt_one p)
    intro he; simp [he] at this
  obtain ⟨K, hK, L, tau, he⟩ := Trial.exists_log a ha hn
  let z := PadicComplex.log ∘ a
  have hz (i) : ‖z i‖ < ((p : ℝ) ^ 4)⁻¹ :=
    (PadicComplex.norm_log (hrad i)).trans_lt (hsmall i)
  have hz' (i) : ‖z i‖ ≤ 1 :=
    (hz i).le.trans (Trial.radius_le.trans (PadicComplex.expRadius_lt_one p).le)
  have : NeZero s := ⟨hs.ne'⟩
  choose b hb f hf hf0 hfbd hv using
    (fun m : ℕ => Trial.bad_step z hz' k hbad (m+1) (by positivity))
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine h p K _ (cube _ (k+1)) ⟨L, ?_, z, tau, hz, ?_, b, tendsto_atTop_mono hb hlim,
    f, hf, hf0, hfbd, ?_⟩
  · intro e heq
    apply hind
    simpa only [map_prod, map_zpow₀, he, map_one] using congrArg tau heq
  · intro i; rw [he]; exact PadicComplex.exp_log (hrad i)
  · intro C
    filter_upwards [hlim.eventually (eventually_ge_atTop C)] with m hm
    exact (hv m).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hm
      (le_trans (by positivity) (hb m)))))

end OAI.NumberTheory.Transcendence.PadicLogarithms
