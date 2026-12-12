module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Model
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Euler
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.EulerGood
public import OAI.NumberTheory.Transcendence.Modularity.Euler
import OAI.NumberTheory.Transcendence.Modularity.GalEC.Eventually
import OAI.NumberTheory.Transcendence.Modularity.EC.Law
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
# Euler pairs compute elliptic L-series
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open WeierstrassCurve IsLocalRing

variable (W : WeierstrassCurve ℚ)

def pair (q : Nat.Primes) : ℤ × ℤ :=
  localPair ℤ_[q] (W.baseChange ℚ_[q])

-- Also GoodProof.card_residue; not imported here
private lemma card_residue (q : Nat.Primes) :
    Nat.card (ResidueField ℤ_[q]) = q.val :=
  (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _)

variable [W.IsElliptic]

open NumberField IsDedekindDomain Rat.HeightOneSpectrum in
lemma LFunction_eq :
    W.LFunction = euler (fun q => (pair W q).1) (fun q => (pair W q).2) := by
  rw [LFunction, euler_eq _ _ (primesEquiv (R := 𝓞 ℚ))]
  apply congrArg
  ext1 v
  let q := primesEquiv v
  let i := (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let j := (adicCompletion.padicEquiv v).toRingEquiv
  have hc : Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) = q.val :=
    (Nat.card_congr (ResidueField.mapEquiv i).toEquiv).trans (card_residue q)
  have he : (W.baseChange (v.adicCompletion ℚ)).map j.toRingHom = W.baseChange ℚ_[q] :=
    congrArg W.map (show j.toRingHom.comp (algebraMap ℚ _) = algebraMap ℚ ℚ_[q] from
      Subsingleton.elim ..)
  have : (W.baseChange (v.adicCompletion ℚ)).IsElliptic := by unfold baseChange; infer_instance
  have hp := localPair_transport (W.baseChange (v.adicCompletion ℚ)) i j (RingHom.ext
    (adicCompletionIntegers.coe_padicIntEquiv_apply v))
  rw [he] at hp
  rw [localEulerFactor, localPowerSeries, localPolynomial_eq, hc, ← hp]
  simp only [pair, q, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
    Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C, Polynomial.coe_pow]

private lemma eulerCoeff_lin (a : ℤ) (n : ℕ) :
    eulerCoeff a 0 (n + 1) = a * eulerCoeff a 0 n := by
  cases n with
  | zero => simp
  | succ n => rw [eulerCoeff_add_two, zero_mul, sub_zero]

private lemma matches_prime (q : Nat.Primes) (F : WeierstrassCurve ℚ_[q])
    [F.IsMinimal ℤ_[q]] (hi : ∃ v : VariableChange ℚ_[q], v • W.baseChange ℚ_[q] = F) :
    Matches q F (fun n => W.LFunction (q.val ^ n)) := by
  have : (W.baseChange ℚ_[q]).IsElliptic := by unfold baseChange; infer_instance
  have h : pair W q = redPair (F.reduction ℤ_[q]) :=
    (isModel_integralModel _ _ _ hi).localPair_eq
  rw [LFunction_eq]
  simp only [Matches, euler_prime_pow, h]
  refine ⟨fun hg => ?_, fun hs => ?_, fun hm hn => ?_, fun ha => ?_⟩
  · rw [redPair_good _ _ hg, card_residue, eulerCoeff_one]
    exact ⟨rfl, fun n => eulerCoeff_add_two ..⟩
  · rw [redPair_mul _ _ hs.toHasMultiplicativeReduction, ite_eq_left hs]
    suffices ∀ n, eulerCoeff 1 0 n = (1 : ℤ) from fun _ => this _
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [eulerCoeff_lin, ih, one_mul]
  · rw [redPair_mul _ _ hm, ite_eq_right hn]
    intro n
    rw [eulerCoeff_lin]
    exact neg_one_mul _
  · rw [redPair_additive _ _ ha]
    intro n
    rw [eulerCoeff_lin]
    exact zero_mul _

theorem assemblyStepRecipe : EulerRecipe := by
  intro E h
  constructor
  · rw [LFunction_eq]
    exact isMultiplicative_euler ..
  · intro q _ F _ hi
    exact matches_prime E ⟨q,Fact.out⟩ F hi

lemma redPair_trace {q : Nat.Primes} (M : EC ℤ_[q]) :
    redPair (M.toWeierstrassCurve.map (residue ℤ_[q])) = (M.modelTrace, (q.val : ℤ)) := by
  classical
  let R := M.map (residue ℤ_[q])
  change redPair R.toWeierstrassCurve = _
  rw [redPair, ite_eq_left R.isUnit_Δ.ne_zero,
    ← Nat.card_congr R.affineEquiv.toEquiv, card_residue]
  rfl

lemma Gives.pair_eq {q : Nat.Primes} {M : EC ℤ_[q]} {E : EC ℚ} (h : M.Gives E) :
    pair E.toWeierstrassCurve q = (E.a q, (q.val : ℤ)) := by
  have hm : IsModel (E.toWeierstrassCurve.map (algebraMap ℚ ℚ_[q])) M.toWeierstrassCurve :=
    ⟨⟨1, by rw [one_smul]; exact congrArg toWeierstrassCurve h.symm⟩,
      economical_of_semistable _ (.inl M.isUnit_Δ)⟩
  rw [h.a_eq]
  exact hm.localPair_eq.trans (redPair_trace _)

theorem assemblyStepEulerGood : EulerGoodTheory := by
  intro E
  filter_upwards [eventually_gives E] with q h
  refine ⟨h,?_⟩
  obtain ⟨M,hM⟩ := h
  rw [LFunction_eq, euler_prime, hM.pair_eq]

end OAI.NumberTheory.Transcendence.Modularity.EC
