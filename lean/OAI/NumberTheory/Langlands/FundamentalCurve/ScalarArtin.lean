module

public import OAI.NumberTheory.Langlands.FinPlace.PrimeLemmas
public import OAI.NumberTheory.Langlands.ArtinMean
public import OAI.NumberTheory.Langlands.SectorAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
import OAI.NumberTheory.Langlands.LFieldConjugations
import OAI.NumberTheory.Langlands.TimeGroup.ArchLemmas
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# The scalar Artin level

Here and in the orbits proof we take scalar to be the Artin level of
the bottom field; its (singleton) color group may be easier to use than
transitioning further to the level with group Unit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin

open TimeGroup _root_.MeasureTheory

abbrev F : GField := ⊥
abbrev G := F.G
abbrev Z := TimeGroup G
abbrev prime (p : Nat.Primes) : FinPlace F := botPrime p

instance : Subsingleton G where
  allEq g h := by
    have sur : Function.Surjective (algebraMap ℚ F) := by
      let e : ℚ ≃+* F := LField.botEquiv.symm
      rw [show algebraMap ℚ F = e.toRingHom from Subsingleton.elim ..]
      exact e.surjective
    apply AlgEquiv.ext
    intro x
    obtain ⟨q,rfl⟩ := sur x
    exact (g.commutes q).trans (h.commutes q).symm

theorem ext {z w : Z} (h : z.1 = w.1) : z = w :=
  Prod.ext h (Subsingleton.elim ..)

instance : IsMulCommutative Z :=
  ⟨⟨fun z w => ext (mul_comm z.1 w.1)⟩⟩

theorem archMean_eq : archMean F = archLambda 1 := by
  obtain ⟨c,hc⟩ := conjugations_nonempty F
  rw [show c = 1 from Subsingleton.elim ..] at hc
  exact archMean_singleton _ (conjugations_one hc)

instance : Measure.IsOpenPosMeasure (archLambda (1 : G)) := by
  constructor
  rintro s hs ⟨z, hz⟩
  exact (archLambda_pos _ hs hz (.inl (Subsingleton.elim ..))).ne'

variable (p : Nat.Primes)

@[simp] theorem p_prime : (prime p).p = p := p_botPrime p

theorem sector {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
    (e : (B.prime p).Eval) : B.sector p e F = prime p :=
  (botPrime_p _).symm.trans (congrArg botPrime (B.p_sector ..))

theorem isFrobPow (g : G) (j : ℤ) : (prime p).IsFrobPow g j := by
  rw [show g = (prime p).arFrob ℚ ^ j from Subsingleton.elim ..]
  exact (prime p).isFrobPow_arFrob _

theorem pitchWeight_pos (g : G) {j : ℤ} (hj : j ≠ 0) :
    0 < (prime p).pitchWeight j g := by
  rw [FinPlace.pitchWeight_pos, Ne, FinPlace.pitchPoint_eq_one]
  exact ⟨isFrobPow .., fun h => hj h.1⟩

theorem pitchWeight_le (g : G) {j : ℤ} (hj : j ≠ 0) :
    (prime p).pitchWeight j g ≤ logPrime p := by
  rw [(prime p).pitchWeight_of_ne (isFrobPow ..) hj, p_prime]
  have hr : (1 : ℝ) ≤ (prime p).ramIdx ℚ := by
    exact_mod_cast (show 1 ≤ _ from (prime p).ramIdx_pos ℚ)
  exact (div_le_iff₀ (by linarith)).mpr
    (mul_le_mul_of_nonneg_left ((min_le_left ..).trans hr) (logPrime_pos _).le)

variable {H : Type} [Group H] [TopologicalSpace H]

/-- Color projection from any other level. -/
def proj : H →ₜ* G := 1

theorem surjective_proj : Function.Surjective (proj (H := H)) :=
  fun _ => ⟨1,Subsingleton.elim ..⟩

theorem transition {B : Base} (m : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion B.P H) :
    m.Transition (B.artin F) (TimeGroup.map proj) :=
  ⟨TimePreserving.map _, Filter.Eventually.of_forall fun _ _ => ext rfl⟩


/-- Scalar contact measure at a place. -/
def signal : Option Nat.Primes → Measure Z
  | none => archLambda 1
  | some p => (prime p).primeLambda

theorem finite (w) : FiniteOffOne (signal w) := by
  cases w with
  | none => exact finiteOffOne_archLambda _
  | some p => rw [signal]; exact ⟨(prime p).primeLambda_one, fun hc _ => hc.measure_lt_top⟩

instance : Measure.IsOpenPosMeasure (signal none) :=
  inferInstanceAs (Measure.IsOpenPosMeasure (archLambda (1 : G)))

instance : NullSingletonClass (signal none) :=
  inferInstanceAs (NullSingletonClass (archLambda (1 : G)))

theorem time_of_mem_support (z : Z) (hp : z ∈ (signal (some p)).support)
    (hz : 0 < z.1.toAdd) :
    ∃ n : ℕ+, z.1.toAdd = primeTime (p,n) := by
  obtain ⟨⟨j,g,-,rfl⟩,-⟩ := ((prime p).mem_support_primeLambda z).mp hp
  simp only [FinPlace.pitchPoint, p_prime, toAdd_ofAdd] at hz ⊢
  have hj : 0 < j := by
    exact_mod_cast pos_of_mul_pos_left hz (logPrime_pos p).le
  have hj' : (j : ℝ) = j.toNat := by exact_mod_cast (Int.toNat_of_nonneg hj.le).symm
  exact ⟨⟨j.toNat, by omega⟩, congrArg (· * logPrime p) hj'⟩

/-- An open set detecting v and no other prime. -/
theorem open_cell (v : Option Nat.Primes) :
    ∃ U : Set Z, IsOpen U ∧ 1 ∉ U ∧ U.Nonempty ∧
      (∀ p, some p ≠ v → Disjoint U (signal (some p)).support) ∧
      (v ≠ none → ∃ z ∈ U, 0 < signal v {z}) := by
  obtain ⟨z,hz,havoid,hpos⟩ :
      ∃ z : Z, 0 < z.1.toAdd ∧ (∀ m, z.1.toAdd = primeTime m → some m.1 = v) ∧
        (v ≠ none → 0 < signal v {z}) := by
    cases v with
    | none =>
      obtain ⟨r,hr,h⟩ := exists_between (Real.log_pos (by norm_num : (1:ℝ) < 2))
      exact ⟨⟨.ofAdd r,1⟩, hr, fun m e =>
        ((h.trans_le (log_two_le_primeTime m)).ne e).elim, by simp⟩
    | some p =>
      let z := (prime p).pitchPoint 1 1
      have he : z.1.toAdd = primeTime (p,1) := by simp [z, FinPlace.pitchPoint]
      refine ⟨z, he.symm ▸ primeTime_pos (p,1), ?_, fun _ => ?_⟩
      · intro m hm
        rw [primeTime_injective (hm.symm.trans he)]
      · rw [signal, (prime p).primeLambda_singleton]
        exact ENNReal.ofReal_pos.mpr (pitchWeight_pos _ _ one_ne_zero)
  obtain ⟨r,hr⟩ := exists_gt z.1.toAdd
  let bad := primeTime '' {m | primeTime m ≤ r ∧ some m.1 ≠ v}
  have hc : IsClosed bad := (((finite_primeTime_le r).subset (fun _ h => h.1)).image _).isClosed
  let U := {y : Z | y.1.toAdd ∈ Set.Ioo 0 r \ bad}
  have hU : IsOpen U :=
    (isOpen_Ioo.sdiff hc).preimage (by fun_prop)
  have hzU : z ∈ U := ⟨⟨hz,hr⟩,by
    rintro ⟨m,hm,he⟩
    exact hm.2 (havoid m he.symm)⟩
  refine ⟨U,hU, fun h => (lt_irrefl (0:ℝ)) h.1.1, ⟨z,hzU⟩, ?_, fun h => ⟨z,hzU,hpos h⟩⟩
  intro p h
  apply Set.disjoint_left.mpr
  intro y hy hs
  obtain ⟨n,hn⟩ := time_of_mem_support p y hs hy.1.1
  exact hy.2 ⟨(p,n), ⟨hn ▸ hy.1.2.le,h⟩, hn.symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin
