module

public import OAI.NumberTheory.Transcendence.PeriodLemmas.Kummer.LoopAction
import OAI.NumberTheory.Transcendence.Shared.PadicMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Equations for Kummer transport

Adaptations include OAI.NumberTheory.Transcendence.Schanuel.Kummer (analogous for fields),
Shared.ModCyc (standard roots), Deep.Lisse and IteratedPeriods (paths and
Tate character).

Use finite root covers. At level pⁿ, transport one root from x to z,
and compare with the root there; get any lift of the OAI.Analysis.MatrixConnection.discrepancy
to an exponent u in ℤₚ. The sets of possible u are clopen, and
nested by functoriality for power maps. Hence get the unique shift
compatible at all levels. Moving the twists (roots of unity) by
the cyclotomic character gives the composition formula.

`step` abbreviates movement on the cover at one level. We ascribe ℂ
to values as a convenience (also definitional as geometric-point
field elements).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodLemmas.Kummer

open _root_.AlgebraicGeometry Curves Curves.Paths OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter Complex

variable (p : ℕ) [hp : Fact p.Prime]

public lemma tau_period : exp tau = 1 := exp_two_pi_mul_I

public lemma fraction_raise (n : ℕ) (z : ℂ) :
    fraction p n z ^ (p ^ n) = exp z := by
  unfold fraction
  rw [← exp_nat_mul]
  have := hp.out.pos
  rw [Nat.cast_pow, mul_div_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast this.ne'))]

lemma fraction_lower (n : ℕ) (z : ℂ) :
    fraction p (n + 1) z ^ p = fraction p n z := by
  unfold fraction
  rw [← exp_nat_mul]
  congr 1
  have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.pos.ne'
  rw [pow_succ]
  field_simp

omit hp in
public lemma fraction_add (n : ℕ) (z z' : ℂ) :
    fraction p n (z + z') = fraction p n z * fraction p n z' := by
  rw [fraction, add_div, exp_add]; rfl

omit hp in
public lemma fraction_ne (n : ℕ) (z : ℂ) : fraction p n z ≠ 0 :=
  exp_ne_zero _

lemma std_one (n : ℕ) :
    ZMod.stdAddChar (1 : ZMod (p ^ n)) = fraction p n tau := by
  simpa [fraction, tau] using (@ZMod.stdAddChar_coe (p ^ n) _ 1)

lemma std_nat (n k : ℕ) :
    ZMod.stdAddChar (k : ZMod (p ^ n)) = fraction p n tau ^ k := by
  simpa [std_one] using
    ZMod.stdAddChar.map_nsmul_eq_pow k (1 : ZMod (p ^ n))

lemma twist_std (n : ℕ) (u : ℤ_[p]) :
    twist p n u = ZMod.stdAddChar (PadicInt.toZModPow n u) := by
  rw [twist, ← std_nat, ZMod.natCast_zmod_val]

public lemma twist_nat (n k : ℕ) :
    twist p n k = fraction p n tau ^ k := by
  rw [twist_std, map_natCast, std_nat]

public lemma twist_add (n : ℕ) (u v : ℤ_[p]) :
    twist p n (u + v) = twist p n u * twist p n v := by
  rw [twist_std, map_add, AddChar.map_add_eq_mul, twist_std, twist_std]

public lemma twist_zero (n : ℕ) : twist p n 0 = 1 := by
  simpa using twist_nat p n 0

lemma twist_mul (n : ℕ) (u v : ℤ_[p]) :
    twist p n (u * v) = twist p n v ^ (PadicInt.toZModPow n u).val := by
  rw [twist_std, twist_std, ← AddChar.map_nsmul_eq_pow,
    nsmul_eq_mul, ZMod.natCast_zmod_val, map_mul]

lemma twist_continuous (n : ℕ) : Continuous (twist p n) := by
  unfold twist
  exact (continuous_of_discreteTopology (f := fun u : ZMod (p ^ n) =>
    fraction p n tau ^ u.val)).comp (PadicInt.continuous_toZModPow n)

lemma twist_lower (n : ℕ) (u : ℤ_[p]) :
    twist p (n + 1) u ^ p = twist p n u := by
  refine PadicInt.denseRange_natCast.induction_on u
    (isClosed_eq ((twist_continuous ..).pow p) (twist_continuous ..)) fun k => ?_
  rw [twist_nat, twist_nat, pow_right_comm, fraction_lower]

lemma twist_exists (n : ℕ) {z : ℂ} (h : z ^ (p ^ n) = 1) :
    ∃ u, twist p n u = z := by
  have prim := Complex.isPrimitiveRoot_exp (p ^ n) (pow_ne_zero _ hp.out.pos.ne')
  rw [Nat.cast_pow] at prim
  obtain ⟨k, _, hk⟩ := prim.eq_pow_of_pow_eq_one h
  exact ⟨k, (twist_nat ..).trans hk⟩

public lemma twist_ext {u v} (h : ∀ n, twist p n u = twist p n v) : u = v := by
  simp_rw [twist_std] at h
  exact PadicInt.ext_of_toZModPow.mp fun n => ZMod.injective_stdAddChar (h n)

variable {A : Type} [CommRing A] [Algebra ℚ A] [IsDomain A]
  {x z t : (Sp A).pt ℂ} {y : Aˣ} {a b c : ℂ}

public abbrev Log (x : (Sp A).pt ℂ) (y : Aˣ) (a : ℂ) :=
  exp a = x.toRingHom y

section

abbrev step (y : Aˣ) (w : ComplexEtalePath x z) (n : ℕ) (s t : ℂ) :=
  (cover p y n).Moves w s t

lemma step_lower (w : ComplexEtalePath x z) (n : ℕ)
    (h : step p y w (n+1) a b) :
    step p y w n (a ^ p) (b ^ p) :=
  h.pow _ p (pow_succ ..) rfl

lemma forward (ha : Log x y a) (w : ComplexEtalePath x z) (n : ℕ) :
    ∃ t, step p y w n (fraction p n a) t ∧ t ^ (p ^ n) = z.toRingHom y :=
  let r : (cover p y n).Roots (Arch.toGeomPt x) :=
    ⟨_, (fraction_raise p n a).trans ha⟩
  ⟨_, (cover p y n).moves_tr w r, ((cover p y n).tr w r).property⟩

lemma traces (ha : Log x y a) (hb : Log z y b) (w : ComplexEtalePath x z) :
    ∃ u, Traces p y a b w u := by
  let s (n : ℕ) := {u | step p y w n (fraction p n a) (fraction p n b * twist p n u)}
  have lower (n) : s (n+1) ⊆ s n := by
    intro u hu
    have e := step_lower p w n hu
    rwa [mul_pow, twist_lower, fraction_lower, fraction_lower] at e
  have ne (n) : (s n).Nonempty := by
    obtain ⟨d, hd, he⟩ := forward p ha w n
    have ratio : (d / fraction p n b) ^ (p ^ n) = 1 := by
      rw [div_pow, he, fraction_raise, ← hb, div_self (exp_ne_zero _)]
    obtain ⟨u, hu⟩ := twist_exists p n ratio
    refine ⟨u, ?_⟩
    change step p y w n _ _
    rwa [hu, mul_div_cancel₀ _ (fraction_ne p n b)]
  have cl (n) : IsClosed (s n) := by
    exact (isClosed_discrete {k : ZMod (p ^ n) |
      step p y w n (fraction p n a) (fraction p n b * fraction p n tau ^ k.val)}).preimage
        (PadicInt.continuous_toZModPow n)
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s lower ne (cl 0).isCompact cl
  exact ⟨u, Set.mem_iInter.mp hu⟩

public lemma traces_shift (ha : Log x y a) (hb : Log z y b) (w : ComplexEtalePath x z) :
    Traces p y a b w (shift p y a b w) :=
  Classical.epsilon_spec (traces p ha hb w)

public lemma shift_eq {w : ComplexEtalePath x z} {u}
    (h : Traces p y a b w u) : shift p y a b w = u :=
  twist_ext p fun n =>
    mul_left_cancel₀ (fraction_ne p n b)
      ((Classical.epsilon_spec (show ∃ v, Traces p y a b w v from ⟨_, h⟩) n).unique (h n))

end

public lemma twist_pow (n : ℕ) (u : ℤ_[p]) :
    twist p n u ^ (p ^ n) = 1 := by
  rw [twist, pow_right_comm, fraction_raise, tau_period, one_pow]

section
variable [Theory]

lemma step_scale (w : ComplexEtalePath x z) (n : ℕ) (u : ℤ_[p]) :
    step p 1 w n (twist p n u) (twist p n ((scale p w).val * u)) := by
  let P := cover p (1 : Aˣ) n
  let r : P.Roots (Arch.toGeomPt x) :=
    ⟨twist p n u, (twist_pow ..).trans (map_one x.toRingHom).symm⟩
  let f := algebraMap ℚ A
  let v : ComplexEtalePath ((Sp.map f).pt x) ((Sp.map f).pt z) :=
    (EtSite.map _).sendPath w
  have m : (primePowerRoots p n).Moves v (twist p n u) (P.tr w r) :=
    (primePowerRoots p n).moves_base f w (by
      rw [show (primePowerRoots p n).base f = P from EtRoot.ext rfl (map_one f)]
      exact P.moves_tr w r)
  let s : (primePowerRoots p n).Roots (Arch.toGeomPt ((Sp.map f).pt x)) :=
    ⟨twist p n u, (twist_pow ..).trans (map_one ((Sp.map f).pt x).toRingHom).symm⟩
  have e : (P.tr w r).val = (twist p n u : ℂ) ^
      (PadicInt.toZModPow n (scale p w).val).val :=
    (m.eq_tr (t := s) rfl).trans (Theory.roots p n v s)
  rw [twist_mul, ← e]
  exact P.moves_tr w r

public lemma shift_trans (ha : Log x y a) (hb : Log z y b) (hc : Log t y c)
    (v : ComplexEtalePath x z) (w : ComplexEtalePath z t) :
    shift p y a c (v.trans w) =
      shift p y b c w + (scale p w).val * shift p y a b v := by
  refine shift_eq p fun n => ?_
  change step p y _ _ _ _
  rw [twist_add, ← mul_assoc]
  exact (traces_shift p ha hb v n).trans
    ((traces_shift p hb hc w n).mul (step_scale p w n _) _ rfl rfl (mul_one _))

omit [Theory] in
public lemma twist_one (n : ℕ) : twist p n 1 = fraction p n tau := by
  simpa using twist_nat p n 1

public lemma shift_tau (w : ComplexEtalePath x z) :
    shift p 1 tau tau w = (scale p w).val - 1 := by
  refine shift_eq p fun n => ?_
  change step p 1 _ _ _ _
  rw [← twist_one, ← twist_add, add_sub_cancel]
  simpa only [mul_one] using step_scale p w n 1

end

public section

omit [Algebra ℚ A] [IsDomain A] in
lemma zero_log (x : (Sp A).pt ℂ) : Log x 1 0 := by simp [Log]

lemma shift_add {y' : Aˣ} {a' b' : ℂ} (ha : Log x y a) (hb : Log z y b)
    (ha' : Log x y' a') (hb' : Log z y' b') (w : ComplexEtalePath x z) :
    shift p (y * y') (a + a') (b + b') w =
      shift p y a b w + shift p y' a' b' w := by
  refine shift_eq p fun n => ?_
  change step p _ _ _ _ _
  rw [fraction_add, fraction_add, twist_add, mul_mul_mul_comm (fraction p n b)]
  exact (traces_shift p ha hb w n).mul (traces_shift p ha' hb' w n) _ rfl rfl rfl

lemma shift_zero (w : ComplexEtalePath x z) : shift p 1 0 0 w = 0 := by
  simpa using (shift_add p (zero_log x) (zero_log z) (zero_log x) (zero_log z) w).symm

omit [Algebra ℚ A] [IsDomain A] in
lemma Log.zsmul (ha : Log x y a) (m : ℤ) : Log x (y ^ m) (m • a) := by
  rw [Log, zsmul_eq_mul, exp_int_mul, ha]
  change ((Units.map x.toRingHom.toMonoidHom y : ℂˣ) : ℂ) ^ m =
    Units.map x.toRingHom.toMonoidHom (y ^ m)
  rw [map_zpow, Units.val_zpow_eq_zpow_val]

lemma shift_zsmul (ha : Log x y a) (hb : Log z y b) (w : ComplexEtalePath x z) (m : ℤ) :
    shift p (y ^ m) (m • a) (m • b) w = m • shift p y a b w := by
  induction m using Int.induction_on with
  | zero => simp [shift_zero]
  | succ m ih =>
    simp only [zpow_add, zpow_one, add_smul, one_smul]
    exact (shift_add p (ha.zsmul _) (hb.zsmul _) ha hb w).trans (by rw [ih])
  | pred m ih =>
    apply add_right_cancel (b := shift p y a b w)
    rw [← shift_add p (ha.zsmul _) (hb.zsmul _) ha hb]
    simpa [zpow_sub, sub_smul] using ih

omit [Algebra ℚ A] [IsDomain A] in
lemma sum_log {ι : Type} {y : ι → Aˣ} {a : ι → ℂ}
    (ha : ∀ i, Log x (y i) (a i)) (s : Finset ι) :
    Log x (∏ i ∈ s, y i) (∑ i ∈ s, a i) := by
  simp [Log, exp_sum, ha]

lemma shift_sum {ι : Type} {y : ι → Aˣ} {a b : ι → ℂ}
    (ha : ∀ i, Log x (y i) (a i)) (hb : ∀ i, Log z (y i) (b i))
    (w : ComplexEtalePath x z) (s : Finset ι) :
    shift p (∏ i ∈ s, y i) (∑ i ∈ s, a i) (∑ i ∈ s, b i) w =
      ∑ i ∈ s, shift p (y i) (a i) (b i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shift_zero]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [shift_add p (ha i) (hb i) (sum_log ha _) (sum_log hb _), ih]

open CategoryTheory

section Map
variable {B : Type} [CommRing B] [Algebra ℚ B] [IsDomain B]
  (f : B →+* A)

/-- Send arithmetic paths to another scheme. -/
abbrev send {X Y : Scheme.{0}} (g : X ⟶ Y)
    {x z : X.pt ℂ} (w : ComplexEtalePath x z) : ComplexEtalePath (g.pt x) (g.pt z) :=
  (EtSite.map g).sendPath w

lemma shift_send {r : Bˣ} (he : Units.map f.toMonoidHom r = y)
    (ha : Log x y a) (hb : Log z y b) (w : ComplexEtalePath x z) :
    shift p r a b (send (Sp.map f) w) = shift p y a b w := by
  subst y
  apply shift_eq
  intro n
  exact (cover p r n).moves_base f w (traces_shift p ha hb w n)

end Map

lemma shift_field (ha : Log x y a) (hb : Log z y b)
    (g : EtEmbedding (Arch.toGeomPt x) (Arch.toGeomPt z))
    (n : ℕ) :
    (show ℂ →+* ℂ from g.hom) (fraction p n a) =
      fraction p n b * twist p n (shift p y a b g.path) :=
  ((traces_shift p ha hb g.path n).unique (EtRoot.moves_embedding g
    ((fraction_raise ..).trans ha))).symm

/-- An ordinary path with a continuous logarithm has shift zero between
those markings. Lift into continuous functions to witness movement
at each level. -/
lemma shift_walk [EtaleAnFacts] {U : Type} [TopologicalSpace U]
    (f : C(U, (Sp A).pt ℂ)) (g : C(U, ℂ)) (hg : ∀ u, Log (f u) y (g u))
    {u v : U} (w : Curves.πpath u v) :
    shift p y (g u) (g v) (Arch.path f w) = 0 := by
  refine shift_eq p fun n => ?_
  change step p y _ _ _ _
  rw [twist_zero, mul_one]
  let m : A →+* C(U, ℂ) := {
    toFun r := ⟨_, Sp.continuous_toRingHom f.continuous r⟩
    map_one' := ContinuousMap.ext fun z => map_one (f z).toRingHom
    map_zero' := ContinuousMap.ext fun z => map_zero (f z).toRingHom
    map_mul' a b := ContinuousMap.ext fun z => map_mul (f z).toRingHom a b
    map_add' a b := ContinuousMap.ext fun z => map_add (f z).toRingHom a b
  }
  let r : C(U, ℂ) := ⟨fun z => fraction p n (g z), by unfold fraction; fun_prop⟩
  let P := cover p y n
  have hpow : r ^ P.n = m P.t :=
    (ContinuousMap.ext fun z => (fraction_raise ..).trans (hg z))
  let s := P.lift m r hpow
  let h (z : U) : Sol (f z).toRingHom P.Alg :=
    s.map (ContinuousMap.evalAlgHom ℂ ℂ z).toRingHom
  have ev (z) : h z P.root = fraction p n (g z) :=
    congrArg (fun a : C(U, ℂ) => a z) (P.lift_root m r hpow)
  refine ⟨h u, (ev u).symm, ?_⟩
  rw [Arch.path_trSol f w h (fun a => (s a).continuous)]
  exact (ev v).symm

end
end OAI.NumberTheory.Transcendence.PeriodLemmas.Kummer
