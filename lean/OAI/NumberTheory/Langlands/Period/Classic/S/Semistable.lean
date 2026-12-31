module
public import OAI.NumberTheory.Langlands.Period.Classic.Crystalline
public import OAI.NumberTheory.Langlands.StOps

/-!
# Classical semistable ring and comparison
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Classic

open _root_.OAI.NumberTheory.Langlands.Witt ArithmeticGeometry.Langlands.FF Filter Topology

variable {p : ℕ} [Fact p.Prime]
variable [Theory] [WittData]

variable [Theta] [PeriodRings] [PeriodRingFacts] [PeriodRealization]

open Polynomial hiding C

/-- Classical semistable ring. -/
abbrev S (p : ℕ) [Fact p.Prime] := (C p)[X]

namespace S

open ArithmeticGeometry.Langlands

variable (p)

def incl : C p →ₐ[ℚ_[p]] S p := IsScalarTower.toAlgHom ..


def compare : BSt p →ₐ[ℚ_[p]] S p :=
  (mapAlgHom (C.compare p)).comp
    (((BSt.equiv p).symm.restrictScalars ℚ_[p]).toAlgHom)

def toMer : C p →ₐ[ℚ_[p]] Build.mer p :=
  (C.embed p).codRestrict (Build.mer p).toSubalgebra C.mer

/-- Evaluation in BdR at log([p♭]/p). -/
def embed : S p →ₐ[ℚ_[p]] BdR p :=
  ((aeval (Build.logVar p)).restrictScalars _).comp (mapAlgHom (toMer p))

/-- Monodromy −∂/∂z. -/
def N : Module.End ℚ_[p] (S p) := (-derivative).restrictScalars ℚ_[p]

variable {p}

lemma compare_eval (f) :
    compare p (BSt.eval p f) = f.map (C.compare p) := by
  change mapAlgHom _ ((BSt.equiv p).symm (BSt.equiv p f)) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

lemma compare_cris (x) :
    compare p (algebraMap _ _ x) = incl p (C.compare p x) := by
  rw [← BSt.eval_C,compare_eval,Polynomial.map_C]
  rfl

lemma compare_z : compare p (BSt.z p) = X := by
  rw [← BSt.eval_X,compare_eval,Polynomial.map_X]

lemma embed_incl (x) : embed p (incl p x) = C.embed p x := by
  change aeval _ ((Polynomial.C x).map (toMer p).toRingHom) = _
  rw [Polynomial.map_C,aeval_C]
  rfl

lemma embed_X : embed p X = Build.logVar p := by
  change aeval _ (X.map (toMer p).toRingHom) = _
  rw [Polynomial.map_X,aeval_X]

lemma embed_compare (x) :
    embed p (compare p x) = algebraMap _ _ x := by
  induction x using BSt.induction_on with
  | cris a =>
    rw [compare_cris,embed_incl, ← IsScalarTower.algebraMap_apply]
    rfl
  | z => rw [compare_z,embed_X]; rfl
  | add _ _ h k => simp only [map_add,h,k]
  | mul _ _ h k => simp only [map_mul,h,k]

variable (p) in
lemma embed_injective [TLaws] [Divisors] [Sen.TateH0] : Function.Injective (embed p) :=
  (transcendental_iff_injective.mp Build.transcendental_logVar).comp
    (Polynomial.map_injective (toMer p).toRingHom
      (fun _ _ e => C.embed_injective p (congrArg (fun z : Build.mer p => z.val) e)))

variable (p) in
lemma compare_injective : Function.Injective (compare p) :=
  fun _ _ e => BSt.injective p (by rw [← embed_compare,← embed_compare,e])

lemma N_compare (x : BSt p) :
    N p (compare p x) = compare p (BSt.N p x) := by
  obtain ⟨f,rfl⟩ := (BSt.eval_bijective p).surjective x
  rw [BSt.N_eval,map_neg,compare_eval,compare_eval]
  exact congrArg Neg.neg (derivative_map ..)

@[elab_as_elim] lemma span (x : S p) {P : S p → Prop}
    (base : ∀ x, P (incl p x)) (extra : ∀ x, P (compare p x))
    (add : ∀ x y, P x → P y → P (x+y))
    (mul : ∀ x y, P x → P y → P (x*y)) :
    P x := by
  refine Polynomial.induction_on x base add (fun n a h => ?_)
  rw [pow_succ, ← mul_assoc]
  exact mul _ _ h (by rw [← compare_z]; exact extra _)

/-- Kummer translation. The action is defined through its value on z from
the narrower semistable ring. It agrees with Galois via embed. -/
def act (g : Gp p) : S p →ₐ[ℚ_[p]] S p :=
  aevalTower ((incl p).comp (C.act g)) (compare p (g • BSt.z p))

lemma act_incl (g : Gp p) (x) : act g (incl p x) = incl p (C.act g x) :=
  aevalTower_C ..

lemma act_compare (g : Gp p) (x) :
    act g (compare p x) = compare p (g • x) := by
  induction x using BSt.induction_on with
  | cris a => rw [BSt.smul_cris,compare_cris,compare_cris,act_incl,C.act_compare]
  | z => rw [compare_z,act,aevalTower_X]
  | add _ _ h k => rw [map_add,map_add,h,k,smul_add,map_add]
  | mul _ _ h k => rw [map_mul,map_mul,h,k,smul_mul',map_mul]

lemma embed_act (g : Gp p) (x) :
    embed p (act g x) = g • embed p x := by
  induction x using span with
  | base x => rw [act_incl,embed_incl,embed_incl,C.embed_act]
  | extra x => rw [act_compare,embed_compare,embed_compare,BdR.smul_st]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,smul_add]
  | mul _ _ h k => rw [map_mul,map_mul,h,k,map_mul,smul_mul']

variable [TLaws]

def F (p : ℕ) [Fact p.Prime] : S p →ₐ[ℚ_[p]] S p :=
  aevalTower ((incl p).comp (C.F p)) ((p:S p)*X)

lemma F_incl (x) : F p (incl p x) = incl p (C.F p x) := aevalTower_C ..

lemma F_X : F p X = (p:S p)*X := aevalTower_X ..

lemma F_compare (x) :
    F p (compare p x) = compare p (BSt.phi p x) := by
  induction x using BSt.induction_on with
  | cris a => rw [BSt.phi_cris,compare_cris,compare_cris,F_incl,C.F_compare]
  | z => rw [BSt.phi_z,map_mul,map_natCast,compare_z,F_X]
  | add _ _ h k => simp only [map_add,h,k]
  | mul _ _ h k => simp only [map_mul,h,k]

lemma act_F (g : Gp p) (x) : act g (F p x) = F p (act g x) := by
  induction x using span with
  | base => rw [F_incl,act_incl,act_incl,F_incl,C.act_F]
  | extra => rw [F_compare,act_compare,act_compare,F_compare,BSt.smul_phi]
  | add _ _ h k => simp only [map_add,h,k]
  | mul _ _ h k => simp only [map_mul,h,k]

lemma coeff_F (x : S p) (j : ℕ) :
    (F p x).coeff j = (p:ℚ_[p])^j • C.F p (x.coeff j) := by
  induction x using Polynomial.induction_on' with
  | add _ _ h k => simp only [map_add,coeff_add,h,k,smul_add]
  | monomial n a =>
    rw [coeff_monomial,← C_mul_X_pow_eq_monomial,map_mul]
    change (F p (incl p a) * _).coeff j = _
    rw [F_incl,map_pow,F_X,mul_pow,← mul_assoc]
    rw [← map_natCast (incl p) p, ← map_pow, ← map_mul]
    change (Polynomial.C _ * _).coeff j = _
    rw [C_mul_X_pow_eq_monomial,coeff_monomial]
    split
    · subst n
      rw [Algebra.smul_def,map_pow,map_natCast,mul_comm]
    · rw [map_zero,smul_zero]

variable (p) in
lemma F_injective : Function.Injective (F p) := by
  intro x y e
  apply Polynomial.ext
  intro j
  apply C.F_injective p
  apply smul_right_injective _ (pow_ne_zero j (ne p))
  dsimp only
  rw [← coeff_F,← coeff_F,e]

omit [TLaws] in
lemma compare_range (x : S p)
    (h : ∀ j, x.coeff j ∈ (C.compare p).range) : x ∈ (compare p).range := by
  rw [as_sum_support_C_mul_X_pow x]
  have z : X ∈ (compare p).range := ⟨_,compare_z⟩
  apply sum_mem
  intro j _
  refine mul_mem ?_ (pow_mem z j)
  obtain ⟨a,e⟩ := h j
  exact ⟨_, (compare_cris a).trans (congrArg (incl p) e)⟩

theorem narrow {V : Submodule ℚ_[p] (S p)} (fin : V.FG)
    (h : ∀ x ∈ V, ∃ y ∈ V, F p y = x) (x) (hx : x ∈ V) :
    x ∈ (compare p).range := by
  apply compare_range
  intro j
  let f := (lcoeff (C p) j).restrictScalars ℚ_[p]
  apply C.narrow (fin.map f) _ _ ⟨x,hx,rfl⟩
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨v,hv,rfl⟩ := h w hw
  exact ⟨(p:ℚ_[p])^j • f v,(V.map f).smul_mem _ ⟨v,hv,rfl⟩,
    (map_smul ..).trans (coeff_F v j).symm⟩
