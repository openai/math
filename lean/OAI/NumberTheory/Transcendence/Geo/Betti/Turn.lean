module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Path
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Log continuation and winding

`genLoop` winds once positively in `ℂˣ`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval

variable {x y z : ℂˣ}

/-- Exponential with values in units. -/
def cexp : C(ℂ,ℂˣ) where
  toFun a := Units.mk0 a.exp a.exp_ne_zero
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr Complex.continuous_exp

lemma cexp_cover : IsCoveringMap cexp := by
  have h : IsCoveringMap (unitsHomeomorphNeZero ∘ cexp) := Complex.isCoveringMap_exp
  simpa [← Function.comp_assoc] using h.homeomorph_comp unitsHomeomorphNeZero.symm

@[simp] lemma coe_cexp (a) : (cexp a : ℂ) = Complex.exp a := rfl

@[simp] lemma cexp_zero : cexp 0 = 1 := Units.ext Complex.exp_zero

lemma cexp_add (a b) : cexp (a+b) = cexp a * cexp b := Units.ext (Complex.exp_add ..)

lemma cexp_sub (a b) : cexp (a-b) = cexp a / cexp b := Units.ext (by simp [Complex.exp_sub])

@[simp] lemma cexp_log (x : ℂˣ) : cexp (Complex.log x) = x := Units.ext (Complex.exp_log x.ne_zero)

lemma cexp_surjective : Function.Surjective cexp := fun x => ⟨_,cexp_log x⟩

instance : PathConnectedSpace ℂˣ := cexp_surjective.pathConnectedSpace cexp.continuous

/-- Continuous log along a path, with principal starting value. -/
def logAlong (p : Path x y) : C(I,ℂ) :=
  cexp_cover.liftPath p.toContinuousMap (Complex.log x) (p.source.trans (cexp_log _).symm)

@[simp] lemma cexp_logAlong (p : Path x y) (t) : cexp (logAlong p t) = p t :=
  congrFun (cexp_cover.liftPath_lifts ..) t

@[simp] lemma logAlong_zero (p : Path x y) : logAlong p 0 = Complex.log x :=
  cexp_cover.liftPath_zero ..

/-- Change of log along a path. -/
def logDelta (p : Path x y) : ℂ := logAlong p 1 - logAlong p 0

lemma cexp_logDelta (p : Path x y) : cexp (logDelta p) = y / x := by
  rw [logDelta, cexp_sub, cexp_logAlong, cexp_logAlong, p.source,p.target]

lemma exp_logDelta (p : Path x y) : Complex.exp (logDelta p) = y / (x : ℂ) := by
  rw [← coe_cexp, cexp_logDelta, Units.val_div_eq_div_val]

lemma logDelta_eq (p : Path x y) (q : I → ℂ) (hq : Continuous q)
    (e : ∀ t, Complex.exp (q t) = (p t : ℂ)) :
    logDelta p = q 1 - q 0 := by
  have h : (fun t => logAlong p t - logAlong p 0) = (fun t => q t - q 0) :=
    cexp_cover.eq_of_comp_eq (by fun_prop) (by fun_prop)
      (funext fun t => by
        have hq (t) : cexp (q t) = p t := Units.ext (e t)
        simp only [Function.comp_apply, cexp_sub, hq, cexp_logAlong]) 0 (by simp)
  exact congrFun h 1

lemma exists_logPath (p : Path x y) {a} (ha : cexp a = x) :
    ∃ r : Path a (a + logDelta p), ∀ t, cexp (r t) = p t := by
  obtain ⟨r,he,h0⟩ := cexp_cover.exists_path_lifts p.toContinuousMap a (p.source.trans ha.symm)
  have hr (t) : cexp (r t) = p t := congrFun he t
  exact ⟨⟨r, h0, by
    rw [logDelta_eq p r r.continuous (fun t => congrArg Units.val (hr t)),h0,add_sub_cancel]
    rfl⟩,hr⟩

lemma logDelta_eq_path (p : Path x y) {a b} (r : Path a b) (h : ∀ t, cexp (r t) = p t) :
    logDelta p = b - a := by
  rw [logDelta_eq p r r.continuous (fun t => congrArg Units.val (h t)),r.source,r.target]

@[simp] lemma logDelta_trans (p : Path x y) (q : Path y z) :
    logDelta (p.trans q) = logDelta p + logDelta q := by
  obtain ⟨a,ha⟩ := cexp_surjective x
  obtain ⟨r,hr⟩ := exists_logPath p ha
  obtain ⟨s,hs⟩ := exists_logPath q (a := a + logDelta p) (by rw [← r.target,hr,p.target])
  rw [logDelta_eq_path _ (r.trans s) (by
    intro t
    rw [Path.trans_apply, Path.trans_apply]
    split
    · rw [hr]
    · rw [hs])]
  abel

@[simp] lemma logDelta_refl : logDelta (.refl x) = 0 :=
  (logDelta_eq_path (.refl x) (.refl (Complex.log x)) (fun _ => cexp_log _)).trans (sub_self _)

lemma homotopic_iff_logDelta {p q : Path x y} :
    p.Homotopic q ↔ logDelta p = logDelta q := by
  constructor
  · intro h
    rw [logDelta,logDelta,logAlong_zero,logAlong_zero, sub_left_inj]
    exact cexp_cover.liftPath_apply_one_eq_of_homotopicRel h _ _ _
  · intro e
    obtain ⟨a,ha⟩ := cexp_surjective x
    obtain ⟨r,hr⟩ := exists_logPath p ha
    have := exists_logPath q ha
    rw [← e] at this
    obtain ⟨s,hs⟩ := this
    have hb : y = cexp (a + logDelta p) := by rw [← r.target,hr,p.target]
    have h := ((SimplyConnectedSpace.paths_homotopic r s).map cexp).pathCast ha.symm hb
    rw [show ((r.map cexp.continuous).cast ha.symm hb) = p from Path.ext (funext hr),
      show ((s.map cexp.continuous).cast ha.symm hb) = q from Path.ext (funext hs)] at h
    exact h

@[simp] lemma logDelta_symm (p : Path x y) : logDelta p.symm = -logDelta p := by
  rw [eq_neg_iff_add_eq_zero, ← logDelta_trans, homotopic_iff_logDelta.mp
    (Path.Homotopic.symm_trans p), logDelta_refl]

/-- Exponential path, given a logarithm of the ratio. -/
def ofLog (x y : ℂˣ) (l : ℂ) (h : l.exp = y / (x : ℂ)) : Path x y where
  toFun t := x * cexp (l * (t : ℝ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    have e : cexp l = y / x := Units.ext (by rw [Units.val_div_eq_div_val]; exact h)
    simp [e]

@[simp] lemma ofLog_apply (l : ℂ) h t : ofLog x y l h t = x * cexp (l * (t : ℝ)) := rfl

@[simp] lemma logDelta_ofLog (l : ℂ) h : logDelta (ofLog x y l h) = l := by
  rw [logDelta_eq _ (fun t => Complex.log x + l * (t : ℝ)) (by fun_prop)]
  · simp
  · intro t
    rw [← coe_cexp,cexp_add,cexp_log]; rfl

lemma homotopic_ofLog_iff (p : Path x y) (l : ℂ) h :
    p.Homotopic (ofLog x y l h) ↔ logDelta p = l := by
  rw [homotopic_iff_logDelta,logDelta_ofLog]

/-- Paths up to homotopy are logarithms of the ratio. -/
def logDeltaEquiv (x y : ℂˣ) :
    Path.Homotopic.Quotient x y ≃ {l : ℂ // l.exp = y / (x : ℂ)} where
  toFun := Quotient.lift (fun p => ⟨logDelta p,exp_logDelta p⟩)
    (fun _ _ h => Subtype.ext (homotopic_iff_logDelta.mp h))
  invFun l := ⟦ofLog x y l.val l.property⟧
  left_inv := Quotient.ind (fun p => Eq.symm (Quotient.sound ((homotopic_ofLog_iff p ..).mpr rfl)))
  right_inv _ := Subtype.ext (logDelta_ofLog ..)

local notation "τ" => (2 * (Real.pi : ℂ) * Complex.I)

/-- Positive generator. -/
def genLoop : Path (1 : ℂˣ) 1 :=
  ofLog 1 1 τ (by rw [Complex.exp_two_pi_mul_I]; simp)

lemma genLoop_apply (t) : genLoop t = cexp (τ * (t : ℝ)) := by simp [genLoop]

@[simp] lemma logDelta_genLoop : logDelta genLoop = τ := logDelta_ofLog ..

lemma exists_logDelta_int (p : Path x x) : ∃ n : ℤ, logDelta p = n * τ :=
  Complex.exp_eq_one_iff.mp (by rw [exp_logDelta,div_self x.ne_zero])

/-- Winding number in units. -/
def wind (p : Path x x) : ℤ := (exists_logDelta_int p).choose

lemma logDelta_wind (p : Path x x) : logDelta p = wind p * τ :=
  (exists_logDelta_int p).choose_spec

lemma wind_eq (p : Path x x) (n : ℤ) (h : logDelta p = n * τ) : wind p = n := by
  have nz : τ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  exact_mod_cast mul_right_cancel₀ nz ((logDelta_wind p).symm.trans h)

@[simp] lemma wind_trans (p q : Path x x) : wind (p.trans q) = wind p + wind q := by
  apply wind_eq
  rw [logDelta_trans,logDelta_wind p,logDelta_wind q,Int.cast_add,add_mul]

@[simp] lemma wind_genLoop : wind genLoop = 1 := wind_eq _ _ (by simp)

@[simp] lemma wind_refl : wind (.refl x) = 0 := wind_eq _ _ (by simp)

lemma homotopic_iff_wind {p q : Path x x} : p.Homotopic q ↔ wind p = wind q := by
  rw [homotopic_iff_logDelta]
  exact ⟨fun h => wind_eq _ _ (h.trans (logDelta_wind q)), fun h =>
    (logDelta_wind p).trans (by rw [h, ← logDelta_wind])⟩

def windHom (x : ℂˣ) : Additive (FundamentalGroup ℂˣ x) →+ ℤ where
  toFun u := Quotient.lift wind (fun _ _ h => homotopic_iff_wind.mp h)
    (FundamentalGroup.toPath u.toMul)
  map_zero' := wind_refl
  map_add' := by
    intro u v
    obtain ⟨p,rfl⟩ := loopClass_surjective u
    obtain ⟨q,rfl⟩ := loopClass_surjective v
    exact (wind_trans q p).trans (add_comm ..)

def windEquiv (x : ℂˣ) : Additive (FundamentalGroup ℂˣ x) ≃+ ℤ :=
  AddEquiv.ofBijective (windHom x) (by
    constructor
    · intro u v h
      obtain ⟨p,rfl⟩ := loopClass_surjective u
      obtain ⟨q,rfl⟩ := loopClass_surjective v
      exact Quotient.sound (homotopic_iff_wind.mpr h)
    · intro n
      let p := ofLog x x (n * τ)
        (by rw [Complex.exp_int_mul_two_pi_mul_I,div_self x.ne_zero])
      exact ⟨loopClass p,wind_eq _ _ (logDelta_ofLog ..)⟩)

@[simp] lemma windEquiv_loopClass (p : Path x x) : windEquiv x (loopClass p) = wind p := rfl

lemma loopClass_eq (p : Path (1 : ℂˣ) 1) : loopClass p = wind p • loopClass genLoop := by
  apply (windEquiv 1).injective
  rw [map_zsmul,windEquiv_loopClass,windEquiv_loopClass,wind_genLoop]
  simp

variable {A : Type} [AddCommGroup A]

lemma loopValue_eq_wind (p : Path x x) (a : cohom A ℂˣ 1) :
    loopValue p a = wind p • loopValue genLoop a := by
  let t := PathConnectedSpace.somePath 1 x
  have e : wind ((t.trans p).trans t.symm) = wind p := by
    apply wind_eq
    rw [logDelta_trans,logDelta_trans, logDelta_symm, ← logDelta_wind]
    abel
  rw [← loopValue_conj t p, ← character_class, loopClass_eq, e, map_zsmul, character_class]

theorem loopValue_genLoop_bijective : Function.Bijective (loopValue (A := A) genLoop) := by
  constructor
  · exact fun a b h => loopValue_ext
      (fun _ p => by rw [loopValue_eq_wind p a, loopValue_eq_wind p b,h])
  · intro a
    obtain ⟨b,hb⟩ := (character_bijective (x := (1 : ℂˣ))).2
      ((zmultiplesHom A a).comp (windHom 1))
    refine ⟨b,?_⟩
    rw [← character_class,hb]
    change wind genLoop • a = _
    simp

/-- Cohomology class determined by its value on `genLoop`. -/
def windClass : A ≃+ cohom A ℂˣ 1 :=
  (AddEquiv.ofBijective _ loopValue_genLoop_bijective).symm

@[simp] lemma windClass_symm (a : cohom A ℂˣ 1) :
    windClass.symm a = loopValue genLoop a := rfl

@[simp] lemma genLoop_windClass (a : A) : loopValue genLoop (windClass a) = a :=
  windClass.symm_apply_apply a

@[simp] lemma windClass_genLoop (a : cohom A ℂˣ 1) : windClass (loopValue genLoop a) = a :=
  windClass.apply_symm_apply a

lemma loopValue_windClass (p : Path x x) (a : A) : loopValue p (windClass a) = wind p • a := by
  rw [loopValue_eq_wind, genLoop_windClass]

@[simp] lemma windClass_smul {R : Type} [Ring R] [Module R A] (r : R) (a : A) :
    windClass (r • a) = r • windClass a := by
  apply loopValue_genLoop_bijective.1; simp

@[simp] lemma post_windClass {B : Type} [AddCommGroup B] (f : A →+ B) (a : A) :
    (post ℂˣ f).H 1 (windClass a) = windClass (f a) := by
  apply loopValue_genLoop_bijective.1; simp

@[simp] lemma logDelta_mul {x' y' : ℂˣ} (p : Path x y) (q : Path x' y') :
    logDelta (p.mul q) = logDelta p + logDelta q := by
  rw [logDelta_eq _ (fun t => logAlong p t + logAlong q t) (by fun_prop)]
  · unfold logDelta; abel
  · intro t
    rw [← coe_cexp,cexp_add,cexp_logAlong,cexp_logAlong]; rfl

@[simp] lemma wind_mul (p : Path x x) (q : Path y y) :
    wind (p.mul q) = wind p + wind q := by
  apply wind_eq
  rw [logDelta_mul,logDelta_wind p,logDelta_wind q, Int.cast_add,add_mul]

variable {X : Type} [TopologicalSpace X]

lemma pull_mul_units (f g : C(X,ℂˣ)) (a : cohom A ℂˣ 1) :
    (pull A (f*g)).H 1 a = (pull A f).H 1 a + (pull A g).H 1 a := by
  refine loopValue_ext (fun _ p => ?_)
  rw [map_add,loopValue_pull,loopValue_pull,loopValue_pull]
  let r := p.map f.continuous
  let s := p.map g.continuous
  change loopValue (r.mul s) a = loopValue r a + loopValue s a
  rw [loopValue_eq_wind (r.mul s),loopValue_eq_wind r,loopValue_eq_wind s,
    wind_mul,add_smul]

end OAI.NumberTheory.Transcendence.Betti
