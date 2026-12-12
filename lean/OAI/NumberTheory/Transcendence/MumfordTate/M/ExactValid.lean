module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactReturn
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSync
public import OAI.NumberTheory.Transcendence.Torsion.Realize
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysFacts
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysBase
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Etale
public import OAI.NumberTheory.Transcendence.MumfordTate.G.Comparing
public import OAI.NumberTheory.Transcendence.Groups.RSys.GenericFull

/-!
# Arithmetic lifts and their uniqueness
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)


open AlgebraicGeometry MeasureET ArithKit Site Deep

local notation "ih" => algebraMap ℤ ZHat

variable {B : L.Base} {pp : PP}
  {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {K : IntermediateField ℚ ℂ} [NumberField K]
  {J : Journey B m} {J' : Journey B n}
  {A : Lift B m} {D : Lift B n}

section
omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [NumberField K]

lemma rat_ev (d : Matrix n m B.line.R) {r : Route B} (hx : r.z ∈ K) :
    IsRationalPoint K (d.map r.evR) := by
  intro σ h
  exact congrArg (fun f : B.line.R →+* ℂ => d.map f)
    (Power.ext_R (f := σ.toRingHom.comp r.evR) (by
      rw [RingHom.comp_apply,r.evR_t]; exact h ⟨_,hx⟩))

lemma rat_integral (b : Matrix n m ℤ) : IsRationalPoint ℚ (b.map ic) :=
  isRationalPoint_matrix_iff_range.mpr ⟨b.map iq, icast ..⟩
end

section

variable [pp.Comparing]
  {X : Sys K m} {Y : Sys K n}
  {b d : Matrix n m ℂ}

lemma recovers_hom (x : Geometric pp K X) (y : Geometric pp K Y)
    (rb : IsRationalPoint ℚ b) (rd : IsRationalPoint K d)
    (h : Y.P.val * b = d * X.P.val) :
    X.IsHom Y b := by
  refine ((pp.comparison _ ((sysRule pp K).closed.sum x y)).generic.isHom_iff b).mpr
    ⟨rb,?_⟩
  have : X.dR Y b = d := gl_mul_inv_eq.mpr h
  rwa [this]

lemma recovers_sub (y : Geometric pp K Y)
    (rb : IsRationalPoint ℚ b) (rd : IsRationalPoint K d)
    {Ω : GL m ℂ} (h : Y.P.val * b = d * Ω.val)
    (ib : Function.Injective b.mulVec) (id : Function.Injective d.mulVec) :
    ∃ X : Sys K m, Geometric pp K X ∧ X.P = Ω ∧ X.IsHom Y b := by
  have r : Y.dRSub b.mulVecLin.range = d.mulVecLin.range := msq_glSub_range h.symm
  have u := (y.comparison.generic.isSub_iff _).mpr
    ⟨rb.definedOver_range, by rw [r]; exact rd.definedOver_range⟩
  obtain ⟨X,x,e⟩ := RSys.exists_mono_dR rb rd ib id r u.stable
  exact ⟨X, (sysRule pp K).closed.subquotient y (.of_mono x ib),
    Units.ext (mat_cancel_left id (((X.dR_eq_iff Y).mp e).trans h)), x⟩

end

omit [Fintype n] in
lemma rat_identity {F : Type} [Field F] [Algebra F ℂ] :
    IsRationalPoint F (1 : Matrix n n ℂ) :=
  isRationalPoint_matrix_iff_range.mpr ⟨1, cast_one _⟩

lemma recovers_sys [pp.Comparing] {X Y : Sys K m}
    (x : Geometric pp K X) (y : Geometric pp K Y) (e : X.P = Y.P) : X = Y :=
  RSys.ext e (funext fun i => Units.ext (by
    simpa only [Matrix.one_mul, Matrix.mul_one] using
      (recovers_hom x y rat_identity rat_identity (by simp [e])).comm i))

variable [RealizationKit]

lemma arithmetic_induction [Cover.Clopen] (P : Γ B → Prop)
    (hc : IsClosed {g | P g})
    (hm : ∀ g g', P g → P g' → P (g * g'))
    (ha : ∀ p, P (arch B p))
    (hs : ∀ σ : GK ⊥, P (Return.loop Route.base Return.base_mem σ))
    (g : Γ B) : P g := by
  refine gal_induction B P hc g fun p => hm _ _ (ha p) ?_
  specialize hs ⟨gal B g, by rw [GK_bot]; trivial⟩
  rwa [Return.loop_base] at hs

namespace Lift.Valid

lemma coherent [pp.Comparing] (a : A.Valid pp J) (t : J.Travels) :
    A.Coherent J := by
  constructor
  · intro K _ r hx p
    refine recovers_hom (a.geo ..) (a.geo ..) (rat_integral _) rat_identity ?_
    erw [a.period, a.period, Matrix.one_mul, t]
  · intro K L _ _ h r hx
    exact recovers_sys (a.geo ..) (GeometricAt.base (a.geo ..) h)
      ((a.period ..).trans (a.period K r hx).symm)

lemma continuous (a : A.Valid pp J) :
    Continuous (fun g => (A.rho g).val) := Units.continuous_val.comp a.cont

lemma realize (a : A.Valid pp J) (r hx) (σ : GK K) (ℓ) :
    (A.rho (Return.loop r hx σ)).val.map (ZHat.std ℓ) =
      ((A.fiber K r hx).rho ℓ σ).val := by
  rw [← ((a.geo K r hx).etale.map_val_rhoAdic), a.gal]
  rfl

end Lift.Valid

variable [Cover.Clopen] [pp.Comparing]

namespace Strand.Connects

lemma respects {f : Strand B m n} (h : f.Connects J J')
    (t : J.Travels) (t' : J'.Travels)
    (a : A.Valid pp J) (d : D.Valid pp J') :
    f.Respects A D := by
  have fib (K : IntermediateField ℚ ℂ) [NumberField K] (r hx) :
      (A.fiber K r hx).IsHom (D.fiber K r hx) (f.b.map ic) :=
    recovers_hom (a.geo ..) (d.geo ..) (rat_integral _) (rat_ev f.d hx) (by
      rw [a.period, d.period, h])
  refine ⟨?_, fib⟩
  refine arithmetic_induction _ (isClosed_eq (d.continuous.matrix_mul continuous_const)
    (continuous_const.matrix_mul a.continuous)) ?_ ?_ ?_
  · intro g g' k k'
    rw [_root_.map_mul, _root_.map_mul, Units.val_mul, Units.val_mul, Matrix.mul_assoc, k',
      ← Matrix.mul_assoc, k, Matrix.mul_assoc]
  · intro p
    rw [d.arch, a.arch, ← Matrix.map_mul, ← Matrix.map_mul, h.mon t t']
  · intro σ
    refine ZHat.matrix_eq_of_std fun ℓ => ?_
    rw [Matrix.map_mul, Matrix.map_mul, icast, d.realize, a.realize]
    exact ((fib ..).comm (.et ℓ σ)).symm

lemma morphism {f : Strand B m n} (h : f.Connects J J')
    {N : Potential B m} {N' : Potential B n}
    (t : J.Travels) (t' : J'.Travels)
    (r : J.Runs N) (r' : J'.Runs N')
    (a : A.Valid pp J) (d : D.Valid pp J') :
    f.Morphism J N A J' N' D :=
  ⟨h.mon t t', h, h.horizontal r r', h.respects t t' a d⟩

end Strand.Connects

lemma Lift.Valid.unique {D : Lift B m} (a : A.Valid pp J) (d : D.Valid pp J)
    (t : J.Travels) : A = D := by
  have h : Strand.Connects ⟨1,1⟩ J J := by
    intro r
    simp only [cast_one, Matrix.one_mul, Matrix.mul_one]
  have e : A.rho = D.rho := MonoidHom.ext fun g => Units.ext (by
    simpa only [cast_one, Matrix.one_mul, Matrix.mul_one] using ((h.respects t t a d).et g).symm)
  have f : @A.fiber = @D.fiber := by
    funext K _ r hx
    exact recovers_sys (a.geo ..) (d.geo ..) ((a.period ..).trans (d.period ..).symm)
  cases A
  cases D
  exact Lift.mk.injEq .. |>.mpr ⟨e,f⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
