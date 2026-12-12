module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TaylorExpansion
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.LiftsAndFrames
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Strictness
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative
public import Mathlib.LinearAlgebra.Projection
import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Cov
import OAI.Algebra.PowerSeries.Derivation

/-!
# Rolling flags

For *Arithmetic estimates* L19535. Proof for sound systems: using the formal
initial value problem and base compatibility in Roll; analytic
comparison in FieldRecovery.

Some projector helpers to start:
compare OAI.NumberTheory.Transcendence.MumfordTate.Spec.V.Flag (`Projects`; conjugation below adapted from
its `Projects.map`), and Groups.VecSpan for extending scalars.
Here, general rings, using LinearMap.IsProj.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Matrix FormalFlags PowerSeries
open scoped LaurentSeries

-- Guard defeq.
set_option maxHeartbeats 30000

section

variable {R S n : Type} [CommRing R] [CommRing S] [Fintype n]

@[expose] def ProjectsOntoStep (P : Matrix n n R) (V : Submodule R (n → R)) : Prop :=
  LinearMap.IsProj V P.mulVecLin

namespace ProjectsOntoStep

variable {P : Matrix n n R} {V : Submodule R (n → R)}

lemma of_idem (h : IsIdempotentElem P) : ProjectsOntoStep P P.mulVecLin.range := by
  classical
  exact (LinearMap.isProj_range_iff_isIdempotentElem _).mpr (h.map Matrix.toLinAlgEquiv')

lemma idem (h : ProjectsOntoStep P V) : IsIdempotentElem P := by
  classical
  apply Matrix.toLinAlgEquiv'.injective
  rw [_root_.map_mul]
  exact h.isIdempotentElem.eq

lemma mem (h : ProjectsOntoStep P V) (x : n → R) : x ∈ V ↔ P *ᵥ x = x :=
  h.mem_iff_map_id

lemma cong [DecidableEq n] (h : ProjectsOntoStep P V) {T U : Matrix n n R} (e : U * T = 1) :
    ProjectsOntoStep (T * P * U) (V.map T.mulVecLin) where
  map_mem x := by
    rw [mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec]
    exact ⟨_, h.map_mem _, rfl⟩
  map_id x hx := by
    obtain ⟨y,hy,rfl⟩ := hx
    change _ *ᵥ T *ᵥ y = _
    rw [mulVec_mulVec, Matrix.mul_assoc, e, Matrix.mul_one, ← mulVec_mulVec, (h.mem _).mp hy]
    rfl

lemma extend (h : ProjectsOntoStep P V) (f : R →+* S) :
    ProjectsOntoStep (P.map f) (Submodule.span S ((fun x => f ∘ x) '' V)) := by
  classical
  -- Groups.vecMap, here over rings
  let g : (n → R) →ₛₗ[f] (n → S) :=
    { toFun := fun x => f ∘ x
      map_add' := fun _ _ => funext fun _ => _root_.map_add f _ _
      map_smul' := fun _ _ => funext fun _ => _root_.map_mul f _ _ }
  have he := of_idem (P := P.map f) (h.idem.map f.mapMatrix)
  change ProjectsOntoStep _ (V.spanMap g)
  rw [← h.range, range_mulVecLin, Submodule.spanMap_span_range]
  rw [range_mulVecLin] at he
  exact he

lemma via_mem {f : R →+* S} {W : Submodule S (n → S)}
    (k : ProjectsOntoStep (P.map f) W) (x : n → R) :
    f ∘ x ∈ W ↔ f ∘ (P *ᵥ x) = f ∘ x := by
  rw [k.mem, show f ∘ (P *ᵥ x) = _ from funext (f.map_mulVec P x)]

lemma injective (h : ProjectsOntoStep P V) {f : R →+* S} {W : Submodule S (n → S)}
    (k : ProjectsOntoStep (P.map f) W) (hf : Function.Injective f) (x : n → R) :
    f ∘ x ∈ W ↔ x ∈ V := by
  rw [via_mem k, h.mem, hf.comp_left.eq_iff]

lemma surjective (h : ProjectsOntoStep P V) {f : R →+* S} {W : Submodule S (n → S)}
    (k : ProjectsOntoStep (P.map f) W) (hf : Function.Surjective f) (y : n → S) :
    (∃ x ∈ V, f ∘ x = y) ↔ y ∈ W := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [via_mem k, (h.mem _).mp hx]
  · obtain ⟨x,rfl⟩ := hf.comp_left y
    rw [via_mem k]
    exact fun hx => ⟨_, h.map_mem _, hx⟩

end ProjectsOntoStep
end

/-! ## Transport and first properties -/

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ} {D : Desk K}
  {m n : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {H J : Hall} {R S : Type} [CommRing R] [CommRing S]

namespace Panel

variable {X : Panel p H n}

/-- Filtered spaces in a changed frame. -/
@[expose] def slide (X : Panel p H n) (x : H.A →+* R) (T : Matrix n n R) :=
  (X.dFlag x).map T

lemma Projector.projectsOntoStep [AlgebraicFlagLaws] (hX : X.Sound) {i P} (h : X.Projector i P)
    (x : H.A →+* R) : ProjectsOntoStep (P.map x) (X.dFlag x i) := by
  rw [(AlgebraicFlagLaws.gleam hX).projector x h]
  exact ProjectsOntoStep.of_idem (h.idem.map x.mapMatrix)

lemma projectsOntoStep_slide (hX : X.Sound) (x : H.A →+* R) {T : Matrix n n R}
    (t : IsUnit T) (f : R →+* S) (i) :
    ∃ P, ProjectsOntoStep P (X.slide x T i) ∧ ProjectsOntoStep (P.map f) (X.slide (f.comp x) (T.map f) i) := by
  -- directly for epsilon; no AlgebraicFlagLaws dependency here
  let Q := Classical.epsilon (X.Projector i)
  have q := Classical.epsilon_spec (hX.alg i)
  have h₁ : ProjectsOntoStep (Q.map x) (X.dFlag x i) := .of_idem (q.idem.map x.mapMatrix)
  have h₂ : ProjectsOntoStep (Q.map (f.comp x)) (X.dFlag (f.comp x) i) :=
    .of_idem (q.idem.map (f.comp x).mapMatrix)
  have u : _ * T = 1 := t.unit.inv_mul
  refine ⟨_, h₁.cong u, ?_⟩
  rw [Matrix.map_mul, Matrix.map_mul]
  exact h₂.cong (by rw [← Matrix.map_mul, u]; simp)

/-- The Laurent flag along an arc is unique. -/
lemma arcFlag (X : Panel p H n) (r : H.A →+* K⟦X⟧) :
    ∃! F, X.ArcFlag r F := by
  obtain ⟨T,h,u⟩ := X.roll r
  refine ⟨_, ⟨T,h,rfl⟩, ?_⟩
  rintro _ ⟨T',h',rfl⟩
  rw [u _ h']

namespace ArcFlag

variable {r : H.A →+* K⟦X⟧} {T : Matrix n n K⟦X⟧} {F : ModuleFlag K⸨X⸩ n}

lemma eq (h : X.ArcFlag r F) (t : X.Roll r T) :
    F = X.slide ((algebraMap _ _).comp r) (T.map (algebraMap _ _)) :=
  (X.arcFlag r).unique h ⟨_,t,rfl⟩

lemma flits (h : X.ArcFlag r F) (t : X.Roll r T) (hX : X.Sound) (i) :
    ∃ P, ProjectsOntoStep P (X.slide r T i) ∧ ProjectsOntoStep (P.map (algebraMap _ _)) (F i) := by
  rw [h.eq t]
  exact projectsOntoStep_slide hX r t.unit _ i

lemma integral (h : X.ArcFlag r F) (t : X.Roll r T) (hX : X.Sound) :
    F.integral = X.slide r T := by
  ext i x
  obtain ⟨_,a,b⟩ := h.flits t hX i
  exact a.injective b (IsFractionRing.injective _ _) x

lemma extend (h : X.ArcFlag r F) (hX : X.Sound) (i) :
    F i = Submodule.span K⸨X⸩ (latticeCoord '' (F.integral i)) := by
  obtain ⟨T,t⟩ := (X.roll r).exists
  obtain ⟨_,a,b⟩ := h.flits t hX i
  have e : (latticeCoord : (n → K⟦X⟧) → n → K⸨X⸩) =
      fun x => algebraMap K⟦X⟧ K⸨X⸩ ∘ x := rfl
  rw [h.integral t hX,e]
  exact b.submodule_unique (a.extend (algebraMap _ _))

end ArcFlag

lemma slide_one (X : Panel p H n) (x : H.A →+* R) :
    X.slide x 1 = X.dFlag x :=
  ModuleFlag.map_one_mat _

lemma ArcFlag.sp {r : H.A →+* K⟦X⟧} {F}
    (h : X.ArcFlag r F) (hX : X.Sound) :
    F.sp = X.dFlag (constantCoeff.comp r) := by
  obtain ⟨T,t⟩ := (X.roll r).exists
  funext i
  obtain ⟨P,a,b⟩ := projectsOntoStep_slide hX r t.unit constantCoeff i
  rw [t.init, slide_one] at b
  have c (x : n → K⟦X⟧) : centerCoord x = constantCoeff ∘ x :=
    funext (centerCoord_apply x)
  ext y
  change (∃ x ∈ F.integral i, centerCoord x = y) ↔ _
  rw [h.integral t hX]
  simp_rw [c]
  exact a.surjective b constantCoeff_surj y

lemma good_slide [AlgebraicFlagLaws] (hX : X.Sound) (x : H.A →+* R) {T}
    (t : IsUnit T) : (X.slide x T).Good :=
  ((AlgebraicFlagLaws.gleam hX).good x).map (mulVec_surjective_iff_isUnit.mpr t)

lemma ArcFlag.good [AlgebraicFlagLaws] {r : H.A →+* K⟦X⟧} {F}
    (h : X.ArcFlag r F) (hX : X.Sound) : F.Good := by
  obtain ⟨T,t⟩ := (X.roll r).exists
  rw [h.eq t]
  exact good_slide hX _ (t.unit.map (algebraMap _ _).mapMatrix)

end Panel

namespace PointedArc

variable {S : PointedArc D} {X : Panel p S.J n} {F : ModuleFlag K⸨X⸩ n}

lemma HasArcFlag.arc {r} (h : S.HasArcFlag X F) (hr : S.Formal r) :
    X.ArcFlag r F :=
  let ⟨_,hs,a⟩ := h; hs.unique hr ▸ a

lemma hasArcFlag (S : PointedArc D) (X : Panel p S.J n) :
    ∃! F, S.HasArcFlag X F := by
  obtain ⟨r,hr⟩ := S.formal.exists
  obtain ⟨F,h,u⟩ := X.arcFlag r
  exact ⟨F, ⟨r,hr,h⟩, fun _ e => u _ (e.arc hr)⟩

end PointedArc

/-! ## Connection compatibility and Crest -/

namespace Panel

section

variable [Algebra ℚ R] [Algebra ℚ S]
  {X : Panel 2 H n} {x : H.A →+* R} {T A} {d : Derivation ℚ R R}

lemma Lit.carries (hX : X.Lit)
    (h : T.map d + A * T = T * X.matrix x d) :
    X.Carries x T (X.slide x T) d A where
  compat := h
  griff i v hv := by
    obtain ⟨w,hw,rfl⟩ := hv
    rw [add_comm] at h
    exact ⟨_, hX.griff x d i w hw, (cov_mulVec h w).symm⟩

lemma Carries.extend (c : X.Carries x T (X.slide x T) d A) (hX : X.Lit)
    (f : R →+* S) (e : Derivation ℚ S S) (h : ∀ a, e (f a) = f (d a)) :
    X.Carries (f.comp x) (T.map f) (X.slide (f.comp x) (T.map f)) e (A.map f) := by
  apply hX.carries
  have he : (T.map f).map e = (T.map d).map f := Matrix.ext fun _ _ => h _
  rw [he, ← Roll.matrix_comm X x f d e (fun a => (h a).symm),
    ← Matrix.map_mul, ← Matrix.map_mul, ← c.compat]
  ext; simp only [Matrix.add_apply, Matrix.map_apply, _root_.map_add]

end

omit [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] in
lemma castL_eq (M : Matrix n m K) :
    castL M = (M.map C).map (algebraMap _ _) :=
  Matrix.ext fun _ _ => IsScalarTower.algebraMap_apply K K⟦X⟧ K⸨X⸩ _

end Panel

namespace PointedArc

open OAI.Algebra.PowerSeries

-- Guard relaxed a bit here (several fields together).
set_option maxHeartbeats 50000 in
lemma stable [AlgebraicFlagLaws] [FilteredConnections]
    {S : PointedArc D} {X : Panel 2 S.J n} (hX : X.Sound)
    {r T F} (hr : S.Formal r) (t : X.Roll r T) (h : S.HasArcFlag X F) :
    S.Stable X r T F := by
  have lit := FilteredConnections.lit hX
  have a := h.arc hr
  have ds : X.Carries r T (X.slide r T) ((derivative (R := K)).restrictScalars ℚ) 0 := by
    apply lit.carries
    rw [Matrix.zero_mul, add_zero]
    exact t.ode
  have bas (d : Derivation ℚ K K) (δ : Derivation ℚ K⟦X⟧ K⟦X⟧)
      (hd : ∀ u i, coeff i (δ u) = d (coeff i u)) :
      X.Carries r T (X.slide r T) δ (((X.pull S.sect).matrix D.val d).map C) := by
    rw [Panel.pull_matrix hX, ← hr.init]
    have e : δ = coeffDeriv d := by
      ext
      rw [hd, OAI.Algebra.PowerSeries.coeff_coeffDeriv]
    rw [e]
    exact lit.carries (t.base lit _ _ (OAI.Algebra.PowerSeries.constantCoeff_coeffDeriv d) (OAI.Algebra.PowerSeries.derivative_coeffDeriv d))
  have sp : F.sp = _ := a.sp hX
  rw [hr.init, ← (AlgebraicFlagLaws.gleam hX).pull] at sp
  refine
    { unit := t.unit
      from_arc := a.integral t hX
      extend := a.extend hX
      sp := sp
      good := a.good hX
      good_int := (a.good hX).integral
      dsA := by rw [a.integral t hX]; exact ds
      dsL := ?_
      baseA := by rw [a.integral t hX]; exact bas
      baseL := ?_ }
  · intro δ hd
    rw [a.eq t]
    have s := ds.extend lit (algebraMap _ _) δ hd
    rwa [Matrix.map_zero _ (_root_.map_zero _)] at s
  · intro d δ ε hd he
    rw [a.eq t, Panel.castL_eq]
    exact (bas d δ hd).extend lit (algebraMap _ _) ε he

lemma transport [AlgebraicFlagLaws] [FilteredConnections] [Wake] [Ripple]
    {S : PointedArc D} {X : Panel 2 S.J n} (hX : X.Sound) : S.Transport X where
  formal := S.formal
  roll _ := X.roll _
  flag := S.hasArcFlag X
  taylor_formal := Formal.reads
  taylor_roll := Formal.reads_roll hX
  stable := stable hX

end PointedArc

theorem Crest.of_prerequisites [AlgebraicFlagLaws] [FilteredConnections] [Wake] [Ripple] : Crest where
  transport _ := PointedArc.transport

/-! ## Change of base and refinement -/

namespace Panel

variable {X : Panel p H m} {Y : Panel p H n}

lemma roll_pull [Algebra ℚ R] (hX : X.Sound) (f : Pass J H)
    {x : J.A →+* R⟦X⟧} {T} :
    (X.pull f).Roll x T ↔ X.Roll (x.comp f.ψ) T :=
  ⟨fun h => ⟨h.init, by rw [← pull_matrix hX]; exact h.ode⟩,
   fun h => ⟨h.init, by rw [pull_matrix hX]; exact h.ode⟩⟩

lemma arcFlag_pull [AlgebraicFlagLaws] (hX : X.Sound) (f : Pass J H)
    {r : J.A →+* K⟦X⟧} {F : ModuleFlag K⸨X⸩ m} :
    (X.pull f).ArcFlag r F ↔ X.ArcFlag (r.comp f.ψ) F := by
  simp only [ArcFlag, roll_pull hX, (AlgebraicFlagLaws.gleam hX).pull, RingHom.comp_assoc]

end Panel

namespace PointedArc.Amplifies

variable {D' : Desk K} {h : D ≤ D'} {S : PointedArc D} {S' : PointedArc D'}
  (a : S.Amplifies S' (Desk.arrow h))

lemma formal {r} (hr : S'.Formal r) : S.Formal (r.comp a.g.ψ) where
  init := by
    rw [← RingHom.comp_assoc, hr.init, RingHom.comp_assoc]
    change D'.val.comp (a.g.comp S'.sect).ψ = _
    rw [a.sect]
    change D'.val.comp ((Desk.arrow h).ψ.comp S.sect.ψ) = _
    rw [← RingHom.comp_assoc, Desk.val_comp]
  base := by
    change (r.comp (S.base.comp a.g).ψ) = _
    rw [a.base]
    change (r.comp S'.base.ψ).comp (Desk.arrow h).ψ = _
    rw [hr.base, RingHom.comp_assoc, Desk.val_comp]
  tip := by rw [RingHom.comp_apply, a.tip, hr.tip]

lemma arcFlag [AlgebraicFlagLaws] {X : Panel p S.J n} {F : ModuleFlag K⸨X⸩ n} (hX : X.Sound)
    (h : S.HasArcFlag X F) : S'.HasArcFlag (X.pull a.g) F := by
  obtain ⟨r,hr⟩ := S'.formal.exists
  exact ⟨r,hr,(Panel.arcFlag_pull hX _).mpr (h.arc (a.formal hr))⟩

end PointedArc.Amplifies

/-! ## Change of frame -/

namespace Panel.Map

variable {X : Panel p H m} {Y : Panel p H n}

lemma roll [Algebra ℚ R] (f : X.Map Y)
    (hX : X.Sound) (hY : Y.Sound)
    {x : H.A →+* R⟦X⟧} {T U} (t : X.Roll x T) (u : Y.Roll x U) :
    (f.dR.map (constantCoeff.comp x)).map C * T = U * f.dR.map x := by
  refine IVP.unique (t.pre _) ?_ ?_
  · have e := f.commutes hX hY x ((derivative (R := R)).restrictScalars ℚ)
    rw [Roll.dprod, u.ode, Matrix.mul_assoc, ← Matrix.mul_add, Matrix.mul_assoc]
    exact congrArg (U * ·) e
  · rw [Matrix.map_mul, Matrix.map_mul, t.init, u.init, Matrix.mul_one, Matrix.one_mul]
    exact Matrix.ext fun _ _ => constantCoeff_C _

lemma slide_epi [ModelStrictness] (f : X.Map Y)
    (hX : X.Sound) (hY : Y.Sound) (e : f.Epi)
    {x : H.A →+* R} {T U M} (h : M * T = U * f.dR.map x) :
    (X.slide x T).map M = Y.slide x U := by
  rw [slide, ← ModuleFlag.map_mul_mat, h, ModuleFlag.map_mul_mat, ← (ModelStrictness.crisp f hX hY).epi x e]
  rfl

end Panel.Map

theorem FourierArray.of_prerequisites [ModelStrictness] : FourierArray := by
  intro K _ D m n _ _ _ _ S X Y f hX hY _ e M
  constructor
  · intro r T U hr t u
    have h := f.roll hX hY t u
    rw [hr.init] at h
    exact h
  intro F G h k
  obtain ⟨r,hr⟩ := S.formal.exists
  obtain ⟨T,t⟩ := (X.roll r).exists
  obtain ⟨U,u⟩ := (Y.roll r).exists
  have q := f.roll hX hY t u
  rw [hr.init] at q
  constructor
  · rw [(h.arc hr).integral t hX, (k.arc hr).integral u hY]
    exact f.slide_epi hX hY e q
  · rw [(h.arc hr).eq t, (k.arc hr).eq u]
    apply f.slide_epi hX hY e
    rw [Panel.castL_eq, ← Matrix.map_mul, q, Matrix.map_mul]
    rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
