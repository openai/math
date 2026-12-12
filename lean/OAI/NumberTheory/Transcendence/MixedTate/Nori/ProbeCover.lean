module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Probing
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Fiber
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Probes
public import OAI.NumberTheory.Transcendence.Groups.VecDescent

/-! # Probe coverage on homology -/

@[expose] public section
noncomputable section

open Function Module Matrix
open OAI.NumberTheory.Transcendence.Groups

namespace Module.Basis

variable {m n M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  [Fintype m] [Fintype n]

def toQVec (a : Basis m ℚ M) : M →ₗ[ℚ] (m → ℂ) where
  toFun x := vecMap (algebraMap ℚ ℂ) (a.equivFun x)
  map_add' := by intros; rw [map_add, map_add]
  map_smul' := by intros; rw [map_smul, map_smulₛₗ, algebraMap_smul, RingHom.id_apply]

lemma toQVec_eq (a : Basis m ℚ M) (x) :
    a.toQVec x = vecMap (algebraMap ℚ ℂ) (a.equivFun x) := rfl

lemma injective_toQVec (a : Basis m ℚ M) : Function.Injective a.toQVec :=
  (vecMap_injective (algebraMap ℚ ℂ)).comp a.equivFun.injective

lemma isRational_toQVec (a : Basis m ℚ M) (x) :
    IsRationalPoint ℚ (a.toQVec x) :=
  isRationalPoint_vecMap _

lemma exists_toQVec (a : Basis m ℚ M) {y : m → ℂ}
    (h : IsRationalPoint ℚ y) : ∃ x, a.toQVec x = y := by
  obtain ⟨w,rfl⟩ := isRationalPoint_vec_iff.mp h
  obtain ⟨x,rfl⟩ := a.equivFun.surjective w
  exact ⟨x,rfl⟩

lemma mulVec_toQVec [DecidableEq m] (a : Basis m ℚ M) (b : Basis n ℚ N)
    (f : M →ₗ[ℚ] N) (x) :
    LinearMap.toMatrixOver (algebraMap ℚ ℂ) a b f *ᵥ a.toQVec x = b.toQVec (f x) := by
  rw [toQVec_eq, LinearMap.toMatrixOver, ← vecMap_mulVec, LinearMap.toMatrix_mulVec_equivFun]
  rfl

lemma top_of_toQVec (a : Basis m ℚ M) {S : Submodule ℂ (m → ℂ)}
    (h : ∀ x, a.toQVec x ∈ S) : S = ⊤ := by
  refine top_unique (DefinedOver.le_of_rat (K := ℚ) definedOver_univ ?_)
  intro y _ hy
  obtain ⟨x,rfl⟩ := a.exists_toQVec hy
  exact h x

lemma top_dual_of_toQVec [DecidableEq m] (a : Basis m ℚ M) {S : Submodule ℂ (m → ℂ)}
    (h : ∀ x, (∀ f : Dual ℚ M, a.dualBasis.toQVec f ∈ S → f x = 0) → x = 0) :
    S = ⊤ := by
  let T := Submodule.comap a.dualBasis.toQVec (S.restrictScalars ℚ)
  suffices T = ⊤ from a.dualBasis.top_of_toQVec (fun f => show f ∈ T from this.symm ▸ trivial)
  have : Module.Finite ℚ M := Module.Finite.of_basis a
  rw [← Submodule.dualAnnihilator_eq_bot_iff, eq_bot_iff]
  intro y hy
  rw [Submodule.mem_dualAnnihilator] at hy
  obtain ⟨x,rfl⟩ := IsReflexive.bijective_dual_eval'.2 y
  rw [h x hy, map_zero]; exact Submodule.zero_mem _

lemma toMatrixOver_dualMap [DecidableEq m] [DecidableEq n]
    (a : Basis m ℚ M) (b : Basis n ℚ N) (f : M →ₗ[ℚ] N) :
    LinearMap.toMatrixOver (algebraMap ℚ ℂ) b.dualBasis a.dualBasis f.dualMap =
      (LinearMap.toMatrixOver (algebraMap ℚ ℂ) a b f)ᵀ := by
  rw [LinearMap.toMatrixOver, LinearMap.dualMap_def, LinearMap.toMatrix_transpose]; rfl

end Module.Basis

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate

open Cell

variable {X Y : Cell (SchFT qbar)} {m n : Type}
  [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]

abbrev ROne (X : Cell (SchFT qbar)) (m : Type) := X.Frames qbarMap 1 m

lemma isHom_pushOne [NGaugeJumps] (f : X ⟶ Y) (a : ROne X m) (b : ROne Y n) :
    a.nsys.dual.IsHom b.nsys.dual
      (LinearMap.toMatrixOver (algebraMap ℚ ℂ) a.b.dualBasis b.b.dualBasis (pushOne f)) := by
  rw [pushOne, Basis.toMatrixOver_dualMap]
  exact (Frames.isHom_nsys_pull f b a).dual

variable [Frames.Existence]

def eProbe (a : Explorer) : RSys.Probe qbar (Gauge qbarMap) where
  dim := FI.of _
  sys := (a.probe.frames qbarMap 1).nsys.dual
  vec := (a.probe.frames qbarMap 1).b.dualBasis.toQVec a.vec

lemma isRational_eProbe (a : Explorer) : IsRationalPoint ℚ (eProbe a).vec :=
  (a.probe.frames qbarMap 1).b.dualBasis.isRational_toQVec a.vec

variable [NGaugeJumps]
open RSys.Probe SFT

lemma above_eProbe {a c : Explorer} (f : c.probe ⟶ a.probe)
    (h : pushOne f c.vec = a.vec) :
    (eProbe a).Above (eProbe c) := by
  refine ⟨_, isHom_pushOne f (c.probe.frames ..) (a.probe.frames ..), ?_⟩
  exact (Basis.mulVec_toQVec _ _ _ _).trans (congrArg _ h)

lemma directed_eProbe [CurveSlice] : Directed Above eProbe := by
  intro a b
  obtain ⟨c,f,g,hf,hg⟩ := Explorer.jointly a b
  exact ⟨c, above_eProbe f hf, above_eProbe g hg⟩

abbrev ECover : RSys.Pred qbar (Gauge qbarMap) := Covered eProbe

variable [CurveSlice] {U : SchFT qbar}

lemma GoodTarget.cover_mark_nonempty (good : GoodTarget U)
    {I : Type} [Finite I] [Nonempty I] {d : I → sections U}
    (r : ROne (U.markCell d) m) :
    ECover r.nsys.dual := by
  apply r.b.top_dual_of_toQVec
  intro x hx
  apply Explorer.detect good
  intro a f
  apply hx
  rw [← Basis.mulVec_toQVec (a.probe.frames qbarMap 1).b.dualBasis]
  exact mem_hull eProbe (a := a) (isHom_pushOne f (a.probe.frames ..) r)

omit [CurveSlice] [Frames.Existence] in
lemma iso_pullOne (f : X ⟶ Y) (h : Bijective (pullOne f)) (a : ROne X m) (b : ROne Y n) :
    b.nsys.Isomorphic a.nsys :=
  (Frames.isHom_nsys_pull f b a).isomorphic
    ((LinearMap.bijective_toMatrixOver_mulVec ..).mpr h)

omit [CurveSlice] [Frames.Existence] in
lemma iso_forgetMark {I : Type} [Finite I] [Subsingleton I] {d : I → sections U}
    (a : ROne (single U) m) (b : ROne (U.markCell d) n) :
    b.nsys.Isomorphic a.nsys :=
  iso_pullOne _ (bijective_forgetB_mark _ _ _) a b

lemma GoodTarget.cover_single (good : GoodTarget U) (a : ROne (single U) m) :
    ECover a.nsys.dual := by
  obtain ⟨u⟩ := good.point
  exact (good.cover_mark_nonempty (d := fun _ : Unit => u) (Cell.frames ..)).iso
    (iso_forgetMark a _).dual

lemma GoodTarget.cover_mark (good : GoodTarget U) {I : Type} [Finite I] {d : I → sections U}
    (r : ROne (U.markCell d) m) :
    ECover r.nsys.dual := by
  rcases isEmpty_or_nonempty I with h | h
  · exact (good.cover_single (Cell.frames ..)).iso (iso_forgetMark _ r).symm.dual
  · exact good.cover_mark_nonempty _

lemma cover_eProbe (a : Explorer) : ECover (eProbe a).sys :=
  a.target.cover_mark (a.probe.frames ..)

end OAI.NumberTheory.Transcendence.MixedTate
