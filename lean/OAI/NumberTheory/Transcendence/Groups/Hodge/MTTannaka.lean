module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.MTStatement
public import OAI.NumberTheory.Transcendence.Groups.RSys.Tannaka

/-!
# MT as the Tannaka group

Using `M.sys`: this realizes the category inside comparison systems
(over ⊤). Passing between MHS and this system model preserves all the
matrices of tensor automorphisms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.MHS

open Matrix
open RSys.Pred

namespace MTAut

variable {n i j : Type} [DecidableEq n] [Fintype n]
  [DecidableEq i] [Fintype i] [DecidableEq j] [Fintype j]
variable {M : MHS n} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Restrict to systems directly coming from MHS. -/
def ofSystem (g : M.sys.Principal.BettiAut R) : M.MTAut R where
  atObj A h := g.atObj A.sys h.sys
  unit := by
    have ht (X : RSys ⊤ HT Unit) (e : X = RSys.unit ⊤ HT) (h) :
        g.atObj X h = 1 := by
      subst X
      exact g.unit _
    exact ht _ unit_sys _
  tens A B hA hB := by
    have ht (X) (e : X = A.sys.tens B.sys) (h) :
        g.atObj X h = glTens (g.atObj _ hA.sys, g.atObj _ hB.sys) := by
      subst X
      exact g.tens A.sys B.sys hA.sys hB.sys _
    exact ht _ (tens_sys A B) _
  natural f hf hA hB := by
    simpa only [RSys.Coordinates.read_betti, matOver_map] using
      g.natural (sys_isHom.mpr hf) hA.sys hB.sys

variable (g : M.MTAut R)

/-- Component indexed by a system. -/
def atSystem (X : RSys ⊤ HT i) (h : X.GeneratedBy M.sys) : GL i R :=
  g.atObj _ h.generatedBy_mhs

lemma atSystem_eq {X : RSys ⊤ HT i} (h : X.GeneratedBy M.sys)
    {A : MHS i} (hx : X.HasMHS id A) (ha : A.GeneratedBy M) :
    g.atSystem X h = g.atObj A ha := by
  have e := hx.unique h.isMHS_sys.hasMHS
  subst A
  rfl

lemma atSystem_unit (h) : g.atSystem (RSys.unit ⊤ HT) h = 1 := by
  have hx : (RSys.unit ⊤ HT).HasMHS id MHS.unit :=
    unit_sys ▸ MHS.unit.sys_hasMHS
  exact (g.atSystem_eq h hx (unit_generatedBy M)).trans g.unit

lemma atSystem_tens (X : RSys ⊤ HT i) (Y : RSys ⊤ HT j) hx hy h :
    g.atSystem (X.tens Y) h = glTens (g.atSystem X hx, g.atSystem Y hy) :=
  (g.atSystem_eq h (hx.isMHS_sys.hasMHS.tens hy.isMHS_sys.hasMHS)
    (hx.generatedBy_mhs.tens hy.generatedBy_mhs)).trans (g.tens ..)

/-- Extend to systems. -/
def toSystem : M.sys.Principal.BettiAut R where
  atObj := g.atSystem
  unit := g.atSystem_unit
  tens := g.atSystem_tens
  natural {_ _ _ _ _ _ X Y f} hf hx hy := by
    have hx : X.GeneratedBy M.sys := hx
    have hy : Y.GeneratedBy M.sys := hy
    obtain ⟨f, rfl⟩ := isRationalPoint_matrix_iff_range.mp hf.rat
    rw [RSys.Coordinates.read_betti, matOver_map]
    exact g.natural f (hf.toMHS hx.isMHS_sys.hasMHS hy.isMHS_sys.hasMHS)
      hx.generatedBy_mhs hy.generatedBy_mhs

lemma eval_toSystem : g.toSystem.evalGenerator = M.mtEval R g :=
  g.atSystem_eq (.refl _) M.sys_hasMHS (.refl _)

lemma ext {g g' : M.MTAut R}
    (h : ∀ {i : Type} [DecidableEq i] [Fintype i] (A : MHS i) hA,
      g.atObj A hA = g'.atObj A hA) : g = g' := by
  cases g; cases g'
  congr
  funext _ _ _ A hA
  exact h A hA

lemma ofSystem_toSystem : ofSystem g.toSystem = g :=
  ext fun A hA => g.atSystem_eq hA.sys A.sys_hasMHS hA

lemma toSystem_ofSystem (g : M.sys.Principal.BettiAut R) :
    (ofSystem g).toSystem = g :=
  TensorIso.injective_evalGenerator M.sys (eval_toSystem (ofSystem g))

variable (M R)

/-- Identification with automorphisms in the system model. -/
def systemEquiv : M.MTAut R ≃ M.sys.Principal.BettiAut R where
  toFun := toSystem
  invFun := ofSystem
  left_inv := ofSystem_toSystem
  right_inv := toSystem_ofSystem

open TensorIso

lemma eval_eq :
    M.mtEval R = (evalGenerator : M.sys.Principal.BettiAut R → _) ∘ systemEquiv M R :=
  funext fun g => g.eval_toSystem.symm

lemma injective_eval : Function.Injective (M.mtEval R) := by
  rw [eval_eq]
  exact (injective_evalGenerator M.sys).comp (systemEquiv M R).injective

lemma range_eval :
    Set.range (M.mtEval R) = modelPoints ℚ M.mt R := by
  rw [eval_eq, Set.range_comp, Equiv.range_eq_univ, Set.image_univ,
    range_evalGenerator_betti, M.sys_group]

lemma range_eval_complex :
    Set.range (M.mtEval ℂ) = M.mt := by
  rw [range_eval, M.zClosed_mt.modelPoints_complex M.definedOver_mt]

instance : Group (M.MTAut R) := (systemEquiv M R).group

variable {M R}

lemma mul_atObj (g' : M.MTAut R) (A : MHS i) (hA : A.GeneratedBy M) :
    (g * g').atObj A hA = g.atObj A hA * g'.atObj A hA := by
  change g.atSystem A.sys hA.sys * g'.atSystem A.sys hA.sys = _
  rw [g.atSystem_eq _ A.sys_hasMHS hA, g'.atSystem_eq _ A.sys_hasMHS hA]

variable {S : Type*} [CommRing S] [Algebra ℚ S]

/-- Scalar extension. -/
def post (φ : R →ₐ[ℚ] S) : M.MTAut S :=
  ofSystem (g.toSystem.post φ)

lemma post_atObj (φ : R →ₐ[ℚ] S) (A : MHS i) (hA : A.GeneratedBy M) :
    (g.post φ).atObj A hA = GeneralLinearGroup.map φ.toRingHom (g.atObj A hA) := by
  rw [← g.atSystem_eq hA.sys A.sys_hasMHS hA]
  rfl

end MTAut

theorem mtTannaka.{u} : MTTannakaStatement.{u} :=
  fun M => ⟨fun R _ _ => ⟨MTAut.injective_eval M R, MTAut.range_eval M R⟩,
    MTAut.range_eval_complex M⟩

end OAI.NumberTheory.Transcendence.Groups.MHS
