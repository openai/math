module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# The GeometricPeriods base and indexing for conjugation

*Grothendieck–André and Mumford–Tate* families use the affine models of MarkedSystems; here we also
allow each embedding of the field of definition.
Throughout these files, reusing and adapting prior code in this project,
and Mathlib; here especially building on `Hall`. Compare the conventions
for markings and base changes in PeriodSystems.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.GeometricPeriods

open PeriodBounds.MarkedSystems
open scoped TensorProduct

@[expose] public section

/-- View the same model through any complex embedding.
None denotes the original view (also when there are other tags
acting identically on the field of definition). -/
abbrev Side := Option (ℂ ≃ₐ[ℚ] ℂ)

namespace Side

/-- Automorphism for this tag. -/
def spin (i : Side) : ℂ ≃ₐ[ℚ] ℂ := i.getD (.refl : ℂ ≃ₐ[ℚ] ℂ)

/-- Image subfield. -/
def field (K : IntermediateField ℚ ℂ) : Side → IntermediateField ℚ ℂ
  | none => K
  | some σ => K.map σ.toAlgHom

/-- Restriction of `spin`. -/
def equiv (K : IntermediateField ℚ ℂ) : (i : Side) → K ≃ₐ[ℚ] field K i
  | none => .refl
  | some σ => K.equivMap σ.toAlgHom

theorem coe_equiv (i : Side) {K : IntermediateField ℚ ℂ} (k : K) :
    ((equiv K i k : field K i) : ℂ) = spin i k := by
  cases i with
  | none => rfl
  | some σ => exact K.coe_equivMap_apply σ.toAlgHom k

theorem field_mono (i : Side) {K L : IntermediateField ℚ ℂ} (h : K ≤ L) :
    field K i ≤ field L i := by
  cases i with
  | none => exact h
  | some σ => exact IntermediateField.map_mono σ.toAlgHom h

@[implicit_reducible] def alg (H : Hall) : (i : Side) → Algebra (field H.E i) H.A
  | none => H.alg
  | some σ =>
    ((algebraMap H.E H.A).comp (equiv H.E (some σ)).symm.toRingEquiv.toRingHom).toAlgebra

theorem alg_equiv (H : Hall) (i : Side) (k : H.E) :
    letI := alg H i
    algebraMap (field H.E i) H.A (equiv H.E i k) = algebraMap H.E H.A k := by
  cases i with
  | none => rfl
  | some σ =>
    change algebraMap H.E H.A ((equiv H.E (some σ)).symm _) = _
    rw [AlgEquiv.symm_apply_apply]

end Side

end

namespace Side

public theorem smooth (H : Hall) (i : Side) :
    letI := alg H i
    Algebra.Smooth (field H.E i) H.A := by
  let := alg H i
  let := (equiv H.E i).symm.toRingEquiv.toRingHom.toAlgebra
  let e : field H.E i ≃ₐ[field H.E i] H.E :=
    { (equiv H.E i).symm.toRingEquiv with commutes' := fun _ => rfl }
  have : Algebra.Smooth (field H.E i) (field H.E i) := {}
  have := Algebra.Smooth.of_equiv e
  have : IsScalarTower (field H.E i) H.E H.A := by
    refine .of_algebraMap_eq fun z => ?_
    simpa only [AlgEquiv.apply_symm_apply] using! alg_equiv H i ((equiv H.E i).symm z)
  exact Algebra.Smooth.comp _ H.E H.A

public theorem geo (H : Hall) (i : Side) (F : Type) [Field F] [Algebra (field H.E i) F] :
    letI := alg H i
    IsDomain (H.A ⊗[field H.E i] F) := by
  let := alg H i
  let := (equiv H.E i).toRingEquiv.toRingHom.toAlgebra
  let := (equiv H.E i).symm.toRingEquiv.toRingHom.toAlgebra
  let := ((algebraMap (field H.E i) F).comp (algebraMap H.E (field H.E i))).toAlgebra
  have : IsScalarTower H.E (field H.E i) F := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower H.E (field H.E i) H.A := .of_algebraMap_eq fun k => (alg_equiv H i k).symm
  have : IsScalarTower (field H.E i) H.E H.A := .of_algebraMap_eq fun z => by
    simpa only [AlgEquiv.apply_symm_apply] using! alg_equiv H i ((equiv H.E i).symm z)
  have : IsScalarTower (field H.E i) H.E F := .of_algebraMap_eq fun z =>
    congrArg (algebraMap (field H.E i) F) ((equiv H.E i).apply_symm_apply z).symm
  let e := Algebra.TensorProduct.equivOfCompatibleSMul H.E (field H.E i) H.A H.A F
  let := H.geometric F
  exact e.injective.isDomain _

end Side

@[expose] public section

/-- Reinterpret the model at another embedding.
H.E can change, the ring A is unchanged definitionally (also its ℚ-algebra structure).
At none the whole Hall is unchanged definitionally. -/
def turn (H : Hall) (i : Side) : Hall where
  E := Side.field H.E i
  finite := Module.Finite.equiv (Side.equiv H.E i).toLinearEquiv
  A := H.A
  alg := Side.alg H i
  smooth := Side.smooth H i
  geometric := Side.geo H i
  a := by
    letI := Side.alg H i
    exact ⟨(Side.spin i).toRingEquiv.toRingHom.comp H.a.toRingHom, fun z => by
      obtain ⟨k, rfl⟩ := (Side.equiv H.E i).surjective z
      rw [RingHom.comp_apply, Side.alg_equiv, Sol.coe_toRingHom, H.a.commutes]
      exact (Side.coe_equiv i k).symm⟩

theorem turn_none (H : Hall) : turn H none = H := rfl

theorem turn_A (H : Hall) (i : Side) : (turn H i).A = H.A := rfl

def eField (H : Hall) (i : Side) : H.E ≃ₐ[ℚ] (turn H i).E :=
  Side.equiv H.E i

theorem coe_eField {H : Hall} (i : Side) (k : H.E) :
    (eField H i k : ℂ) = Side.spin i k :=
  Side.coe_equiv i k

theorem eField_algebraMap {H : Hall} (i : Side) (k : H.E) :
    algebraMap (turn H i).E (turn H i).A (eField H i k) = algebraMap H.E H.A k :=
  Side.alg_equiv H i k

variable {H J K L : Hall}

/-- Base map under changed embedding. -/
def turnHom (f : Hom H J) (i : Side) : Hom (turn H i) (turn J i) where
  ψ := f.ψ
  le := Side.field_mono i f.le
  comm z := by
    have h : (turn J i).E ≤ (turn H i).E := Side.field_mono i f.le
    obtain ⟨k, rfl⟩ := (eField J i).surjective z
    have e : IntermediateField.inclusion h (eField J i k) =
        eField H i (IntermediateField.inclusion f.le k) := Subtype.ext (by
          exact (coe_eField i k).trans (coe_eField i (IntermediateField.inclusion f.le k)).symm)
    rw [e, eField_algebraMap, eField_algebraMap]
    exact f.comm _

theorem turnHom_none (f : Hom H J) : turnHom f none = f := rfl

theorem turnHom_comp (f : Hom J K) (g : Hom H J) (i : Side) :
    turnHom (f.comp g) i = (turnHom f i).comp (turnHom g i) := rfl

/-- Morphism, with independent choices of lifts on marks for all embeddings. -/
@[ext]
structure Course (H J : Hall) extends Hom H J where
  lift : (i : Side) → C((turn H i).Mark, (turn J i).Mark)
  projects (i : Side) (s : (turn H i).Mark) :
    (turn J i).loc (lift i s) = (turnHom toHom i).pt ((turn H i).loc s)

namespace Course

def pass (f : Course H J) (i : Side) : Pass (turn H i) (turn J i) :=
  ⟨turnHom f.toHom i, f.lift i, f.projects i⟩

theorem pass_toHom (f : Course H J) (i : Side) : (f.pass i).toHom = turnHom f.toHom i := rfl

@[simp] theorem pass_lift (f : Course H J) (i : Side) : (f.pass i).lift = f.lift i := rfl

/-- On original marking. -/
def here (f : Course H J) : Pass H J := f.pass none

@[simp] theorem here_toHom (f : Course H J) : f.here.toHom = f.toHom := rfl

def id (H : Hall) : Course H H :=
  ⟨.id _, fun _ => .id _, fun _ _ => rfl⟩

@[simp] theorem id_toHom : (id H).toHom = .id _ := rfl
@[simp] theorem id_lift (i : Side) : (id H).lift i = .id _ := rfl
@[simp] theorem id_pass (i : Side) : (id H).pass i = .id _ := rfl
@[simp] theorem id_here : (id H).here = .id _ := rfl

def comp (f : Course J K) (g : Course H J) : Course H K :=
  ⟨f.toHom.comp g.toHom, fun i => (f.lift i).comp (g.lift i),
    fun i => ((f.pass i).comp (g.pass i)).loc_lift⟩

@[simp] theorem comp_toHom (f : Course J K) (g : Course H J) :
    (f.comp g).toHom = f.toHom.comp g.toHom := rfl

@[simp] theorem comp_lift (f : Course J K) (g : Course H J) (i : Side) :
    (f.comp g).lift i = (f.lift i).comp (g.lift i) := rfl

@[simp] theorem comp_pass (f : Course J K) (g : Course H J) (i : Side) :
    (f.comp g).pass i = (f.pass i).comp (g.pass i) := rfl

@[simp] theorem comp_here (f : Course J K) (g : Course H J) :
    (f.comp g).here = f.here.comp g.here := rfl

@[simp] theorem comp_id (f : Course H J) : f.comp (id H) = f := rfl

@[simp] theorem id_comp (f : Course H J) : (id J).comp f = f := rfl

theorem comp_assoc (f : Course K L) (g : Course J K) (h : Course H J) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

end Course

end

end OAI.NumberTheory.Transcendence.GeometricPeriods

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Hom

open GeometricPeriods

@[expose] public section

variable {H J K : Hall}

/-- Principal open chart at `r`, over the same number field. -/
structure Inlet (f : Hom H J) (r : J.A) : Prop where
  field : H.E = J.E
  away : letI := f.ψ.toAlgebra; IsLocalization.Away r H.A

def Principal (f : Hom H J) : Prop :=
  ∃ r, f.Inlet r

variable {f : Hom H J} {r : J.A}

theorem Inlet.principal (h : f.Inlet r) : f.Principal := ⟨_, h⟩

theorem Principal.field (h : f.Principal) : H.E = J.E := by
  obtain ⟨_, h⟩ := h
  exact h.field

theorem Inlet.turn (h : f.Inlet r) (i : Side) : (turnHom f i).Inlet r :=
  ⟨congrArg (fun k => Side.field k i) h.field, h.away⟩

theorem Principal.turn (h : f.Principal) (i : Side) : (turnHom f i).Principal := by
  obtain ⟨_, h⟩ := h
  exact (h.turn i).principal

theorem Principal.comp {g : Hom J K} (hg : g.Principal) (hf : f.Principal) :
    (g.comp f).Principal := by
  -- Away composition adapted from PeriodRelations.Adelic.BeaconRelativePlane, two_step
  -- (small proof; avoid larger cone).
  obtain ⟨s, hg⟩ := hg
  obtain ⟨r, hf⟩ := hf
  let := f.ψ.toAlgebra
  let := g.ψ.toAlgebra
  let := (g.comp f).ψ.toAlgebra
  have : IsScalarTower K.A J.A H.A := .of_algebraMap_eq' rfl
  have := hg.away
  have := hf.away
  exact ⟨_, hf.field.trans hg.field, IsLocalization.Away.mul_of_associated s _ r
    (IsLocalization.Away.associated_sec_fst s r)⟩

theorem Principal.id : Principal (.id H) :=
  ⟨1, rfl, IsLocalization.self (by simp)⟩

theorem Inlet.unit (h : f.Inlet r) : IsUnit (f.ψ r) := by
  let := f.ψ.toAlgebra
  have := h.away
  exact IsLocalization.Away.algebraMap_isUnit r

theorem Inlet.ne (h : f.Inlet r) : r ≠ 0 :=
  fun e => h.unit.ne_zero (by rw [e, map_zero])

theorem Inlet.range_pt (h : f.Inlet r) : Set.range f.pt = {x | x r ≠ 0} := by
  -- As Curves.SolMaps, here with semilinear `pt`
  let := f.ψ.toAlgebra
  have := h.away
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (h.unit.map y).ne_zero
  intro hx
  have hx' : IsUnit (x.toRingHom r) := isUnit_iff_ne_zero.mpr hx
  let y : H.A →+* ℂ := IsLocalization.Away.lift r hx'
  have yh (t : J.A) : y (f.ψ t) = x t := IsLocalization.Away.lift_eq r hx' t
  have k (z : J.E) : y (algebraMap H.E H.A (IntermediateField.inclusion f.le z)) = z := by
    rw [← f.comm, yh, x.commutes]
    rfl
  exact ⟨⟨y, fun z => k (IntermediateField.inclusion h.field.le z)⟩, Sol.ext yh⟩

theorem Principal.injective (h : f.Principal) : Function.Injective f.ψ := by
  obtain ⟨r, h⟩ := h
  let := f.ψ.toAlgebra
  have := h.away
  exact IsLocalization.injective H.A (powers_le_nonZeroDivisors_of_noZeroDivisors h.ne)

end

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Hom

namespace OAI.NumberTheory.Transcendence.GeometricPeriods

open PeriodBounds.MarkedSystems

@[expose] public section

variable {H J K : Hall}

/-- Values in every marking. -/
abbrev Scan (H : Hall) (α : Type*) := ∀ i : Side, (turn H i).Mark → α

/-- The point underlying a mark, as evaluation from the model. -/
def see (H : Hall) : Scan H (H.A →+* ℂ) :=
  fun i s => ((turn H i).loc s).toRingHom

theorem see_eq_iff (H : Hall) (i : Side) {s t : (turn H i).Mark} :
    see H i s = see H i t ↔ (turn H i).loc s = (turn H i).loc t :=
  ⟨fun e => Sol.ext fun a => DFunLike.congr_fun e a, congrArg _⟩

theorem see_lift (f : Course H J) (i : Side) (s : (turn H i).Mark) :
    see J i (f.lift i s) = (see H i s).comp f.ψ := by
  unfold see
  rw [f.projects]
  rfl

theorem see_algebraMap (H : Hall) (i : Side) (s : (turn H i).Mark) (k : H.E) :
    see H i s (algebraMap H.E H.A k) = Side.spin i k := by
  rw [← eField_algebraMap i k]
  exact (((turn H i).loc s).commutes (eField H i k)).trans (coe_eField i k)

def onCourse (f : Course H J) {α : Type*} (g : Scan J α) : Scan H α :=
  fun i s => g i (f.lift i s)

def Single {α : Type*} (H : Hall) (g : Scan H α) : Prop :=
  ∀ i s t, (turn H i).loc s = (turn H i).loc t → g i s = g i t

/-- Matrices over the model. -/
def Unified (H : Hall) {m n : Type} (g : Scan H (Matrix m n ℂ)) : Prop :=
  ∃ M : Matrix m n H.A, ∀ i s, M.map (see H i s) = g i s

theorem Unified.single {m n : Type} {g : Scan H (Matrix m n ℂ)} (h : Unified H g) :
    Single H g := by
  obtain ⟨M, hM⟩ := h
  intro i s t e
  rw [← hM, ← hM, (see_eq_iff ..).mpr e]

theorem Unified.pull {m n : Type} {g : Scan J (Matrix m n ℂ)} (h : Unified J g) (f : Course H J) :
    Unified H (onCourse f g) := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M.map f.ψ, fun i s => by rw [onCourse, ← hM, see_lift]; rfl⟩

/-- Embedding-generic (injective evaluation). -/
def GenericAt (H : Hall) (i : Side) (s : (turn H i).Mark) : Prop :=
  Function.Injective (see H i s)

/-- Generic on the NF model. -/
abbrev Generic {H : Hall} (s : H.Mark) : Prop :=
  GenericAt H none s

/-- API on the affine marked models. -/
class Tin : Prop where
  surj (H : Hall) : Function.Surjective H.loc
  lift {H J : Hall} (f : Hom H J) (s : H.Mark) (t : J.Mark) (h : f.pt (H.loc s) = J.loc t) :
    ∃ l : C(H.Mark, J.Mark), l s = t ∧ ∀ z, J.loc (l z) = f.pt (H.loc z)
  inlet (H : Hall) (r : H.A) (hr : r ≠ 0) : ∃ (K : Hall) (u : Hom K H), u.Inlet r
  see_ext (H : Hall) (i : Side) {a b : H.A} :
    (∀ s, see H i s a = see H i s b) → a = b
  see_span (H : Hall) (i : Side) (S : Set H.A) :
    (∀ s, ∃ r ∈ S, see H i s r ≠ 0) → Ideal.span S = ⊤

end

end OAI.NumberTheory.Transcendence.GeometricPeriods

/-!
# Principal refinements through a marked point

Regularity for a matrix (or scalar) across the markings can be
tested Zariski locally. Adapts PeriodSystems (especially PeriodSystems.FrameGluing,
Probe.scalar_glue) and earlier infrastructure, now using MarkedSystems
domains with liftings across embeddings simultaneously, and varying
the principal chart through each mark.
-/

namespace OAI.NumberTheory.Transcendence.GeometricPeriods

open PeriodBounds.MarkedSystems

variable {H J K : Hall}

@[expose] public section

def Locally (H : Hall) (P : ∀ {K : Hall}, Course K H → Prop) : Prop :=
  ∀ (i : Side) (s : (turn H i).Mark), ∃ (K : Hall) (f : Course K H),
    f.Principal ∧ (∃ t, f.lift i t = s) ∧ P f

namespace Locally

variable {P Q : ∀ {K : Hall}, Course K H → Prop}

theorem of_id (h : P (.id H)) : Locally H @P :=
  fun _ s => ⟨H, .id _, Hom.Principal.id, ⟨s, rfl⟩, h⟩

theorem mono (h : Locally H @P) (go : ∀ {K : Hall} (f : Course K H), P f → Q f) :
    Locally H @Q := by
  intro i s
  obtain ⟨K, f, hf, t, p⟩ := h i s
  exact ⟨K, f, hf, t, go f p⟩

theorem bind (h : Locally H @P)
    (go : ∀ {K : Hall} (f : Course K H), P f → Locally K (fun g => Q (f.comp g))) :
    Locally H @Q := by
  intro i s
  obtain ⟨K, f, hf, ⟨t, rfl⟩, p⟩ := h i s
  obtain ⟨L, g, hg, ⟨u, rfl⟩, q⟩ := go f p i t
  exact ⟨L, f.comp g, hf.comp hg, ⟨u, rfl⟩, q⟩

/-- Original embedding syntax. -/
theorem here (h : Locally H @P) (s : H.Mark) :
    ∃ (K : Hall) (f : Course K H), f.Principal ∧ (∃ t, f.here.lift t = s) ∧ P f :=
  h none s

theorem span [Tin] (h : Locally H @P) :
    Ideal.span {r : H.A | ∃ (K : Hall) (f : Course K H), f.Inlet r ∧ P f} = ⊤ := by
  refine Tin.see_span H none _ fun s => ?_
  obtain ⟨K, f, ⟨r, hf⟩, ⟨t, rfl⟩, p⟩ := h none s
  exact ⟨r, ⟨K, f, hf, p⟩, by
    rw [see_lift]; exact (hf.unit.map (see K none t)).ne_zero⟩

end Locally

def Visible (H : Hall) (i : Side) {m n : Type} (g : (turn H i).Mark → Matrix m n ℂ) : Prop :=
  ∃ M : Matrix m n H.A, ∀ s, M.map (see H i s) = g s

theorem Unified.visible {m n : Type} {g : Scan H (Matrix m n ℂ)} (h : Unified H g) (i : Side) :
    Visible H i (g i) := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, hM i⟩

theorem Visible.pull (i : Side) {m n : Type} {g : (turn J i).Mark → Matrix m n ℂ}
    (h : Visible J i g) (f : Course H J) :
    Visible H i (fun s => g (f.lift i s)) := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M.map f.ψ, fun s => by beta_reduce; rw [← hM, see_lift]; rfl⟩

end

variable [Tin]

private theorem scalar_glue (i : Side) (g : (turn H i).Mark → ℂ)
    (hone : ∀ s t, (turn H i).loc s = (turn H i).loc t → g s = g t)
    (h : Locally H fun {K} f => ∃ b : K.A, ∀ t, see K i t b = g (f.lift i t)) :
    ∃ a : H.A, ∀ s, see H i s a = g s := by
  let : Algebra H.A ((turn H i).Mark → ℂ) :=
    (RingHom.pi (see H i)).toAlgebra
  suffices g ∈ LinearMap.range (Algebra.linearMap H.A ((turn H i).Mark → ℂ)) by
    obtain ⟨a, ha⟩ := this
    exact ⟨a, congrFun ha⟩
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ h.span
  rintro ⟨r, K, f, hf, b, hb⟩
  let := f.ψ.toAlgebra
  have := hf.away
  obtain ⟨m, c, hc⟩ := IsLocalization.Away.surj r b
  refine ⟨m+1, r * c, ?_⟩
  funext s
  change see H i s _ = see H i s (r ^ (m+1)) * g s
  rw [map_mul, map_pow, pow_succ', mul_assoc]
  by_cases hz : see H i s r = 0
  · rw [hz, zero_mul, zero_mul]
  congr 1
  have hs : (turn H i).loc s ∈ Set.range (turnHom f.toHom i).pt := by
    rw [(hf.turn i).range_pt]
    exact hz
  obtain ⟨x, hx⟩ := hs
  obtain ⟨t, rfl⟩ := Tin.surj _ x
  rw [← f.projects] at hx
  rw [← (see_eq_iff ..).mpr hx, ← hone _ _ hx, ← hb, see_lift,
    RingHom.comp_apply, RingHom.comp_apply, mul_comm, ← map_pow, ← map_mul]
  exact congrArg _ hc.symm

public section

variable {m n : Type} {i : Side}

/-- Zariski gluing, one side. -/
theorem Visible.of_local {g : (turn H i).Mark → Matrix m n ℂ}
    (hone : ∀ s t, (turn H i).loc s = (turn H i).loc t → g s = g t)
    (h : Locally H fun {K} f => Visible K i (fun t => g (f.lift i t))) :
    Visible H i g := by
  have coeff (a : m) (b : n) : ∃ x : H.A, ∀ s, see H i s x = g s a b := by
    refine scalar_glue i (fun s => g s a b)
      (fun s t e => by rw [hone s t e]) (h.mono ?_)
    rintro K f ⟨M, hM⟩
    exact ⟨M a b, fun t => congrFun (congrFun (hM t) a) b⟩
  choose M hM using coeff
  exact ⟨Matrix.of M, fun s => Matrix.ext fun a b => hM a b s⟩

theorem Tin.matrix_ext {M N : Matrix m n H.A} (i : Side)
    (h : ∀ s, M.map (see H i s) = N.map (see H i s)) : M = N :=
  Matrix.ext fun a b => Tin.see_ext H i fun s => congrFun (congrFun (h s) a) b

/-- Zariski gluing over all embeddings simultaneously. -/
theorem Unified.of_local {g : Scan H (Matrix m n ℂ)} (hone : Single H g)
    (h : Locally H fun {K} f => Unified K (onCourse f g)) :
    Unified H g := by
  have hs : Visible H none (g none) :=
    .of_local (hone none) (h.mono fun _ h' => h'.visible none)
  obtain ⟨M, hM⟩ := hs
  refine ⟨M, fun i s => ?_⟩
  obtain ⟨K, f, _, ⟨t, rfl⟩, N, hN⟩ := h i s
  have eq : N = M.map f.ψ := by
    refine Tin.matrix_ext none fun t => ?_
    rw [hN, onCourse, ← hM, see_lift]
    rfl
  rw [eq] at hN
  rw [see_lift]
  exact hN i t

theorem Tin.unit (i : Side) {r : H.A} (h : ∀ s, see H i s r ≠ 0) : IsUnit r :=
  Ideal.span_singleton_eq_top.mp (Tin.see_span H i _ fun s => ⟨r, rfl, h s⟩)

theorem Tin.matrix_unit [Fintype n] [DecidableEq n] (i : Side) {M : Matrix n n H.A}
    (h : ∀ s, IsUnit (M.map (see H i s))) : IsUnit M := by
  refine M.isUnit_iff_isUnit_det.mpr (Tin.unit i fun s => ?_)
  rw [RingHom.map_det]
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (h s)).ne_zero

end

namespace Course

private theorem some_lift (f : Hom H J) :
    ∃ l : C(H.Mark, J.Mark), ∀ z, J.loc (l z) = f.pt (H.loc z) := by
  obtain ⟨t, ht⟩ := Tin.surj _ (f.pt (H.loc H.zero))
  obtain ⟨l, _, h⟩ := Tin.lift f H.zero t ht.symm
  exact ⟨l, h⟩

public section

theorem above (f : Hom H J) : ∃ g : Course H J, g.toHom = f := by
  choose l hl using fun i => some_lift (turnHom f i)
  exact ⟨⟨f, l, hl⟩, rfl⟩

theorem above_specific (f : Hom H J) {i : Side}
    (u : C((turn H i).Mark, (turn J i).Mark))
    (hu : ∀ s, (turn J i).loc (u s) = (turnHom f i).pt ((turn H i).loc s)) :
    ∃ g : Course H J, g.toHom = f ∧ g.lift i = u := by
  classical
  obtain ⟨g, rfl⟩ := above f
  refine ⟨⟨g.toHom, Function.update g.lift i u, ?_⟩, rfl, Function.update_self ..⟩
  intro j t
  by_cases h : j = i
  · subst j
    rw [Function.update_self, hu]
  · rw [Function.update_of_ne h]
    exact g.projects ..

theorem above_through (f : Hom H J) {i : Side}
    (s : (turn H i).Mark) (t : (turn J i).Mark)
    (h : (turnHom f i).pt ((turn H i).loc s) = (turn J i).loc t) :
    ∃ g : Course H J, g.toHom = f ∧ g.lift i s = t := by
  obtain ⟨l, hl, h⟩ := Tin.lift (turnHom f i) s t h
  obtain ⟨g, hg, hg'⟩ := above_specific f l h
  exact ⟨g, hg, by rw [hg', hl]⟩

theorem extend (p : Pass H J) : ∃ g : Course H J, g.here = p := by
  obtain ⟨g, h, e⟩ := above_specific p.toHom (i := none) p.lift p.loc_lift
  exact ⟨g, Pass.ext (congrArg Hom.ψ h) e⟩

theorem inlet {i : Side} {r : H.A} (s : (turn H i).Mark) (hr : see H i s r ≠ 0) :
    ∃ (K : Hall) (f : Course K H), f.Inlet r ∧ ∃ t, f.lift i t = s := by
  obtain ⟨K, p, hp⟩ := Tin.inlet H r (fun e => hr (by rw [e, map_zero]))
  have hm : (turn H i).loc s ∈ Set.range (turnHom p i).pt := by
    rw [(hp.turn i).range_pt]
    exact hr
  obtain ⟨x, hx⟩ := hm
  obtain ⟨t, rfl⟩ := Tin.surj _ x
  obtain ⟨f, rfl, e⟩ := above_through p t s hx
  exact ⟨K, f, hp, t, e⟩

end

end Course

namespace Locally

omit [Tin] in
-- As PeriodSystems.MarkedBase Probe.Hom.liftAway
private theorem factor {p : Hom K J} {r : J.A} (hp : p.Inlet r) (f : Hom H J)
    (h : IsUnit (f.ψ r)) : ∃ g : Hom H K, p.comp g = f := by
  let := p.ψ.toAlgebra
  have := hp.away
  let t : K.A →+* H.A := IsLocalization.Away.lift r h
  have ht (z : J.A) : t (p.ψ z) = f.ψ z := IsLocalization.Away.lift_eq ..
  have e : K.E ≤ H.E := hp.field.le.trans f.le
  have he (z : K.E) :
      t (algebraMap K.E K.A z) = algebraMap H.E H.A (IntermediateField.inclusion e z) := by
    have h' (y : J.E) :
        t (algebraMap K.E K.A (IntermediateField.inclusion p.le y)) =
          algebraMap H.E H.A (IntermediateField.inclusion f.le y) := by
      rw [← p.comm, ht, f.comm]
    exact h' (IntermediateField.inclusion hp.field.le z)
  exact ⟨⟨t, e, he⟩, Hom.ext (RingHom.ext ht)⟩

/-- Common refinement, along a given course.
Compatibility of lifts themselves is not needed (slides suffice). -/
public theorem along {P : ∀ {K : Hall}, Course K J → Prop}
    (h : Locally J @P) (f : Course H J) :
    Locally H (fun {L} g =>
      ∃ (K : Hall) (u : Course K J), u.Principal ∧ P u ∧
        ∃ v : Course L K, (u.comp v).toHom = (f.comp g).toHom) := by
  intro i s
  obtain ⟨K, u, ⟨r, hu⟩, ⟨t, ht⟩, p⟩ := h i (f.lift i s)
  have hr : see H i s (f.ψ r) ≠ 0 := by
    change ((see H i s).comp f.ψ) r ≠ 0
    rw [← see_lift, ← ht, see_lift]
    exact (hu.unit.map (see K i t)).ne_zero
  obtain ⟨L, g, hg, hz⟩ := Course.inlet s hr
  obtain ⟨v, hv⟩ := factor hu (f.comp g).toHom hg.unit
  obtain ⟨v, rfl⟩ := Course.above v
  exact ⟨L, g, hg.principal, hz, K, u, hu.principal, p, v, hv⟩

end Locally

end OAI.NumberTheory.Transcendence.GeometricPeriods

namespace OAI.NumberTheory.Transcendence.GeometricPeriods

open PeriodBounds.MarkedSystems Matrix

@[expose] public section

variable {H : Hall} {i : Side} {m n l : Type}

theorem Unified.mul [Fintype n] {g : Scan H (Matrix m n ℂ)} {f : Scan H (Matrix n l ℂ)}
    (hg : Unified H g) (hf : Unified H f) :
    Unified H (fun i s => g i s * f i s) := by
  obtain ⟨M, hM⟩ := hg
  obtain ⟨N, hN⟩ := hf
  refine ⟨M * N, fun i s => ?_⟩
  rw [Matrix.map_mul, hM, hN]

theorem Visible.mul [Fintype n] {g : (turn H i).Mark → Matrix m n ℂ}
    {f : (turn H i).Mark → Matrix n l ℂ}
    (hg : Visible H i g) (hf : Visible H i f) :
    Visible H i (fun s => g s * f s) := by
  obtain ⟨M, hM⟩ := hg
  obtain ⟨N, hN⟩ := hf
  refine ⟨M * N, fun s => ?_⟩
  rw [Matrix.map_mul, hM, hN]

theorem Unified.congr {g f : Scan H (Matrix m n ℂ)}
    (hg : Unified H g) (e : ∀ i s, g i s = f i s) : Unified H f :=
  (show g = f from funext fun i => funext (e i)) ▸ hg

theorem Visible.congr {g f : (turn H i).Mark → Matrix m n ℂ}
    (hg : Visible H i g) (e : ∀ s, g s = f s) : Visible H i f :=
  (show g = f from funext e) ▸ hg

variable [Tin] [DecidableEq n] [Fintype n]

theorem Unified.gl {g : Scan H (GL n ℂ)} (hg : Unified H (fun i s => (g i s).val)) :
    ∃ M : GL n H.A, ∀ i s, GeneralLinearGroup.map (see H i s) M = g i s := by
  obtain ⟨M, hM⟩ := hg
  have hm : IsUnit M :=
    Tin.matrix_unit none fun s => by rw [hM]; exact Units.isUnit _
  exact ⟨hm.unit, fun i s => Units.ext (hM i s)⟩

theorem Visible.gl {g : (turn H i).Mark → GL n ℂ} (hg : Visible H i (fun s => (g s).val)) :
    ∃ M : GL n H.A, ∀ s, GeneralLinearGroup.map (see H i s) M = g s := by
  obtain ⟨M, hM⟩ := hg
  have hm : IsUnit M :=
    Tin.matrix_unit i fun s => by rw [hM]; exact Units.isUnit _
  exact ⟨hm.unit, fun s => Units.ext (hM s)⟩

theorem Unified.gl_inv {g : Scan H (GL n ℂ)} (hg : Unified H (fun i s => (g i s).val)) :
    Unified H (fun i s => ((g i s)⁻¹).val) := by
  obtain ⟨M, hM⟩ := hg.gl
  refine ⟨(M⁻¹).val, fun i s => ?_⟩
  change (GeneralLinearGroup.map (see H i s) (M⁻¹)).val = _
  rw [map_inv, hM]

theorem Visible.gl_inv {g : (turn H i).Mark → GL n ℂ}
    (hg : Visible H i (fun s => (g s).val)) :
    Visible H i (fun s => ((g s)⁻¹).val) := by
  obtain ⟨M, hM⟩ := hg.gl
  refine ⟨(M⁻¹).val, fun s => ?_⟩
  change (GeneralLinearGroup.map (see H i s) (M⁻¹)).val = _
  rw [map_inv, hM]

end

end OAI.NumberTheory.Transcendence.GeometricPeriods
