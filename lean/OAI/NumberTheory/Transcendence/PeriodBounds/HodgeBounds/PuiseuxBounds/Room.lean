module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Syntax
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Root
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.LineChart
import OAI.NumberTheory.Transcendence.Geo.An.InvariantCover

/-!
# Root rooms

Used to start the analytic estimates and to lift formal arcs.
The distinction between a smooth center and a cusp is significant:
negative powers are only allowed in the latter.

Builds directly on CageTab, Cap. Includes adaptation
from there.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

open MarkedSystems Polynomial
open scoped TensorProduct

variable {A G : Type} [CommRing A] [Group G]

@[expose] public section

open Classical in
def shade (C : PuncturedLineData A) (c : A) (e : ℕ+) : A[X] :=
  ∏ i ∈ C.holes.erase c, (X ^ e.val + Polynomial.C (c - i))

lemma eval_shade (C : PuncturedLineData A) (c : A) (e : ℕ+)
    {S : Type} [CommRing S] (φ : A →+* S) (x : S) [DecidableEq A] :
    (shade C c e).eval₂ φ x =
      ∏ i ∈ C.holes.erase c, (x ^ e.val + (φ c - φ i)) := by
  rw [shade, eval₂_finsetProd]
  refine Finset.prod_congr (by ext; simp) ?_
  intro i hi
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_sub]

open Classical in
def notch (C : PuncturedLineData A) (c : A) : A[X] :=
  if c ∈ C.holes then X else 1

/-- Root room, both cases. `D` = base localized, `E` finite étale,
`M` the possibly punctured version. -/
structure Room {C : PuncturedLineData A} (c : A) (F : Torsor C.B G) (e : ℕ+) where
  D : Type
  [rd : CommRing D]
  [ad : Algebra A[X] D]
  [ld : IsLocalization.Away (shade C c e) D]
  E : Type
  [re : CommRing E]
  [ae : Algebra D E]
  [ef : Module.Finite D E]
  [et : Algebra.Etale D E]
  full (x : D →+* ℂ) : Nonempty (Sol x E)
  M : Type
  [rm : CommRing M]
  [am : Algebra E M]
  [lm : IsLocalization.Away
    (algebraMap D E (algebraMap A[X] D (notch C c))) M]
  take : F →+* M
  base (a : A) :
    take (algebraMap C.B F (algebraMap A C.B a)) =
      algebraMap E M (algebraMap D E (algebraMap A[X] D (Polynomial.C a)))
  line :
    take (algebraMap C.B F C.w) =
      algebraMap E M (algebraMap D E
        (algebraMap A[X] D (Polynomial.C c + X ^ e.val)))

namespace Room

attribute [instance] rd ad ld re ae ef et rm am lm

variable {C : PuncturedLineData A} {c : A} {F : Torsor C.B G} {e : ℕ+} (r : Room c F e)

def rail : A[X] →+* r.E :=
  (algebraMap r.D r.E).comp (algebraMap A[X] r.D)

lemma rail_etale : r.rail.Etale := by
  have : Algebra.Etale A[X] r.D := .of_isLocalizationAway (shade C c e)
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.etale_algebraMap.mpr this) (RingHom.etale_algebraMap.mpr inferInstance)

/-- The localization element. -/
def peg : r.E := r.rail (notch C c)

lemma away : IsLocalization.Away r.peg r.M := r.lm

/-- Point above the center. -/
def Over (b : A →+* qbar) (δ : r.E →+* qbar) : Prop :=
  δ.comp r.rail = eval₂RingHom b 0

lemma center {b : A →+* qbar} (hc : Clear C c b) :
    ∃ δ, r.Over b δ := by
  classical
  have unit : IsUnit (eval₂RingHom b 0 (shade C c e)) := by
    rw [coe_eval₂RingHom, eval_shade, zero_pow e.pos.ne', IsUnit.prod_iff]
    intro i hi
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
    rw [zero_add]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hc i mem (Ne.symm ne)))
  let f : r.D →+* qbar := IsLocalization.Away.lift _ unit
  let i := qbar.val.toRingHom
  obtain ⟨t⟩ := r.full (i.comp f)
  have ker : RingHom.ker (algebraMap r.D r.E) ≤ RingHom.ker f := by
    intro x h
    have eq := t.commutes x
    rw [RingHom.mem_ker.mp h, map_zero] at eq
    exact i.injective (eq.symm.trans (map_zero i).symm)
  obtain ⟨δ, hδ⟩ := lift_algClosed_of_integral Algebra.IsIntegral.isIntegral f ker
  refine ⟨δ, ?_⟩
  rw [Over, rail, ← RingHom.comp_assoc, hδ]
  exact RingHom.ext fun _ => IsLocalization.Away.lift_eq _ unit _

/-- Induces a strand in `V` via an arc to the room. -/
lemma pass {V : Type} [CommRing V]
    (a : A →+* V) (z : V)
    (u : c ∈ C.holes → IsUnit z)
    (δ : r.E →+* V) (hδ : δ.comp r.rail = eval₂RingHom a z) :
    ∃ k : r.M →+* V, (∀ x, k (algebraMap r.E r.M x) = δ x) ∧
      (∀ x : A, k (r.take (algebraMap C.B F (algebraMap A C.B x))) = a x) ∧
      k (r.take (algebraMap C.B F C.w)) = a c + z ^ e.val := by
  have eq p : δ (r.rail p) = eval₂ a z p := DFunLike.congr_fun hδ p
  have unit : IsUnit (δ r.peg) := by
    rw [peg, eq, notch]
    split
    · rw [eval₂_X]
      exact u ‹_›
    simp
  have := r.away
  let k : r.M →+* V := IsLocalization.Away.lift _ unit
  have lift x : k (algebraMap r.E r.M x) = δ x := IsLocalization.Away.lift_eq _ unit x
  refine ⟨k, lift, fun x => ?_, ?_⟩
  · rw [base, lift]; exact (eq _).trans (eval₂_C ..)
  rw [line, lift]; exact (eq _).trans (by simp)

/-- Clearing the pole. -/
lemma clear (y : r.M) :
    ∃ (x : r.E) (n : ℕ), y * algebraMap r.E r.M r.peg ^ n = algebraMap r.E r.M x := by
  have := r.away
  obtain ⟨⟨x, _, n, rfl⟩, eq⟩ := IsLocalization.surj (.powers r.peg) y
  exact ⟨x, n, by rw [← map_pow]; exact eq⟩

end Room
end

variable {C : PuncturedLineData A} {c : A} {e : ℕ+}

lemma ordinary_room (F : Torsor C.B G) (h : c ∉ C.holes) :
    Nonempty (Room c F e) := by
  classical
  let D := Localization.Away (shade C c e)
  let φ := (algebraMap A[X] D).comp Polynomial.C
  let t := algebraMap A[X] D X
  have unit : IsUnit (∏ i ∈ C.holes, (t ^ e.val + (φ c - φ i))) := by
    rw [← Finset.erase_eq_of_notMem h]
    rw [← eval_shade]
    have eq : eval₂RingHom φ t = algebraMap A[X] D :=
      Polynomial.ringHom_ext (fun x => eval₂_C ..) (eval₂_X ..)
    rw [← coe_eval₂RingHom, eq]
    exact IsLocalization.Away.algebraMap_isUnit _
  have units (i) (hi : i ∈ C.holes) : IsUnit (φ c + t ^ e.val - φ i) := by
    rw [add_comm, add_sub_assoc]
    exact (IsUnit.prod_iff ..).mp unit i hi
  let f := C.ptHom _ _ units
  let := f.toAlgebra
  let E := D ⊗[C.B] F
  let M := Localization.Away (algebraMap D E (algebraMap A[X] D (notch C c)))
  let i : F →ₐ[C.B] E := Algebra.TensorProduct.includeRight
  refine ⟨{
    D := D
    E := E
    M := M
    ae := inferInstanceAs (Algebra D E)
    full := ?_
    take := (algebraMap E M).comp i
    base := fun x => ?_
    line := ?_
  }⟩
  · exact (F.baseChange D).nonempty
  · apply congrArg (algebraMap E M)
    change i _ = _
    rw [i.commutes, IsScalarTower.algebraMap_apply C.B D E]
    apply congrArg (algebraMap D E)
    exact C.ptHom_base ..
  · apply congrArg (algebraMap E M)
    change i _ = _
    rw [i.commutes, IsScalarTower.algebraMap_apply C.B D E]
    apply congrArg (algebraMap D E)
    rw [map_add, map_pow]
    exact C.ptHom_w ..

open Puiseux

/-- Matching the room divisor with the tab power chart. -/
lemma shade_tab (h : C.ClearAt c) :
    ((C.tab c h).pow e).d = shade C c e := by
  classical
  change expand A e (C.tab c h).d = _
  rw [C.tab_d, shade, map_prod]
  refine Finset.prod_congr rfl fun _ _ => ?_
  rw [map_add, expand_X, expand_C]

/-- Feed a healed cusp chart into the room interface. -/
lemma healed_room [RootLaw] [Algebra ℚ A] [Algebra.Smooth ℚ A] [Finite G]
    (h : c ∈ C.holes) (F : Torsor C.B G)
    (D : Tab A) (d : D.d = shade C c e)
    (f : C.B →+* D.L)
    (fb : ∀ a, f (algebraMap A C.B a) = algebraMap A D.L a)
    (fw : f C.w = algebraMap A D.L c + D.z ^ e.val)
    (heal : D.Healed f F) :
    Nonempty (Room c F e) := by
  let E : Type := D.Cap f F
  let M := D.Pull f F
  have : IsLocalization.Away (shade C c e) D.R := d ▸ inferInstanceAs (IsLocalization.Away D.d D.R)
  have := heal.finite
  have := heal.etale
  refine ⟨{
    D := D.R
    E := E
    M := M
    lm := ?_
    full := ?_
    take := D.inc f F
    base := ?_
    line := ?_
  }⟩
  · exact RootLaw.cap_torsor_sol D f F
  · rw [notch, ite_eq_left h]
    exact D.away_cap f F
  · intro a
    rw [D.inc_base, fb, IsScalarTower.algebraMap_apply A D.R D.L,
      IsScalarTower.algebraMap_apply A A[X] D.R]
    rfl
  · rw [D.inc_base, fw, IsScalarTower.algebraMap_apply A D.R D.L,
      IsScalarTower.algebraMap_apply A A[X] D.R, Tab.z, ← map_pow, ← map_add]
    rw [map_add (algebraMap A[X] D.R), map_pow]
    rfl

public theorem room_exists [RootLaw] [Algebra ℚ A] [Algebra.Smooth ℚ A] [Finite G]
    (F : Torsor C.B G) (he : Pitch C c G e) :
    Nonempty (Room c F e) := by
  by_cases h : c ∈ C.holes
  · let hc := C.clearAt_hole h
    let D := C.tab c hc
    let f := C.toTab c hc
    refine healed_room h F (D.pow e) (shade_tab hc) ((D.toPow e).comp f) ?_ ?_ ?_
    · intro a; rw [RingHom.comp_apply, C.toTab_base, D.toPow_base]
    · rw [RingHom.comp_apply, C.toTab_w, map_add, D.toPow_base, D.toPow_z, add_comm]
    · exact RootLaw.heal_pow D f F e <| RootLaw.mild_torsor _ _ F e fun g =>
        orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard g).trans (he h))
  · exact ordinary_room F h

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
