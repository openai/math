module

public import OAI.NumberTheory.Langlands.LatticeModifications.ADLV.API
public import OAI.AlgebraicGeometry.Langlands.CFF.FunctionField.PerfectPlaces
import OAI.AlgebraicGeometry.Langlands.CFF.Place.Specialize
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.NumberTheory.Langlands.WittVector.Unit

/-!
# Duets: function fields with two specializations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AlgebraicGeometry.Langlands

open CFF AG _root_.OAI.NumberTheory.Langlands.Witt

variable {k : Type} [Field k] [IsAlgClosed k]

theorem exists_cff (k : Type) [Field k] [IsAlgClosed k] :
    Nonempty (CFF.FunctionField k) := by
  let R := RatFunc k
  let : CFF.Curve k R := ⟨RatFunc.X, RatFunc.transcendental_X, by
    rw [RatFunc.adjoin_X]
    exact Module.Finite.of_surjective (Algebra.linearMap _ R) (fun x => ⟨⟨x,trivial⟩,rfl⟩)⟩
  exact ⟨{ F := R
           Generic := perfectClosure R (AlgebraicClosure R) }⟩

namespace Duet

variable {D : CFF.FunctionField k} (v : Bool → D.Places)

abbrev ring := D.reg (Set.range v)ᶜ

lemma mem {x : D.Generic} : x ∈ ring v ↔ ∀ i, x ∈ D.localRing (v i) := by
  rw [D.mem_reg]
  simp only [Set.mem_compl_iff,not_not,Set.forall_mem_range]

def germ (i) : ring v →ₐ[k] D.localRing (v i) :=
  Subalgebra.inclusion (fun _ hx => (mem v).mp hx i)

def note (i : Bool) : ring v →ₐ[k] k := (D.residue (v i)).comp (germ v i)

structure Pairing (D : CFF.FunctionField k) where
  places : Bool → D.Places
  inj : Function.Injective places
  t : ring places
  left : note places false t = 0
  right : note places true t = 1

theorem exists_pairing (D : CFF.FunctionField k) : Nonempty (Pairing D) := by
  obtain ⟨x,hx,_⟩ := Curve.exists_gen (k := k) (F := D.F)
  let a : Bool → k := fun i => if i then 1 else 0
  choose w hw using fun i => Place.surjective_value hx (some (a i))
  change ∀ i, (w i).value x = some (a i) at hw
  have hm (i) : x ∈ (w i).ring := by
    by_contra hf
    have h := (w i).value_none.mpr hf
    rw [hw] at h; contradiction
  let t : ring w := ⟨D.incl x,(mem w).mpr (fun i => (D.incl_mem_localRing _).mpr (hm i))⟩
  have he (i) : note w i t = a i :=
    (D.residue_incl _ ⟨x,hm i⟩).trans (Option.some.inj (((w i).value_of_mem (hm i)).symm.trans (hw i)))

  refine ⟨w,?_,t,he false,he true⟩
  intro i j h
  have : a i = a j := Option.some.inj (by rw [← hw,← hw,h])
  cases i <;> cases j <;> simp [a] at *

def Pairing.window (b : Pairing D) : ADLV.Window k (ring b.places) where
  base := algebraMap _ _
  left := (note _ false).toRingHom
  right := (note _ true).toRingHom
  left_base x := (note _ _).commutes x
  right_base x := (note _ _).commutes x
  t := b.t
  left_t := b.left
  right_t := b.right

lemma unit {x : ring v} (h : ∀ i, note v i x ≠ 0) : IsUnit x := by
  have hh (i) := (D.residue_ne _ (germ v i x)).mp (h i)
  have hx : (x : D.Generic) ≠ 0 := fun e => (hh true).1 (Subtype.ext e)
  have hr : (x : D.Generic)⁻¹ ∈ ring v := (mem v).mpr fun i => by
    have e : D.ord (v i) x = 0 := (hh i).2
    rw [D.mem_localRing,D.ord_inv,e]
    simp
  exact ⟨⟨x,⟨_,hr⟩,Subtype.ext (mul_inv_cancel₀ hx),Subtype.ext (inv_mul_cancel₀ hx)⟩,rfl⟩

namespace Pairing

variable (b : Pairing D) {p n : ℕ} {E : Type} [Fact p.Prime]

lemma lift (x : Bool → k) : ∃ y, ∀ i, note b.places i y = x i := by
  refine ⟨(1-b.t)*algebraMap _ _ (x false) + b.t*algebraMap _ _ (x true), ?_⟩
  rintro (_|_) <;> simp [b.left,b.right]

lemma liftW (x : Bool → WittVector p k) :
    ∃ y, ∀ i, WittVector.map (note b.places i).toRingHom y = x i := by
  choose y hy using fun j => b.lift (fun i => (x i).coeff j)
  refine ⟨WittVector.mk p y,fun i => ?_⟩
  ext j
  rw [WittVector.map_coeff]
  exact hy j i

variable [CharP k p]
open Matrix

lemma liftGauge (x : Bool → Gauge n E (WittVector p k)) :
    ∃ y, ∀ i, Gauge.map (WittVector.map (note b.places i).toRingHom) y = x i := by
  choose y hy using fun e j m => b.liftW (fun i => (x i e).val j m)
  have he (e i) :
      (WittVector.map (note b.places i).toRingHom).mapMatrix (of (y e)) = (x i e).val :=
    Matrix.ext fun _ _ => hy _ _ _ _
  have hu (e) : IsUnit (of (y e)) := by
    rw [isUnit_iff_isUnit_det,WittVector.isUnit_iff_coeff_zero]
    refine unit _ fun i => ?_
    change (note _ i).toRingHom _ ≠ 0
    rw [← WittVector.map_coeff,RingHom.map_det,he]
    exact ((WittVector.isUnit_iff_coeff_zero ..).mp
      ((isUnit_iff_isUnit_det ..).mp (Units.isUnit _))).ne_zero
  exact ⟨fun e => (hu e).unit,fun i => funext fun e => Units.ext (he e i)⟩
