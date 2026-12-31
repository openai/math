module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tooth
import OAI.NumberTheory.Langlands.LatticeModifications.Basis
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Normal
import OAI.NumberTheory.Langlands.Fr.Valuation
import OAI.NumberTheory.Langlands.Fr.Height

/-!
# Degree of the coil and block operations
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Digit Matrix Fr

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "R" => FrameC p

namespace Coil

attribute [local instance] degreeAPI

public lemma ord_tag (t : StringTag p) : Fr.ord t.z.val = 1 := by
  obtain ⟨_,hd,h⟩ := mist_tag t
  have h := near_red (mist_iff.mp h) hd
  rw [Fr.ord,h,pTag_val]
  exact Fr.ord_p

lemma ord_frob (x : R) : Fr.ord (Witt.Frame.frob x) = Fr.ord x := by
  simp [Fr.ord,Witt.Frame.red_frob,Witt.Laurent.digit_frob, p.prop.ne_zero]

public lemma ord_turn (k : ℤ) (x : R) : Fr.ord (turn p k x) = Fr.ord x := by
  induction k using all_int
  · rw [turn_zero]
  rw [turn_add, turn_one, ord_frob]

public lemma deg_twist (k : ℤ) (g : Fr p ι) : deg (twist p k g) = deg g := by
  change Fr.ord ((turn p k).toRingHom.mapMatrix g.val).det = _
  rw [← RingHom.map_det]
  exact ord_turn ..

noncomputable def tick : Rˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (Fr.ord x.val)
  map_one' := Fr.ord_one
  map_mul' x y := Fr.ord_mul x.isUnit y.isUnit

lemma tick_apply (x : Rˣ) : (tick x).toAdd = Fr.ord x.val := rfl

lemma tick_load (t : StringTag p) (n) : (tick (load t.z n)).toAdd = n := by
  have e : Fr.ord (tail t.z).val = 0 := by
    rw [Fr.ord, (normal_tag t).red, ← map_one (Witt.Frame.red _ _)]
    exact Fr.ord_one
  simp [load, tick_apply, Fr.ord_p, ft_val, ord_turn,e]


lemma deg_det (f : Fr p ι) :
    deg f = (tick (GeneralLinearGroup.det f)).toAdd := rfl

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

public lemma deg_amp (d : S.Dial) (z : S.clock.Panel → StringTag p) (b u) :
    deg (GeneralLinearGroup.scalar ι (amplitude d (fun i => (z i).z) b u)) =
      Fintype.card ι * d.swing b p u := by
  simp [deg_det, GeneralLinearGroup.det_scalar,
    amplitude_eq, single, tick_load, Dial.swing]

lemma det_split (x y : S.Rows R) :
    GeneralLinearGroup.det (S.splitW (x,y)) =
      (∏ i, GeneralLinearGroup.det (x (S.idxEmb i))) *
      (∏ i, GeneralLinearGroup.det ((y (S.idxEmb i))⁻¹)) := by
  apply Units.ext
  rw [Units.val_mul,Units.coe_prod,Units.coe_prod]
  exact S.det_splitW _

public lemma deg_split (x y : S.Rows R) :
    deg (S.splitW (x,y)) = Scope.vertexDeg x - Scope.vertexDeg y := by
  simp [deg_det,det_split,Scope.vertexDeg,sub_eq_add_neg]

public lemma deg_combine (l : S.Scope p) (x y : S.Rows R) :
    deg (l.combine (x,y)) = Scope.vertexDeg x - Scope.vertexDeg y := by
  change deg (l.Bf⁻¹ * S.splitW (x,y) * l.Bf⁻¹⁻¹) = _
  rw [deg_mul,deg_mul,deg_inv,inv_inv,deg_split]
  omega

end Coil
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
