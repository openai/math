module

public import OAI.NumberTheory.Langlands.LatticeModifications.VAlignment
public import OAI.NumberTheory.Langlands.LatticeModifications.Modify

/-! # Two frames along a step of the travel matrix -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile.VertexData

open AG Lat Baton
open Step.Edge (src dst)
open Step

variable {p n : ℕ} [Fact p.Prime] {E : Type} {P : Profile n E}
  {A B : Type} [CommRing A] [CommRing B]

def height (t : ℤ) : MatUnit n (Ghost p A) :=
  MatUnit.aut.symm (scale t)

lemma height_mul_comm (r : MatUnit n (Ghost p A)) (t : ℤ) :
    height t * r = r * height t := by
  apply MatUnit.aut.injective
  unfold height
  rw [map_mul,map_mul,MulEquiv.apply_symm_apply]
  apply LinearEquiv.ext
  intro x
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, scale_apply,scale_apply,map_smul]

lemma height_mul_col (t : ℤ) (r : MatUnit n (Ghost p A)) (j) :
    (height t * r).val.col j = scale t (r.val.col j) := by
  rw [← Matrix.mulVec_single_one, ← MatUnit.aut_apply, map_mul,
    LinearEquiv.mul_apply, height, MulEquiv.apply_symm_apply, MatUnit.aut_apply,
    Matrix.mulVec_single_one]

lemma height_mul (t : ℤ) (r : MatUnit n (Ghost p A)) (i j) :
    (height t * r).val i j = (power p A t).val * r.val i j :=
  congrFun (height_mul_col t r j) i

lemma map_height (t : ℤ) (f : A →+* B) :
    MatUnit.map (Ghost.map f) (height t) = (height t : MatUnit n (Ghost p B)) := by
  conv_lhs => rw [← mul_one (height t)]
  conv_rhs => rw [← mul_one (height t)]
  ext i j : 2
  change Ghost.map (p:=p) f _ = _
  rw [height_mul, height_mul, map_mul,map_power]
  simp [Matrix.one_apply]

variable (x : P.VertexData (WittVector p A)) (j : P.Leg)

def crown : MatUnit n (Ghost p A) :=
  (x.walker j.castSucc * emit (x.before (.inl j))) (P.word.get j).factor

def heel : MatUnit n (Ghost p A) :=
  height (P.word.get j).grShift * x.walker j.succ (P.word.get j).factor

lemma heel_col [DecidableEq E] (k) :
    (x.heel j).val.col k =
      if (P.word.get j).High (P.word.get j).factor k
        then scale 1 ((x.crown j).val.col k)
        else (x.crown j).val.col k := by
  rw [heel, walker_succ, Pi.mul_apply]
  change (height _ * (x.crown j * _)).val.col k = _
  funext i
  let s := P.word.get j
  change (height s.grShift * (x.crown j * (s.diag _) s.factor)).val i k =
    (if s.High s.factor k then _ else (_ : Vec p n A)) i
  rw [height_mul, Units.val_mul]
  have e := s.matrix_diag (power p A 1) s.factor
  change (s.diag (power p A 1) _).val = _ at e
  rw [e, Matrix.mul_diagonal]
  by_cases hk : k.val < s.rank <;> cases d : s.down <;>
    simp [grShift,High,hk,d,scale_apply, Matrix.col, mul_comm]
  rw [← show (power p A 1).val = (p : Ghost p A) by simp, ← mul_assoc, Units.mul_inv, one_mul]

lemma map_emit (f : A →+* B) (g : GaugeW p n E A) :
    Gauge.map (Ghost.map f) (emit g) = emit (Gauge.map (WittVector.map f) g) := by
  ext e i j : 3
  exact Ghost.map_witt f _

lemma map_crown (f : A →+* B) :
    MatUnit.map (Ghost.map f) (x.crown j) = (map (WittVector.map f) x).crown j := by
  unfold crown
  change Gauge.map (Ghost.map f) (x.walker j.castSucc * emit (x.before (.inl j))) _ = _
  rw [map_mul, map_walker, map_emit]
  rfl

lemma map_heel (f : A →+* B) :
    MatUnit.map (Ghost.map f) (x.heel j) = (map (WittVector.map f) x).heel j := by
  rw [heel, map_mul, map_height, heel, ←map_walker]
  rfl

variable [ZeroCast A p] [PerfectRing A p]

lemma crown_steps :
    x.steps.v j.castSucc (P.word.get j).factor = ofFrame (x.crown j) := by
  rw [steps_v]
  exact (ofFrame_eq_iff ..).mpr ⟨_,rfl⟩

lemma frame_height (t : ℤ) (r : MatUnit n (Ghost p A)) :
    ofFrame (height t * r) = shrinkBy t (ofFrame r) := by
  rw [ofFrame_mul, gauge, height, MulEquiv.apply_symm_apply]
  rfl

lemma heel_steps :
    shrinkBy (P.word.get j).grShift (x.steps.v j.succ (P.word.get j).factor) =
      ofFrame (x.heel j) := by
  rw [steps_v,heel,frame_height]
  rfl

lemma crown_erase (k) (hk : ¬ (P.word.get j).High (P.word.get j).factor k) :
    (x.crown j).val.col k ∈ (ofFrame (x.heel j)).sub := by
  classical
  have e := x.heel_col j k
  rw [ite_eq_right hk] at e
  rw [← e]
  exact Columns.col_mem ..

lemma heel_erase (k) (hk : (P.word.get j).High (P.word.get j).factor k) :
    (x.heel j).val.col k ∈ (shrinkBy 1 (ofFrame (x.crown j))).sub := by
  classical
  rw [heel_col, ite_eq_left hk, ←frame_height, ←height_mul_col]
  exact Columns.col_mem ..

variable {x} {y : P.VertexData (WittVector p A)} {g : GaugeW p n E A}
    {a : P.Baton p A}

lemma crown_move (s : Sends ⊤ x y g a) :
    emit g (P.word.get j).factor * x.crown j =
      y.crown j * emit (src (a.edge (.inl j))) (P.word.get j).factor := by
  unfold crown
  rw [← Pi.mul_apply, ← Pi.mul_apply _ (emit (src _)), ← mul_assoc, ← s.arrives]
  erw [←(exact_iff.mp s).1 (.inl j), pass, atPanel]
  simp only [map_mul,map_inv,mul_assoc,mul_inv_cancel_left]

lemma heel_move (s : Sends ⊤ x y g a) :
    emit g (P.word.get j).factor * x.heel j =
      y.heel j * emit (dst (a.edge (.inl j))) (P.word.get j).factor := by
  rw [heel, heel, ←mul_assoc, ←height_mul_comm,mul_assoc, mul_assoc,
    ← Pi.mul_apply, ←s.arrives]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Profile.VertexData
