module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.ScalarDescent
public import OAI.ArithmeticGeometry.Langlands.CpUnram.CpFrame
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.MatchEquiv
import OAI.NumberTheory.Langlands.LatticeModifications.RepIntegral

/-! Split frame as image of the local split basis. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticGeometry.Langlands

open Matrix MGL _root_.OAI.NumberTheory.Langlands.Witt Rep
open scoped Laurent.PAdic

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)
local notation "mg" => GeneralLinearGroup.map

@[expose] def tube : l.v.val.Comp →ₐ[ℚ_[p.val]] FrameC p :=
  (CpUnram.toFrame p).comp l.wint

lemma sender_ok : l.Compatible l.sender := l.theta_sender

lemma Bf_tube :
    l.Bf = mg l.tube.toRingHom (S.Bv l.v) := by
  have h : ∃ f, l.Compatible f := ⟨_,l.sender_ok⟩
  have e : h.choose = l.sender := RingHom.ext fun x =>
    (CpUnram.theta p).injective ((h.choose_spec x).trans (l.sender_ok x).symm)
  rw [Bf, dite_eq_left h, e]
  rfl

private lemma tube_int (x : l.v.val.Comp) (hx : ‖x‖ ≤ 1) (d : ℝ) :
    Fr.IsInt d (l.tube x) := by
  let y : unitBall (CpUnram p) :=
    ⟨l.wint x,(l.isometry_wint.norm_map_of_map_zero (map_zero _) x).trans_le hx⟩
  refine ⟨CpUnram.toAinf p y, ?_⟩
  change (CpUnram.toFrame p) y - _ ∈ _
  rw [CpUnram.frame_toAinf, sub_self]
  exact zero_mem _

lemma Bf_frame_int (d : ℝ) : Fr.IntM d l.Bf.val := by
  rw [l.Bf_tube]
  exact fun i j => tube_int l _ (S.whole_Bv l.v i j) d

lemma Bf_inv_int (d : ℝ) : Fr.IntM d (l.Bf⁻¹).val := by
  rw [l.Bf_tube, ← map_inv]
  exact fun i j => tube_int l _
    (whole_inv (S.whole_Bv l.v) (S.det_Bv l.v l.discF) i j) d

lemma gauge_scan (j) (σ : S.Emb) :
    l.field.gauge j σ = mg (CpUnram.toFrame p).toRingHom
      (mg (l.sound σ).toRingHom (l.localize j (l.above σ))) := by
  rw [l.sound_localize]
  rfl

private lemma insert_map (j) :
    (fun σ => mg l.tube.toRingHom (S.rowsAt l.v (insertPrime (l.localize j)) σ))
      = l.field.gauge j := by
  funext σ
  have h : eval (S.down l.v σ).val.toPlace (insertPrime (l.localize j))
      = l.localize j (S.down l.v σ) :=
    congrFun (primePart_insertPrime _) (S.down l.v σ)
  rw [rowsAt, h, l.gauge_scan]
  rfl

lemma combine_frame (hw : S.IsW S.W) (j) :
    l.combine (l.field.gauge j, l.field.gauge j) =
      Fr.rat (S.Wp p (insertPrime (l.localize j))) := by
  let g := insertPrime (l.localize j)
  have e := congrArg (mg l.tube.toRingHom) (S.Wv l.v hw g)
  have r (x : GL S.Main ℚ_[p.val]) :
      mg l.tube.toRingHom (mg (algebraMap _ _) x) = Fr.rat x :=
    Units.ext (Matrix.ext fun i j => l.tube.commutes (x.val i j))
  rw [map_mul, r, map_mul, ← l.Bf_tube, map_splitW, insert_map] at e
  simpa [combine,mul_assoc] using (eq_inv_mul_iff_mul_eq.mpr e).symm

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
