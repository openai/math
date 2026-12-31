module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Collar
public import OAI.NumberTheory.Langlands.LatticeModifications.TransferVoltage

/-!
# Voltage of an exact background reading
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.Shape.Changes

variable {R : Roster} {S : Shape R} {A B : Type} [CommRing A] [CommRing B]

def lowEval (a : S.Changes (WittVector R.p A)) (i : S.Panel) : A :=
  WittVector.constantCoeff (((S.profile i.1).step i.2).lowMinor ((a i.1).1 i.2).2)

lemma lowEval_map (a : S.Changes (WittVector R.p A)) (i : S.Panel) (f : A →+* B) :
    lowEval (map (WittVector.map f) a) i = f (lowEval a i) := by
  have h (x) : f (WittVector.constantCoeff (p := R.p) x) =
      WittVector.constantCoeff (WittVector.map f x) := by simp
  rw [lowEval,lowEval,h,Step.map_lowMinor _ (WittVector.map f)]; rfl

lemma lowEval_one (i : S.Panel) : lowEval (1 : S.Changes (WittVector R.p A)) i = 1 := by
  unfold lowEval Step.lowMinor
  change WittVector.constantCoeff (((Gauge.matrix 1 _).submatrix _ _).det) = _
  rw [map_one,Pi.one_apply,Matrix.submatrix_one _ Subtype.val_injective,Matrix.det_one,map_one]

end Wall.Shape.Changes

namespace Wall.Backdrop

open AlgebraicGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {D : CFF.FunctionField R.k} {T U : Finset D.Places}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

variable {b : Backdrop S D T} {Γ : CFF.Frame F.K U A} {h : T ⊆ U}
  {u : (residual S F).MerTune (F.perf A)}

lemma order_genActor (b : Backdrop S D T) (i w) :
    D.ord w (Changes.lowEval (b.genActor w) i) = b.order i w := by
  rw [Changes.lowEval,genActor_dst]; rfl

namespace Reading

lemma voltage (hx : b.Reading Γ h u) (i z) :
    (u.map (F.eval z)).voltage i = Γ.slope (fun w => (b.order i w : ℝ)) (Berk.pt z) := by
  obtain ⟨a,ha,e⟩ := hx.transfer z
  obtain ⟨hpos,hv⟩ := ha.voltage_spec i
  rw [show (residual S F).tag i = Tag.residual _ _ from rfl,
    Tag.norm_theta_residual,Step.map_lowMinor] at hpos hv
  change 0 < ‖Changes.lowEval (Changes.map WB.witt a) i‖ at hpos
  change _ = -Real.log ‖Changes.lowEval (Changes.map WB.witt a) i‖ at hv
  rw [e] at hv hpos
  rw [hv,Γ.slope_pt]
  by_cases hw : (Γ.branch z).w ∈ T
  · have hu := h hw
    have hp := Γ.valid z hu
    rw [ite_eq_left hu]
    rw [b.evalActor_on _ _ hp,Changes.lowEval_map,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,D.evalField_apply] at hpos ⊢
    rw [D.norm_eval _ (fun he => by rw [he,D.eval_zero,norm_zero] at hpos; exact lt_irrefl _ hpos),
      order_genActor, Real.log_rpow hp]
    unfold CFF.Branch.length
    ring
  · rw [b.evalActor_off _ _ hw,Changes.lowEval_one]
    split <;> simp [b.order_off hw]

def path (hx : b.Reading Γ h u) : (residual S F).Path A where
  tune := u
  strings z := (b.localTune (Γ.branch z)).toFramed.strings
  match_strings z i := by
    obtain ⟨_,ht,-⟩ := hx.transfer z
    rw [ht.string]
    exact (Tags.Framed.map_string _ _).symm

end Reading
end Wall.Backdrop
end OAI.NumberTheory.Langlands.LatticeModifications
