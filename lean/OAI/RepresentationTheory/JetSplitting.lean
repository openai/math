import OAI.RepresentationTheory.Graded.MatrixJets
import OAI.RepresentationTheory.Graded.SemidirectProduct

/-!
Splitting a matrix jet into its constant term and a jet in the kernel of evaluation.
-/

/-! Diagonal quotient of the jet group. -/

namespace OAI.RepresentationTheory.Graded.GL2Jet

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2

section Stabilizer
variable {S : Type} [CommRing S] {q : (MatrixTwo S)ˣ}
  (h : Ad q (matrixUnit 0 0) = matrixUnit 0 0)

include h

private theorem stabil_one : Ad q (matrixUnit 1 1) = matrixUnit 1 1 := by
  rw [e_one, map_sub, map_one, h]

private theorem stabil_cross (i j k l : Fin 2) :
    Ad q (matrixUnit 0 1) i j * Ad q (matrixUnit 1 0) k l =
      matrixUnit 0 0 i l * matrixUnit 1 1 k j := by
  calc
    _ = Ad q (matrixUnit 0 0) i l * Ad q (matrixUnit 1 1) k j := by simp only [Ad_e]; ring
    _ = _ := by rw [h, stabil_one h]

def ratio (q : (MatrixTwo S)ˣ) (h : Ad q (matrixUnit 0 0) = matrixUnit 0 0) : Sˣ where
  val := Ad q (matrixUnit 0 1) 0 1
  inv := Ad q (matrixUnit 1 0) 1 0
  val_inv := by rw [stabil_cross h]; simp [matrixUnit]
  inv_val := by rw [mul_comm, stabil_cross h]; simp [matrixUnit]

theorem stabil_Ad (i j : Fin 2) :
    Ad q (matrixUnit i j) = Ad (diagFirst (ratio q h)) (matrixUnit i j) := by
  revert i j
  simp only [Fin.forall_fin_two, Ad_diagFirst₀, Ad_diagFirst₁, Ad_diagFirst₂]
  refine ⟨⟨h, ?_⟩, ⟨?_, stabil_one h⟩⟩
  · ext a b
    apply (ratio q h)⁻¹ |>.isUnit.mul_left_cancel
    rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_comm, show ((ratio q h)⁻¹).val = Ad q (matrixUnit 1 0) 1 0 from rfl, stabil_cross h]
    fin_cases a <;> fin_cases b <;> simp [matrixUnit]
  · ext a b
    apply (ratio q h).isUnit.mul_left_cancel
    rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul]
    change Ad q (matrixUnit 0 1) 0 1 * _ = _
    rw [stabil_cross h]
    fin_cases a <;> fin_cases b <;> simp [matrixUnit]

end Stabilizer

/-- Jet projector. -/
def flag (q : InvertibleSeries) : MatrixSeries := Ad q (matrixUnit 0 0)

theorem flag_sq (q : InvertibleSeries) : flag q * flag q = flag q := by
  unfold flag
  rw [← map_mul]
  simp only [matrixUnit, Matrix.single_mul_single_same, one_mul]

theorem flag_mul_pinch (q : InvertibleSeries) (t : T) : flag (q * diagFirst t) = flag q := by
  rw [flag, Ad_mul, Ad_diagFirst₀]
  rfl

private def conjugator (x : MatrixSeries) : MatrixSeries :=
  x * constantMatrix (constantCoeff x) + (1 - x) * (1 - constantMatrix (constantCoeff x))

private theorem constantCoeff_conjugator {x : MatrixSeries} (h : x * x = x) :
    constantCoeff (conjugator x) = 1 := by
  have h' : constantCoeff x * constantCoeff x = constantCoeff x := by rw [← map_mul, h]
  unfold conjugator
  simp only [map_add, map_mul, constantCoeff_constantMatrix, map_sub, map_one]
  rw [h', mul_sub, mul_one, sub_mul, one_mul, h', sub_self, sub_zero, add_sub_cancel]

private theorem conjugator_swap {x : MatrixSeries} (h : x * x = x) :
    conjugator x * constantMatrix (constantCoeff x) = x * conjugator x := by
  have h' :
      constantMatrix (constantCoeff x) * constantMatrix (constantCoeff x) =
        constantMatrix (constantCoeff x) := by
    rw [← map_mul, ← map_mul, h]
  unfold conjugator
  conv =>
    lhs
    rw [add_mul, mul_assoc, h', mul_assoc, sub_mul _ (constantMatrix (constantCoeff x)), one_mul,
        h',
        sub_self, mul_zero, add_zero]
  rw [mul_add, ← mul_assoc, h, ← mul_assoc, mul_sub x, mul_one, h,
      sub_self, zero_mul, add_zero]

/-- Parallel lift. -/
def conjugatorUnit (q : InvertibleSeries) : InvertibleSeries :=
  (show IsUnit (conjugator (flag q)) by
    rw [isUnit_iff_constantCoeff, constantCoeff_conjugator (flag_sq q)]
    exact isUnit_one).unit

private theorem conjugator_val (q : InvertibleSeries) :
    (conjugatorUnit q).val = conjugator (flag q) := rfl

theorem base_conjugator (q : InvertibleSeries) : base (conjugatorUnit q) = 1 :=
  Units.ext (constantCoeff_conjugator (flag_sq q))

theorem reg_conjugator {Q : CoordinateRing InvertibleSeries} (he : RegularMatrixSeries Q flag) :
    IsRegular Q proj conjugatorUnit := by
  apply reg_full
  · have hb := RegularMatrixSeries.of_constantMatrix he.to_constantCoeff
    exact (he.mul hb).add (((RegularMatrixSeries.const 1).sub he).mul
        ((RegularMatrixSeries.const 1).sub hb))
  · simp only [base_conjugator]
    exact IsPolynomial.const _

private def stage (q : InvertibleSeries) : InvertibleSeries :=
  conjugatorUnit q * constantUnit (base q)

private theorem flag_stage (q : InvertibleSeries) : flag (stage q) = flag q := by
  have h :
      Ad (constantUnit (base q)) (matrixUnit 0 0) = constantMatrix (constantCoeff (flag q)) := by
    rw [flag, constantCoeff_Ad, constantCoeff_e, constantMatrix_Ad, constantMatrix_e]
  have h' :
      (conjugatorUnit q).val * constantMatrix (constantCoeff (flag q)) = flag q *
        (conjugatorUnit q).val :=
    conjugator_swap (flag_sq q)
  rw [flag, stage, Ad_mul, h, Ad_apply, h', mul_assoc, Units.val_inv, mul_one]

private def diff (q : InvertibleSeries) : InvertibleSeries := (stage q)⁻¹ * q

private theorem diff_stabil (q : InvertibleSeries) : flag (diff q) = matrixUnit 0 0 := by
  rw [flag, diff, Ad_mul]
  change Ad _ (flag q) = _
  rw [← flag_stage q, flag, ← Ad_mul, inv_mul_cancel, Ad_one]

private theorem base_diff (q : InvertibleSeries) : base (diff q) = 1 := by
  simp [diff, stage, base_conjugator]

private theorem reg_stage : IsRegular proj proj stage := by
  have hs : IsRegular proj proj conjugatorUnit := reg_conjugator (regular_Ad 0 0)
  have hc := reg_constantUnit.comp reg_base
  have hp := hs.pair hc
  have h := proj_regular.reg_mul.comp hp
  exact h

private theorem reg_diff : IsRegular proj proj diff := by
  have hp := (proj_regular.reg_inv.comp reg_stage).pair (IsRegular.id (O := proj))
  have h := proj_regular.reg_mul.comp hp
  exact h

/-- Positive diagonal adjustment. -/
def tail (q : InvertibleSeries) : T := ratio (diff q) (diff_stabil q)

theorem reg_tail : IsRegular proj tor tail :=
  reg_tor.mpr
    ⟨((regular_Ad 0 1).comp reg_diff).entry 0 1,
     ((regular_Ad 1 0).comp reg_diff).entry 1 0⟩

theorem torBase_tail (q : InvertibleSeries) : torBase (tail q) = 1 := by
  apply Units.ext
  change constantCoeff (Ad (diff q) (matrixUnit 0 1)) 0 1 = 1
  rw [constantCoeff_Ad, base_diff, constantCoeff_e, Ad_one]
  simp [matrixUnit]

theorem tail_mul (q : InvertibleSeries) (t : T) (ht : torBase t = 1) :
    tail (q * diagFirst t) = tail q * t := by
  have hs : conjugatorUnit (q * diagFirst t) = conjugatorUnit q := by
    apply Units.ext
    rw [conjugator_val, conjugator_val, flag_mul_pinch]
  have hd : diff (q * diagFirst t) = diff q * diagFirst t := by
    simp [diff, stage, base_pinch, ht, hs, mul_assoc]
  apply Units.ext
  change Ad (diff _) (matrixUnit 0 1) 0 1 = Ad (diff q) (matrixUnit 0 1) 0 1 * _
  rw [hd, Ad_mul, Ad_diagFirst₁, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem tail_adjust (q : InvertibleSeries) (i j : Fin 2) :
    Ad (conjugatorUnit q * constantUnit (base q) * diagFirst (tail q)) (matrixUnit i j) =
      Ad q (matrixUnit i j) := by
  change Ad (stage q * diagFirst (ratio _ (diff_stabil q))) _ = _
  rw [Ad_mul, ← stabil_Ad (diff_stabil q), ← Ad_mul, diff, mul_inv_cancel_left]

/-- Every right-diagonal invariant is regular in the projector alone. -/
theorem flag_invariant
    {Q : CoordinateRing InvertibleSeries} (he : RegularMatrixSeries Q flag)
    {f : InvertibleSeries → ℂ} (hf : f ∈ proj)
    (hi : ∀ q t, f (q * diagFirst t) = f q) : f ∈ Q := by
  let H (q : InvertibleSeries) (g : G) : ℂ := f (conjugatorUnit q * constantUnit g)
  have h_poly (q : InvertibleSeries) : H q ∈ coord True := by
    have hp :=
      (IsRegular.const (O := coord True) (P := proj) (conjugatorUnit q)).pair reg_constantUnit
    exact proj_regular.reg_mul.comp hp hf
  have h_inv (q : InvertibleSeries) (t : ℂˣ) (g : G) : H q (g * diagFirst t) = H q g := by
    unfold H; rw [map_mul, constantUnit_pinch, ← mul_assoc, hi]
  let B : CoordinateRing G := Q.comap (IsRegular.pre base)
  have hb : IsPolynomial B (fun g => Ad g (matrixUnit 0 0)) := by
    refine IsPolynomial.matrix fun i j => IsPolynomial.scalar.mpr ?_
    change (fun q => Ad (base q) (matrixUnit 0 0) i j) ∈ Q
    have h : IsPolynomial Q (fun q => Ad (base q) (matrixUnit 0 0)) :=
      he.to_constantCoeff.congr fun _ => by rw [flag, constantCoeff_Ad, constantCoeff_e]
    exact IsPolynomial.scalar.mp (h.map (Matrix.entryLinearMap ℂ _ i j))
  have h_right (q : InvertibleSeries) : IsPolynomial Q (fun p => H q (base p)) := by
    have h := GL2.projector hb (h_poly q) (h_inv q)
    exact IsPolynomial.scalar.mpr h
  have h_both : IsPolynomial (Q.prod proj) (fun p => H p.1 (base p.2)) := by
    have h₁ := (reg_conjugator he).comp (IsRegular.fst (P := proj))
    have h₂ := (reg_constantUnit.comp reg_base).comp (IsRegular.snd (O := Q))
    have h := proj_regular.reg_mul.comp (h₁.pair h₂) hf
    exact IsPolynomial.scalar.mpr h
  have h_left : IsPolynomial Q (fun q p => H q (base p)) := h_both.curry
  have hd := (h_left.uncurry h_right).comp (IsRegular.id.pair IsRegular.id)
  change IsPolynomial Q (fun q => H q (base q)) at hd
  refine IsPolynomial.scalar.mp (hd.congr fun q => ?_)
  unfold H
  rw [← hi _ (tail q)]
  exact eq_of_Ad (IsPolynomial.scalar.mpr hf) (tail_adjust q)

theorem poly_flag
    {Q : CoordinateRing InvertibleSeries} (he : RegularMatrixSeries Q flag)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {f : InvertibleSeries → V} (hf : IsPolynomial proj f)
    (hi : ∀ q t, f (q * diagFirst t) = f q) : IsPolynomial Q f :=
  IsPolynomial.of_dual (hf.mono le_top) fun l =>
    flag_invariant he (IsPolynomial.scalar.mp (hf.map l)) fun q t =>
      congrArg l (hi q t)

end

end OAI.RepresentationTheory.Graded.GL2Jet

/-! Jet split groups. -/

namespace OAI.RepresentationTheory

noncomputable section

open scoped Classical

namespace Algebraic

variable {X Y Z : Type} {O : CoordinateRing X} {Q : CoordinateRing Z}

/-- Pulled-back coordinates. -/
def CoordinateRing.induced (O : CoordinateRing X) (p : Y → X) : CoordinateRing Y :=
  O.map (IsRegular.pre p)

theorem IsRegular.induced (O : CoordinateRing X) (p : Y → X) : IsRegular (O.induced p) O p :=
  fun _ h => ⟨_, h, rfl⟩

theorem reg_induced {p : Y → X} {u : Z → Y} :
    IsRegular Q (O.induced p) u ↔ IsRegular Q O (fun z => p (u z)) := by
  refine ⟨fun h => (IsRegular.induced O p).comp h, ?_⟩
  rintro h _ ⟨_, ha, rfl⟩
  exact h ha

end Algebraic

namespace Graded
open Algebraic

section
variable {P G : Type} [Group P] [Group G] {S : DilationGroup P} {O : CoordinateRing G}

structure SplitProjection (S : DilationGroup P) (O : CoordinateRing G) where
  base : P →* G
  con : G →* P
  reductive : Reductive O
  reg_base : IsRegular S.O O base
  reg_con : IsRegular O S.O con
  base_con (g) : base (con g) = g
  dilate_zero (x) : S.dilate 0 x = con (base x)

namespace SplitProjection
variable (F : SplitProjection S O)

theorem base_dilate (t : ℂ) (x : P) : F.base (S.dilate t x) = F.base x := by
  refine Function.LeftInverse.injective F.base_con ?_
  rw [← F.dilate_zero, ← F.dilate_zero, ← S.dilate_mul, zero_mul]

theorem dilate_con (t : ℂ) (g : G) : S.dilate t (F.con g) = F.con g := by
  have : S.dilate 0 (F.con g) = F.con g := by rw [F.dilate_zero,F.base_con]
  rw [← this, ← S.dilate_mul, mul_zero]

abbrev inc := F.base.ker.subtype

def kernel : DilationGroup F.base.ker where
  O := S.O.induced F.inc
  regular :=
    { reg_mul := reg_induced.mpr (S.regular.reg_mul.comp
        (((IsRegular.induced _ _).comp IsRegular.fst).pair ((IsRegular.induced _ _).comp IsRegular.snd)))
      reg_inv := reg_induced.mpr (S.regular.reg_inv.comp (IsRegular.induced _ _)) }
  dilate t :=
    ((S.dilate t).comp F.inc).codRestrict F.base.ker (fun y =>
      MonoidHom.mem_ker.mpr ((F.base_dilate t y.val).trans y.property))
  dilate_one _ := Subtype.ext (S.dilate_one _)
  dilate_mul _ _ _ := Subtype.ext (S.dilate_mul ..)
  reg_dilate := reg_induced.mpr
    (S.reg_dilate.comp (IsRegular.fst.pair ((IsRegular.induced _ _).comp IsRegular.snd)))

def split : SemidirectProduct S F.kernel O where
  positive y := Subtype.ext (show S.dilate 0 y.val = 1 by
    rw [F.dilate_zero, MonoidHom.mem_ker.mp y.property, map_one])
  reductive := F.reductive
  inc := F.inc
  con := F.con
  base := F.base
  tail x := ⟨(F.con (F.base x))⁻¹ * x, by simp [F.base_con]⟩
  arrow := ⟨IsRegular.induced _ _, fun _ _ => rfl⟩
  reg_con := F.reg_con
  dilate_con := F.dilate_con
  reg_base := F.reg_base
  reg_tail := reg_induced.mpr (S.regular.reg_mul.comp
    ((S.regular.reg_inv.comp (F.reg_con.comp F.reg_base)).pair IsRegular.id))
  base_con := F.base_con
  base_inc y := y.property
  tail_inc y := Subtype.ext (by simp [inc, MonoidHom.mem_ker.mp y.property])
  combine x := mul_inv_cancel_left _ _

end SplitProjection

end

namespace GL2Jet
open Algebraic.GL2

def dilationGroup : DilationGroup InvertibleSeries :=
  ⟨proj, proj_regular, dilate, dilate_one, dilate_mul, reg_dilate⟩

def splitProjection : SplitProjection dilationGroup (coord True) :=
  ⟨base, constantUnit, reductive True, reg_base, reg_constantUnit, base_constantUnit, dilate_zero⟩

abbrev BasedJet : Type := base.ker

def basedJets : DilationGroup BasedJet := splitProjection.kernel

def split : SemidirectProduct dilationGroup basedJets (coord True) := splitProjection.split

@[simp] theorem base_n (y : BasedJet) : base y.val = 1 := y.property

@[simp] theorem basedJets_dilate (t : ℂ) (y : BasedJet) :
    (basedJets.dilate t y).val = dilate t y.val := rfl

@[simp] theorem basedJets_ad (g : G) (y : BasedJet) :
    (split.reductiveAction.ad g y).val = constantUnit g * y.val * (constantUnit g)⁻¹ :=
  split.inc_reductiveAction_ad g y

theorem reg_basedJets {X : Type} {Q : CoordinateRing X} {u : X → BasedJet} :
    IsRegular Q basedJets.O u ↔ IsRegular Q proj (fun x => (u x).val) :=
  reg_induced

def torDilationGroup : DilationGroup T :=
  ⟨tor, tor_regular, torDilate, torDilate_one, torDilate_mul, reg_torDilate⟩

def torSplitProjection : SplitProjection torDilationGroup puncturedLine :=
  ⟨torBase, torConstantUnit, puncturedLine_red, reg_torBase, reg_torConstantUnit,
      torBase_torConstantUnit, torDilate_zero⟩

abbrev TorN : Type := torBase.ker

def torBasedJets : DilationGroup TorN := torSplitProjection.kernel

def torSplit : SemidirectProduct torDilationGroup torBasedJets puncturedLine :=
  torSplitProjection.split

@[simp] theorem torBase_n (y : TorN) : torBase y.val = 1 := y.property

theorem reg_torBasedJets {X : Type} {Q : CoordinateRing X} {u : X → TorN} :
    IsRegular Q torBasedJets.O u ↔ IsRegular Q tor (fun x => (u x).val) :=
  reg_induced

def torPinch : torSplit.Map split where
  p := diagFirst
  n := (diagFirst.comp torBase.ker.subtype).codRestrict base.ker
    (fun y => by simp [base_pinch])
  g := diagFirst
  arrow := ⟨reg_pinch, fun t y => (dilate_pinch t y).symm⟩
  inc _ := rfl
  con z := (constantUnit_pinch z).symm

@[simp] theorem torPinch_n (y : TorN) :
    (torPinch.n y).val = diagFirst y.val := rfl

def torKernelPart (q : InvertibleSeries) : TorN := ⟨tail q, torBase_tail q⟩

theorem reg_torKernelPart : IsRegular proj torBasedJets.O torKernelPart :=
  reg_torBasedJets.mpr reg_tail

theorem torKernelPart_mul (q : InvertibleSeries) (y : TorN) :
    torKernelPart (q * diagFirst y.val) = torKernelPart q * y :=
  Subtype.ext (tail_mul q y.val y.property)

end GL2Jet
end Graded

end

end OAI.RepresentationTheory
