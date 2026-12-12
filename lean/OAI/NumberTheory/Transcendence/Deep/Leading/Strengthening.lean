module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPSpec
public import OAI.NumberTheory.Transcendence.Deep.Artin.BET
public import OAI.NumberTheory.Transcendence.Deep.Leading.LogGamma
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Tate
import OAI.NumberTheory.Transcendence.Deep.Leading.Scalar
import OAI.NumberTheory.Transcendence.Deep.Leading.Column
import OAI.NumberTheory.Transcendence.Deep.Leading.Criterion
import OAI.NumberTheory.Transcendence.Deep.Absolute.Refract
import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeCross
import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedCross

/-!
# Invertibility and filtered generation of the comparison

We construct a complex endomorphism of Betti cohomology, using:

1. Deligne splitting of mixed Hodge structures.
2. Leading term of the weak p-adic comparison.
3. Complex-valued residue of the period ring and Betti-étale comparison.

The system of endomorphisms preserves products and is nonvanishing
on Tate. By rigidity, it's invertible. This proves surjectivity
on leading terms and hence the filtered generation desired.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep.Leading
open Cell hiding X
open Arith.Local

variable {p : ℕ} [Fact p.Prime]

local notation "k" => Qpbar p
local notation "pt" => Sp.pt (place p)
local notation "R" => BDPlus p

local notation "𝟏" => 𝟙_ (Cell (SchFT (Qpbar p)))

variable (pp : PP) (e : Cyclo p (integers ℂ_[p]))
variable {X Y : Cell (SchFT (Qpbar p))} {i j n : ℤ}
open Geo

variable [pp.Weak] [ArtinKit] [Mixed]

variable (X i) in
def data : LeadingData (algebraMap k R) (π p) (BPos.t e)
    (X.HD i) (Fib X i) (X.HB pt ℂ i) where
  P :=
    { toFun := pp p X i
      map_add' := pp.add
      map_smul' := fun a x => (scalar_one pp).1 a x |>.trans
        (IsScalarTower.algebraMap_smul R a _).symm }
  a := X.period (place p) i
  s := spec X i
  a_bc := X.isBC_period (place p) i
  s_bc := spec_bc X i
  F n := X.FD i n
  S := column (place p) X i
  sub_span n := column_le (place p) X i n
  internal := internal _ _ _
  filtered n _ hx := pp.filtered e n hx
  regular := smul_right_injective _ (t_ne e)

variable (X i) in
def op := (data pp e X i).lead

lemma op_pull (f : X ⟶ Y) (x : Y.HB pt ℂ i) :
    op pp e X i (pullB pt ℂ i f x) = pullB pt ℂ i f (op pp e Y i x) :=
  (data pp e Y i).natural (data pp e X i) (pullB pt ℂ i f)
    (pullD i f) (Fib.pull i f)
    (fun u => (period_pullD _ _ f u).symm)
    (fun u => (pp.pull f u).symm)
    (spec_pull f)
    (fun _ _ hx => pullD_mem_FD f hx)
    (column_maps _ _ _ _ _ _ (mapsHodge_pullB _ _ f))
    x

lemma op_shift (h : n+j=i) (x) :
    op pp e X j (X.shiftB pt ℂ h x) =
      X.shiftB pt ℂ h (op pp e (X.shift n) i x) :=
  (data pp e (X.shift n) i).natural (data pp e X j)
    (X.shiftB pt ℂ h).toLinearMap (X.shiftD h) (Fib.shift X h)
    (fun u => (X.period_shiftD (place p) h u).symm)
    (fun u => (pp.shift h u).symm)
    (spec_shift h)
    (fun _ _ hx => (shiftD_mem_FD h _).mpr hx)
    (column_maps _ _ _ _ _ _ (X.mapsHodge_shiftB _ h))
    x

lemma op_cross (h : i+j=n) (x : X.HB pt ℂ i) (y : Y.HB pt ℂ j) :
    op pp e (X⊗Y) n (crossB pt ℂ h x y) =
      crossB pt ℂ h (op pp e X i x) (op pp e Y j y) :=
  (data pp e X i).bilinear (data pp e Y j) (data pp e (X⊗Y) n)
    (crossB pt ℂ h) (fun a b => crossD h a b) (Fib.pair h)
    (fun a b => (period_crossD (place p) h a b).symm)
    (fun a b => (pp.cross h a b).symm)
    (spec_pair h)
    (fun u v a ha b hb => by
      change _ ∈ (X⊗Y).FD n (↑(u+v : ℕ))
      rw [Nat.cast_add]
      exact crossD_mem_FD h ha hb)
    (fun u v a ha b hb => by
      change _ ∈ column (place p) (X⊗Y) n (u+v)
      rw [column,Nat.cast_add]
      exact Submodule.map₂_le.mp
        ((tripleBilinear_crossB (place p) h).map_column
          ((X⊗Y).isOpposed (place p) n).antiG u v) a ha b hb)
    x y

lemma op_eval (L : ℕ) {x} (hx : x ∈ X.FD i L)
    (hn : ∀ a, i - X.deg a ≤ L) {y}
    (hy : pp p X i x = (BPos.t e : R)^L • y) :
    op pp e X i (X.period (place p) i x) = spec X i y :=
  (data pp e X i).lead_eval (i := L) hx
    (show X.period (place p) i x ∈ column (place p) X i L from by
      rw [column_eq _ _ _ _ hn]
      exact period_mem_F _ _ _ hx)
    hy

lemma op_one : op pp e 𝟏 0 (unitB pt ℂ 1) = unitB pt ℂ 1 := by
  have hx : unitD k 1 ∈ (𝟏).FD 0 0 := by rw [FD_eq_top _ _ le_rfl]; trivial
  have h := op_eval pp e 0 hx (fun _ => le_rfl)
    (y := fiberOne p) (by rw [pow_zero,one_smul,(scalar_one pp).2])
  erw [period_unitD, map_one, spec_one] at h
  exact h

lemma op_gm [LogGammaInj] : ∃ x, op pp e (single (Gm k)) 1 x ≠ 0 := by
  obtain ⟨y, hy, hn⟩ := pp_tate_lead pp e
  have h := op_eval pp e 1 (Gm.dlogD_mem_FD k) (fun _ => le_rfl)
    (y := y) (by rw [pow_one,hy])
  exact ⟨_, h.trans_ne hn⟩

variable (X i) in
def opC := (X.toBC (place p) i).symm.conj (op pp e X i)

lemma toBC_opC (x) :
    X.toBC (place p) i (opC pp e X i x) =
      op pp e X i (X.toBC (place p) i x) :=
  (X.toBC _ _).apply_symm_apply _

def gauge : BaseGauge (place p) where
  act X i := opC pp e X i
  pull := by
    intros
    apply (toBC _ (place p) _).injective
    rw [toBC_opC,toBC_pullC,toBC_pullC,toBC_opC,op_pull]
  shift := by
    intros
    apply (toBC _ (place p) _).injective
    rw [toBC_opC,toBC_shiftC,toBC_shiftC,toBC_opC,op_shift]
  cross := by
    intros
    apply (toBC _ (place p) _).injective
    rw [toBC_opC,toBC_crossC,toBC_crossC,toBC_opC,toBC_opC,op_cross]
  unit := by
    apply (toBC _ (place p) _).injective
    rw [toBC_opC,toBC_oneC,op_one]

lemma toBC_gauge (x) :
    X.toBC (place p) i ((gauge pp e).act X i x) =
      op pp e X i (X.toBC (place p) i x) :=
  toBC_opC ..

variable [LogGammaInj] [GaugeRigidity]

lemma op_surj : Function.Surjective (op pp e X i) := by
  have h : (gauge pp e).chi ≠ 0 := by
    intro hz
    obtain ⟨x,hx⟩ := op_gm pp e
    obtain ⟨x,rfl⟩ := ((single (Gm k)).toBC (place p) 1).surjective x
    apply hx
    rw [← toBC_gauge,BaseGauge.act_Gm,hz,zero_smul,map_zero]
  intro x
  obtain ⟨x,rfl⟩ := (X.toBC (place p) i).surjective x
  obtain ⟨x,rfl⟩ := (GaugeRigidity.bijective _ h X i).2 x
  exact ⟨_, (toBC_gauge ..).symm⟩

lemma gen :
    Submodule.span R {y | ∃ L : ℕ, ∃ x ∈ X.FD i L,
      pp p _ _ x = BPos.t e ^ L • y} = ⊤ := by
  have : Module.Finite R (Fib X i) := fib_finite
  exact (data pp e X i).gen_of_lead (surjective_π p) (jac_π p) (op_surj pp e)

lemma iso : IsBC (algebraMap k (BD p)) (pp.full p X i) := by
  let e := FontaineBase.root p (integers ℂ_[p])
  have := X.finite_HD (place p) i
  have he : BD.inc p (BPos.t e) ≠ 0 :=
    fun h => t_ne e (BD.inj p (h.trans (map_zero _).symm))
  refine ((data pp e X i).iso_of_gen (BD.inc p).toRingHom he
    (isBC_tensorCoeff ((BD.inc p).restrictScalars ℚ_[p])) (gen ..)).congr
      ?_ (fun _ => rfl)
  exact RingHom.ext fun x => AlgHom.commutes (BD.inc p) x

theorem result : pp.Spec where
  smul a x := (scalar_one pp).1 a x
  toWeak := inferInstance
  isBC _ _ _ _ := iso pp
  span e _ _ := gen pp e
  unit _ _ := (scalar_one pp).2.trans et_one.symm

end OAI.NumberTheory.Transcendence.Deep.Leading

namespace OAI.NumberTheory.Transcendence.Deep
open Geo

public theorem PP.Strengthening.assemblyStep
    [ArtinKit] [Mixed] [LogGammaInj] [GaugeRigidity] :
    PP.Strengthening where
  spec pp _ := Leading.result pp

end OAI.NumberTheory.Transcendence.Deep
