module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactOrigin
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactReturn
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactNative
public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellArch
public import OAI.NumberTheory.Transcendence.MumfordTate.M.EtFormula
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysFacts

/-!
# Actual lifts from cell transport
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)


open AlgebraicGeometry MeasureET ArithKit Deep Module

variable [Betti.StiffGeometry] [RealizationKit] [EtCellPBC.{0}]
  {K : IntermediateField ℚ ℂ} [NumberField K]
  {S : Setup} {F : Frame S.toStage S.indices}
  {r : Route S.base}

lemma agrees_basis (h : Agree S F) (y : TracePt S.base.line)
    (f : y.Hom (cx _ r.x)) (p : Nat.Primes) (j) :
    F.basis p (leg S.toStage y)
      ((walk _ r.path).trans f.embedding.path.symm) j =
        (S.atPt y.x).BET (Sp.pt f.f) p S.r
          (S.atBasis _ _ f.map_x r.path j) := by
  have k : Crosses S.toStage f.map_x r.path ((walk _ r.path).trans f.embedding.path.symm) :=
    Return.undo ..
  rw [F.basis_apply,h,Setup.atBasis_apply,Setup.atBasis_apply,tr_BET S.toStage k]

omit [Betti.StiffGeometry] [RealizationKit] in
lemma coords_return {y : TracePt S.base.line}
    (p : Nat.Primes) (v : y.Hom y) (a : Arrow S.base y) (g : Γ S.base)
    (eq : g.trans a = a.trans v.embedding.path) :
    let b := F.transport.basis p a
    LinearMap.toMatrix b b ((S.change v.f v.map_x).pullET p S.r) =
      (GeneralLinearGroup.map (qPr p) (F.transport.rhoC g)).val := by
  dsimp only
  have e : (kit S.base).pre a g = (kit S.base).changePt v a := eq
  rw [← F.transport.basis_pre p a, e]
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.toMatrix_apply, BaseTransport.basis_change]

lemma agrees_return (h : Agree S F) (hx : r.z ∈ K) (p : Nat.Primes) (σ : GK K) :
    let b := S.atBasis (algebraMap K ℂ) ⟨_,hx⟩ (z := r.x) rfl r.path
    (S.atPt _).etTrans p σ.val b b =
      GeneralLinearGroup.map (ZHat.localMap p) (F.rho (Return.loop r hx σ)) := by
  intro b
  let y := Return.endpoint r.x (nf_le_qbar K hx)
  let a := Return.there r (nf_le_qbar K hx)
  let v := Return.automorphism _ hx σ
  let i := (IntermediateField.inclusion (nf_le_qbar K)).toRingHom
  have ht : (Sp.map i).pt Cell.qbarPt = Sp.pt (algebraMap K ℂ) := Geo.hol_pt_comp rfl
  have hv : v.f.comp i = i := RingHom.ext fun x => (mem_GK _).mp σ.prop _ x.prop
  let f := S.change i (show i ⟨_,hx⟩ = y.x from rfl)
  have e := Cell.expresses_etTrans_two f f p (σ := σ.val) ht ht (S.change v.f v.map_x) _
    (S.change_comp hv _ _ _) b b
  let d := F.transport.basis p a
  have u (j) : f.etLift p S.r ht (b j) = d j := by
    rw [Cell.Along.etLift_apply]
    refine Eq.trans ?_ (agrees_basis (r := r) h y (Return.toComplex ..) p j).symm
    exact congrArg _ (S.change_atBasis (z := r.x) rfl rfl i rfl ht r.path j)
  simp_rw [u] at e
  exact Units.ext ((e.unique (Expresses.toMatrix ..) d.linearIndependent).trans
    (coords_return (F := F) p v a _ (Return.loop_there ..)))

namespace Fort

variable {B : L.Base} {D : Fort B} (pp : PP) [SysFacts pp] [Native]

lemma Ok.cell_lift (o : D.Ok) (p : D.S.Prepared)
    {F} (h : Agree D.S F) :
    ∃ L, D.FromCell pp L ∧ L.rho = F.rho := by
  have d : D.S.Describes D.e D.A := o.describes
  let L : Lift D.S.base D.S.indices := ⟨F.rho, fun K _ r hx =>
    (d.frames (z := r.x) (show algebraMap K ℂ ⟨r.z,hx⟩ = r.z from rfl) r.path).sys pp K⟩
  have v : L.Valid pp D.native := by
    refine ⟨F.continuous_rho, fun γ => congrArg Units.val (h.rho_arch p γ),
      fun K _ r hx => Cell.Frames.sys_geometric _ _ (nf_le_qbar K) .val,
      fun _ _ _ _ => d.frames_period .., ?_⟩
    intro K _ r hx σ ℓ
    dsimp only [L]
    rw [Cell.Frames.sys_rhoAdic,d.frames_b]
    exact agrees_return h hx ℓ σ
  exact ⟨L, ⟨o,(Native.facts o).travels,(Native.facts o).runs,v,
    fun {_} _ _ _ _ => rfl,
    inferInstance,F,rfl,fun {_} y _ => agrees_basis h y⟩, rfl⟩

end Fort
end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
