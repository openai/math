module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedLoft
public import OAI.NumberTheory.Langlands.LatticeModifications.Landmark
public import OAI.NumberTheory.Langlands.LatticeModifications.PointMarkerAPI.PointLift
public import OAI.NumberTheory.Langlands.LatticeModifications.FullRational

/-! A gauge at a landmark. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space _root_.OAI.NumberTheory.Langlands.Witt
open isoJet hiding pt lower comp_app

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X : Space k} {a t l u : ℕ} {A B : CommAlgCat.{0} k}
  {f : X ⟶ marked p k σ w} {y : pt k ⟶ X}
  (r : MarkRange w a t l) (hf : marked.MapsBounded f a)


/-- A full gauge matching a marker. -/
def Sits (z : over t l f A) (g : ghostGauge p k n E A) : Prop :=
  Witness z.val.1.val g ((fx σ g)⁻¹ * g)

structure Bearing (d : pt k ⟶ stand t l f y) where
  x : Gauge n E (Laurent p (baseAlg k))
  sits : Sits ((d.app ()).val.1) (ghostGauge.rat x)

include r hf in
lemma bearing [PointMarkerAPI p k n E] [IsAlgClosed k]
    (d : pt k ⟶ stand t l f y) : Nonempty (Bearing d) := by
  let z := (d.app (A := baseAlg k) ()).val.1
  obtain ⟨v,e⟩ := PointMarkerAPI.lift_full r z.val.1 (by rw [z.property]; apply hf)
  have h : ((atlas ..).app v).base = latSpace.std p n E _ :=
    (congrArg (fun x => ((atlas ..).app x).base) e).trans (stand_std (d.app ()))
  obtain ⟨x,hx⟩ := full_rat v h
  refine ⟨x,?_⟩
  unfold Sits
  change Witness z.val.1.val ..
  have g := full_witness v
  rw [hx, ← e, inv_mul_eq_iff_eq_mul.mpr g.exact_mark]
  refine ⟨?_,?_,?_,g.path,g.endpoint⟩
  · exact (congrArg (isoJet.lower _).app g.clutch).trans (lower_ofGauge ..)
  · exact (congrArg (isoJet.lower _).app g.key).trans (lower_ofGauge ..)
  · exact (congrArg (isoJet.lower _).app g.mark).trans (lower_ofGauge ..)


variable {d : pt k ⟶ stand t l f y}
namespace Bearing

variable (b : Bearing d)

variable (A) in
def g : ghostGauge p k n E A :=
  (ghostGauge ..).map (fromBase A) (ghostGauge.rat b.x)

set_option backward.isDefEq.respectTransparency.types false in
lemma at_d : Sits ((d.app ()).val.1) (b.g A) := by
  have h := Witness.map b.sits (fromBase A)
  have h' : Sits ((stand ..).map (fromBase A) (d.app ())).val.1 (b.g A) := by
    rw [Gr.base_mul,Gr.base_inv, ← Hom.naturality] at h
    exact h
  rwa [← Hom.naturality] at h'



lemma map_g (φ : A ⟶ B) : (ghostGauge ..).map φ (b.g A) = b.g B := by
  rw [g, ← Space.map_comp,fromBase_comp]; rfl

abbrev swing := (teich.emit p k n E l ⊤) ≫ ghostGauge.ofJet ..

def run (h : teich p k n E l A) : ghostGauge p k n E A :=
  b.g A * swing.app h

lemma map_run (φ : A ⟶ B) (h : teich p k n E l A) :
    (ghostGauge ..).map φ (b.run h) = b.run ((teich ..).map φ h) := by
  rw [run, Gr.base_mul,map_g,← Hom.naturality]
  rfl

lemma at_turn (h : teich p k n E l A) :
    Sits (((landmark r hf d).app h).val.1) (b.run h) := by
  have e : (teich.arrow _ _ _ _ _ ⊤).app h =
      ofGauge _ (latSpace.std p n E A) ((swing.app h)⁻¹) := by
    simp only [teich.arrow, (ghostGauge.isHom_ofJet ..).inv]; rfl
  unfold Sits run
  have e₀ := (teich.src_arrow ⊤ h).trans (stand_std (d.app ())).symm
  convert moveData_witness le_top _ _ e₀ (canShift r hf le_top _ _ e₀) (b.at_d (A := A)) e using 1
  · rfl
  · rw [inv_inv]
  · rw [fx,(ghostGauge.isHom_F ..).mul,fx,(ghostGauge.isHom_F ..).inv]
    unfold fx
    group

lemma endpoint :
    (latSpace.ghostAc ..).act (b.g A) (latSpace.std p n E A) = (y ≫ finish f).app () := by
  let z := (d.app (A := A) ()).val.1
  have h := Witness.endpoint (b.at_d (A := A))
  have h₁ : z.val.2 = y.app () := congrArg Prod.fst (d.app ()).property
  erw [← stand_std (d.app ()),← h]
  exact congrArg (fun x => x.val.tgt) (z.property.trans (congrArg f.app h₁))

end Bearing
end OAI.NumberTheory.Langlands.LatticeModifications.uBranch

