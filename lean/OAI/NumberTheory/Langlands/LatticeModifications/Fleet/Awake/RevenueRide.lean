module

public import OAI.NumberTheory.Langlands.LatticeModifications.Patrician
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.Feather
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceDawn

/-!
# Extracting the unary Era fiscal claim at Outposts
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Terrain

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]

lemma Fleet.Awake.patrician
    {B : Backdrop} {I : Type} {o : Point.Beacon B I}
    [∀ i, StarTensor (o.C i)] [∀ i, WindowTensor (o.C i)]
    {H : Fleet B.rates o.p} {l : S.Scope o.p} {patch : Legend.Patch l}
    {g : l.Quake → Prop} {τ}
    (h : H.Awake g patch τ)
    (fits : ∀ {y} {t : Terrain l y} {f}, Fits f t →
      ∀ i ∈ f.slots, g (t.venue.quake i))
    (member : ∀ i, H.Member (o.out i).flautist)
    (gears : H.gears S.chassis = B.gears) :
    o.Patrician patch := by
  intro y U T t z A j ci slot climate onW fit hc P hop e he weak v hw
  let d : Ride H g :=
    { y := y
      I := I
      U := U
      C := o.C
      q i := (o.out i).flautist
      member := member
      f := A.face
      T := T
      t := t
      z := z
      mask := A
      climate := climate
      fits := fits fit
      valid := onW
      v := v
      width := congrFun hw }
  have ok : d.ok {j} A := by
    refine ⟨le_rfl,?_,slot⟩
    obtain ⟨a,ha,-⟩ := Finset.mem_image.mp (show j ∈ A.slots by simp [slot])
    exact ⟨a,ha⟩
  have hcap : o.cap T t z A = d.cap A :=
    congrArg (fun q => (land T t z).capsule o.vox q ⊤ A) gears.symm
  have pay := ((h.housed d (P.legend y j) hop).fare ok).pay (a := e)
  erw [Province.width P d.t slot, Ride.still_eq _ _ ((h.base d).valid _ le_rfl)] at pay
  revert hc
  rw [hcap]
  intro _
  exact pay weak he

end OAI.NumberTheory.Langlands.LatticeModifications
