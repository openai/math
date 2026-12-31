module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Inlay
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
import OAI.ArithmeticGeometry.Langlands.CpUnram.LiftWitt

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open ArithmeticGeometry.Langlands
open scoped Witt.Laurent.PAdic

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {A : Type} [CommRing A] {e : A →+* S.E}

theorem Velvet.inlay [HaveBridge] (h : S.Velvet l e) : ∃ f, S.Inlay l e f := by
  obtain ⟨κ,hκ⟩ := l.bridge.compatible
  have hm (x : A) : κ (e x) ∈ unitBall (CpUnram p) := by
    rw [mem_unitBall, ← CpUnram.norm_theta, hκ, norm_algebraMap, norm_one, mul_one, l.norm]
    exact h x
  let k := (κ.comp e).codRestrict _ hm
  refine ⟨(CpUnram.toAinf p).comp k,h,κ,hκ, fun x => CpUnram.frame_toAinf p (k x)⟩

theorem Inlay.ints [HaveBridge] (l : S.Scope p) :
    S.Inlay l (Int.castRingHom _) (Int.castRingHom _) := by
  have h : S.Velvet l (Int.castRingHom _) := by
    intro z
    rw [← l.norm]
    simp only [Int.coe_castRingHom, map_intCast]
    exact IsUltrametricDist.norm_intCast_le_one _ z
  obtain ⟨f,hf⟩ := h.inlay
  exact Subsingleton.elim f (Int.castRingHom _) ▸ hf

open Matrix.GeneralLinearGroup

theorem Velvet.same (h : S.Velvet l e)
    {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι A) :
    Same (map (algebraMap _ l.v.val.Comp) (map e g)) 1 := by
  have hw (g : GL ι A) : Whole (map (algebraMap _ l.v.val.Comp) (map e g)) := by
    intro i j
    change ‖algebraMap S.E _ (e (g i j))‖ ≤ _
    rw [Place.norm_algebraMap]
    exact h _
  constructor
  · rw [mul_one, ←map_inv, ←map_inv]
    exact hw _
  · rw [inv_one, one_mul]
    exact hw _

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
