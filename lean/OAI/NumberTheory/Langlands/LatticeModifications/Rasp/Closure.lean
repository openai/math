module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rasp.Glint
public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.Pruner
import OAI.NumberTheory.Langlands.LatticeModifications.Rasp.Blade
import OAI.NumberTheory.Langlands.LatticeModifications.Rasp.FileDown

/-!
# Transfer to a shorter tier

Rasp law (`Glint`) via shears (`Pruner`). On each fleck the
large tier's cut projects correctly to the small tier's cut, in
normalized loss: this comes from the passive projection argument,
applied at each microscope epoch. Add these bounds over enough
flecks to compare the total cuts (`FileDown`). Thus horizontal
proximity for the large total implies it for the small total.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rasp
open Supply _root_.Filter KH

variable {F : Type} [Field F] [NumberField F]
  [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop}
  {S : FieldSetup F} {o : Outpost B} {l : S.Scope o.p}
  [Serre.Available.{0}] {D : Daylight S}

public theorem law (b : o.Bright l D)
    {good : ∀ p : Outpost B, S.Scope p.p → Prop} (treaty : Notary.Treaty D good)
    (g : good o l) : Law o l D := by
  intro I U d y T f j M φ a z hd fit slots m pos n batch x x' A W sm big live _ sub
    u v cu cv H att ρ ε δ e w
  have bl := blades hd slots sm big sub
  have sz := conditions bl (fun i s t =>
    (o.shears S s t).Sized o.sys ((T i).unit B.gears s) ((T i).unit B.gears t)) fun _ c =>
      b.sized T c.sub c.slots c.slots' c.big.on.flight c.fast
  let loss i s t p q := (o.shears S s t).loss o.sys p q / (T i).unit B.gears s
  refine file_down e w (fun i => loss i _ _ (u i) (v i))
    (aggregate cu cv (fun i => loss i _ _) ?_ ?_) ?_
  · filter_upwards [sz] with i s
    constructor
    · intro E x y
      dsimp only [loss]
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (Shears.loss_finset_sup ..) s.small.le
    · exact s.change
  · intro l p q hp hq
    refine earnings bl (m l) live pos fit loss ?_ hp hq
    intro i t z c mn l ft val k k' u v
    exact b.loss treaty g mn ft l c.sub c.slots' val c.fast u v
  · filter_upwards [sz] with i s
    exact s.lift (ρ i) (u i) (v i)

end OAI.NumberTheory.Langlands.LatticeModifications.Rasp
