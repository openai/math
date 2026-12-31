module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Gazette
public import OAI.NumberTheory.Langlands.LatticeModifications.WallSpan

/-!
# Chamber width gloss

Side width spelled at literal pigment. And for ordinary orders
(no slots crossing) the polar class in the pressure statement
uses the one chamber with total pigment.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word
open Wall AG
open scoped Flume
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

public theorem side_width (w : Word l) (d : Bool) (i : w.a.slots) :
    (fun j => w.rise.width (fun _ => d) (w.printColor d) ⟨i,j⟩) =
      (w.rise.arr (fun _ => d) i).wallWidth (fun k => w.pigment i (d,k)) :=
  rfl

variable [Flume] {w : Word l} {D : Diadem w.rise} {op : D.Opens} {Λ : Lab S p}

/-- For ordinary orders: any approved header applies to **every** rig;
line given simply by the total widths in that chamber. -/
public theorem Issue.ordinary (iss : w.Issue D op Λ)
    (ho : w.rise.Ordinary)
    (t : D.Header op) (ht : guild.accept _ _ t)
    (X : D.Rig) :
    ∃ hx : t.On X.cell, ∃ hi : (1 : ℕ∞) ≤ X.O.level,
      (w.view t X hx).L =
        EPicR.pull (X.farm.special.lowMap hi)
          ((w.rise.shape w.rise.base).widthPrice (fun j =>
            (w.rise.arr w.rise.base j.1).wallWidth (S.clock.bleed (w.pigment j.1)) j.2)) := by
  obtain ⟨e,_⟩ := iss.epoch
  have v := (iss.models t ht).1
  have hx := v.cool (fun i => (D.rattle_none op i).2 (ho i)) X.cell
  have hi := e.armed.positive X
  refine ⟨hx,hi,?_⟩
  rw [← Farm.hrz_eq]
  change (t.color X.cell hx).price w.printColor = _
  rw [Rise.Dye.price_def, (t.valid_color e.body v hx).zero ho, LinearMap.zero_apply, map_zero, add_zero]
  apply congrArg _
  funext j
  exact Rise.sumPair_split ..

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word
