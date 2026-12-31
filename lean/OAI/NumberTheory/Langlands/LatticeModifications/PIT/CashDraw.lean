module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Petition
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plant
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! # Cash to carrier -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I : Type} {M : Machine I}

namespace Shoot

open CategoryTheory.Langlands

theorem money (c : Grain M.N) (i : I) :
    deg (c.w i) = (c.atom i).g - ((1 : Grain M.N).atom i).g := by
  change _ = _ - deg (∅ : Tokens)
  rw [deg_empty, sub_zero]; rfl

def drop (c : Grain M.N) (y : ∀ i, Coin (M.bench i) (c.wire M i)) :
    Shoot M 1 c :=
  fun i => (Car.mk (y i)).regrade (money c i)

theorem drop_seq {c b : Grain M.N} (y)
    (f : Shoot M c b) :
    (drop c y).seq f = drop b (fun i => y i ≫ₐ f.ash i) := by
  refine Shoot.ext fun i => ?_
  change Ent.seq ((Car.mk (y i)).regrade (money c i)) (f.val i) =
    (Car.mk _).regrade _
  unfold Ent.seq
  erw [Car.regrade_thenTo]
  have v : deg (c.w i) + ((b.atom i).g - (c.atom i).g) = deg (b.w i) :=
    add_sub_cancel _ _
  exact (Car.thenTo_change (Car.mk (y i)) (f.val i) v (money b i)).symm


private theorem seedCar_unit (i : I) {Y} (g : EntryCoin M i Y) :
    seedCar M i g (tUnit _) = Car.mk (g ≫ₐ (M.bench i).F.map (tLUnit _).inv) := by
  unfold seedCar
  congr 1
  let B := M.bench i
  have t := congrArg (fun h => B.F.map (tLUnit _).inv ≫ₐ h ≫ₐ B.F.map (tLUnit _).inv)
    (B.A.wl_unit g)
  rw [← tLUnit_tUnit]
  erw [Mor.seq_assoc (B.A.wl _ _), ← B.F.map_seq, IsoA.hom_inv,
    B.F.map_aid, Mor.seq_aid,
    Mor.seq_assoc _ g, ← Mor.seq_assoc (B.F.map _) (B.F.map (tLUnit _).hom),
    ← B.F.map_seq, IsoA.inv_hom, B.F.map_aid, Mor.aid_seq] at t
  exact t

theorem drop_sow (x : Aglet I) (g : Coins M x.w) :
    sow g 1 x = drop (x.root M) (fun i => g i ≫ₐ (M.bench i).F.map (tLUnit _).inv) := by
  refine Shoot.ext fun i => ?_
  classical
  have h := money (x.root M) i
  change (seedCar M i (g i) (tUnit _)).adjust _ =
    (Car.mk _).regrade _
  unfold Car.adjust
  erw [dite_eq_left h, seedCar_unit]
  rfl


end Shoot

namespace Turnip

variable {c : Grain M.N} {r : ActiveTest M} {U : UFrame I}

private theorem raw_regrade {i} {d e X Y}
    (f g : Car (M.R i) (M.bench i).A d X Y) (p : d = e)
    (h : r i (f.arr - g.arr)) :
    r i ((f.regrade p).arr - (g.regrade p).arr) := by subst e; exact h

theorem residue_drop {y z : ∀ i, Coin (M.bench i) (c.wire M i)}
    (h : ∀ᶠ i in U.f, r i (y i - z i)) :
    Residue r U (Shoot.drop c y) (Shoot.drop c z) :=
  h.mono fun i w => raw_regrade (Car.mk (y i)) (Car.mk (z i)) (Shoot.money c i) w


theorem permits_drop {G : Guard M} {y : ∀ i, Coin (M.bench i) (c.wire M i)}
    (h : ∀ᶠ i in U.f,
      G.accepts i (Car.mk (y i) (R := M.R i) (g := deg (c.w i)))) :
    permits U G (Shoot.drop c y) :=
  h.mono fun i w => Guard.accepts_regrade w (Shoot.money c i)

theorem paid_cash {H : Hedge M} {G : Guard M} {p : Petition M} {x}
    {green : ∀ {Y}, Coins M Y → Prop}
    (h : (cash r H.st.U green).Answer r G H p x) :
    (cash r H.st.U green).Paid H G p x := by
  obtain ⟨v,y,g,j⟩ := h
  refine ⟨v,g,j.mono fun _ q => q.2.2.1,
    j.mono fun _ q => q.1,
    Shoot.drop _ y,
    permits_drop (j.mono fun _ q => q.2.1),
    permits_drop (G := Guard.ofRegion H.region) (j.mono fun _ q => q.2.2.2.1), ?_⟩
  erw [Shoot.drop_sow, Shoot.drop_seq, Shoot.drop_seq]
  refine residue_drop ?_
  filter_upwards [j] with i q
  erw [Mor.seq_assoc]
  exact q.2.2.2.2

end Turnip
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
