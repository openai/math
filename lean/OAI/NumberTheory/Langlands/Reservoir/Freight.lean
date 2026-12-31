module
public import OAI.NumberTheory.Langlands.UFrame.BasinPeriod
import OAI.NumberTheory.Langlands.Wires.WindowPeriod
import OAI.NumberTheory.Langlands.Wires.PeriodOps
public import OAI.NumberTheory.Langlands.DG.Db.Sent.Post
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirCost
public import OAI.NumberTheory.Langlands.Reservoir.BasinTug

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

open DG _root_.CategoryTheory
variable {I : Type} {U : UFrame I} {P : I → Cloud} {w : Width}
  [Serre.Available.{0}] [Brew] [∀ i, QLinear (P i).C] [Db.Law]
  {E : DGCat.{0}} [Stable E]

variable {Q : Cuts E.triCat} {p : ℝ}
  {F G : (Eff U P w).Obj ⥤ E.Obj}
  (m : ∀ i, (P i).S.Move) (z : (U.brew P).N)

local notation "j" => Db.up (basin U P w)

/-- F carries each full panel to the image by G of a full panel, with arrows
identifying the left tensor action on coefficients (and an optional pre-move). -/
structure Freight (F G : (Eff U P w).Obj ⥤ E.Obj) where
  iso (X) : F.obj (full U P w X) ≅ G.obj (full U P w (z ⊗ₒ X))
  fac (X Y f) :
    F.map (fullMap U P w X Y f) ≫ (iso Y).hom =
      (iso X).hom ≫ G.map (fullMap U P w _ _ (laden U P m z X Y f))

structure Positive (Q : Cuts E.triCat) (p : ℝ) (F : (Eff U P w).Obj ⥤ E.Obj) : Prop where
  exact : TriCat.Exact (C := (Eff U P w).triCat) (D := E.triCat) F
  sent : Db.Sent Q p F

variable {m z} {d : ℝ} (k : d ≤ w)

lemma Freight.positive (t : Freight m z F G)
    (h : TriCat.Exact (C := (Eff U P w).triCat) (D := E.triCat) F)
    (hc : ∃ l r, ∀ M, Q.Ioc l r (F.obj ((j).obj M)))
    (g : Positive Q p G) :
    Positive Q p F := by
  refine ⟨h, fun M => ?_⟩
  obtain ⟨l, r, c⟩ := hc
  exact ⟨up_high h ⟨l, fun X => (c X).1⟩
          (fun X => Q.high_iso (g.sent _).1 (t.iso X).symm) M,
         up_low h ⟨r, fun X => (c X).2⟩
          (fun X => Q.low_iso (g.sent _).2 (t.iso X).symm) M⟩

open Filter

lemma Positive.chute (h : Positive Q p F)
    (X) (f : U.Shaft P X X) (hf : ∀ᶠ i in U.f, (P i).W.Period (X := U.pass P i X) (Y := U.pass P i X) (f i) d) :
    Q.Chute p (F.map (fullMap U P w X X f)) (F.map (shorten U P w k X)) := by
  refine h.sent.chute h.exact ?_ ?_
  · exact (U.period_shaft P _ _ f hf).pane_exact le_rfl k
  · exact (U.brew P).W.paneDown_epic le_rfl k X

lemma Positive.cancel (h : Positive Q p F) (X) {T} (ht : Q.Ioc p (p+1) T)
    {a b : F.obj (tip U P w k X) ⟶ T}
    (e : F.map (shorten U P w k X) ≫ a = F.map (shorten U P w k X) ≫ b) :
    a = b := by
  choose f hf using fun i => (P i).W.exists_period (U.pass P i X) d
  exact (h.chute k X f (.of_forall hf)).cancel ht e

namespace Freight

variable (t : Freight m z F G) (h : Positive Q p F) (g : Positive Q p G)

include h g in
private lemma short (X) :
    ∃ e : F.obj (tip U P w k X) ≅ G.obj (tip U P w k (z ⊗ₒ X)),
      F.map (shorten U P w k X) ≫ e.hom =
        (t.iso X).hom ≫ G.map (shorten U P w k (z ⊗ₒ X)) := by
  choose f hf using fun i => (P i).W.exists_period (U.pass P i X) d
  refine (h.chute k X f (.of_forall hf)).compare (g.chute k _ (laden U P m z X X f) ?_) _ _ (t.fac X X f)
  exact .of_forall fun i => ((hf i).move (P i).R (m i)).wl (P i).R (U.pass P i z)

/-- Canonical shortened comparison. -/
def slip (X) := (t.short k h g X).choose

lemma slip_eq (X) :
    F.map (shorten U P w k X) ≫ (t.slip k h g X).hom =
      (t.iso X).hom ≫ G.map (shorten U P w k (z ⊗ₒ X)) :=
  (t.short k h g X).choose_spec

lemma slip_fac (X Y f) :
    F.map (tipMap U P w k X Y f) ≫ (t.slip k h g Y).hom =
      (t.slip k h g X).hom ≫ G.map (tipMap U P w k _ _ (laden U P m z X Y f)) := by
  apply h.cancel k X (g.sent _)
  rw [← Category.assoc, ← F.map_comp, ← shorten_nat, F.map_comp, Category.assoc, slip_eq,
    ← Category.assoc, t.fac,
    Category.assoc, ← G.map_comp, shorten_nat, G.map_comp,
    ← Category.assoc, ← t.slip_eq k h g, Category.assoc]

end Freight
end OAI.NumberTheory.Langlands.Reservoir
