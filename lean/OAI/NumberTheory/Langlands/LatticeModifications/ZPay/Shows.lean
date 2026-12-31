module

public import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Chute
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.StampCost
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Light and pull of finite families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ZPay

open scoped Ac

open PIT Custodian Epic Mirror

variable {α : Type}

lemma shows_meet {B : Bench} {p : Lamp B} {X} {h : Holder p}
    (good : h.Valid) (sal : ∀ x : h.c.Cut X, h.sal x)
    (s : Finset α) (f : α → h.c.Cut X) :
    h.showCut (s.inf f) = s.inf (fun a => h.showCut (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact good.top _
  | insert a s _ ih => rw [Finset.inf_insert, Finset.inf_insert, good.inf (sal _) (sal _), ih]

lemma sync_meet {B : Bench} {p : Lamp B} {X Y}
    {x : p.Cut X} {y : p.Cut Y}
    {f : α → p.Cut X} {g : α → p.Cut Y}
    {s : Finset α} (e : Sync p.Cut x y) (h : ∀ a, Sync p.Cut (f a) (g a))
    (k : y = s.inf g) : x = s.inf f := by
  cases e
  exact (show g = f from funext (fun a => (h a).eq.symm)) ▸ k


variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  {g : Gear} {B : g.N} {X : FB C}
  (σ : Stamp g B X) {Y : g.C} {f : Mor (g.c.ev B) Y}

lemma pull_stamp (s : Finset α)
    {t : α → Sb (win g.c.W X)} {u : α → Sb Y}
    (ok : ∀ a, f.pull (u a) = σ.sp (t a)) :
    f.pull (s.inf u) = σ.sp (s.sup t) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.sup_empty, Mor.pull_top, σ.sp_bot]
  | insert a s _ ih =>
    rw [Finset.inf_insert, Finset.sup_insert, Mor.pull_inf, σ.sp_sup, ok, ih]

end OAI.NumberTheory.Langlands.LatticeModifications.ZPay
