module

public import OAI.NumberTheory.Langlands.SlotAnchor
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
import OAI.NumberTheory.Langlands.Probe.Tuned

/-! The actual net on slot categories, for a probe shape. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.lazyProjDelta false

open CategoryTheory

namespace OAI.NumberTheory.Langlands.DG

theorem StrictIso.isEquivalence {A B : DGCat.{0}} (e : StrictIso A B) :
    e.hom.h.IsEquivalence := by
  have a : e.hom.h ⋙ e.inv.h = 𝟭 _ := by rw [← Strict.comp_h, e.left, Strict.id_h]
  have b : e.inv.h ⋙ e.hom.h = 𝟭 _ := by rw [← Strict.comp_h, e.right, Strict.id_h]
  let E := CategoryTheory.Equivalence.mk e.hom.h e.inv.h (eqToIso a.symm) (eqToIso b)
  exact inferInstanceAs E.functor.IsEquivalence

end OAI.NumberTheory.Langlands.DG

namespace OAI.NumberTheory.Langlands.Fock.Slots

open Probe DG

variable [PricingAPI] (δ : Dial) (A : DGCat.{0}) [Stable A]
    {s t : Finset ℕ} {i : ℕ}

abbrev axis := shape ℚ δ.d

/-- Card attached to the standard probe. -/
@[instance_reducible]
def card : Probe.Card δ A (axis δ ⤇ A) where
  eval := tests ℚ δ.d A
  priced := priced δ.d A
  exact := eval_exact ℚ δ.d A

abbrev after (P : Val A) : Price (axis δ ⤇ A).triCat :=
  (price δ.d P δ.z).scale δ.k δ.rot

theorem run_card [FrontAPI] (P : Val A) :
    ((card δ A).run P Complex.I).1 = after δ A P :=
  (Probe.law.spec _).base P

section

variable {D : DGCat.{0}} [Stable D]
    (F : (axis δ).Obj → Strict D A) (a : Anchor D (axis δ) A)

abbrev corners (x : δ.Grid) : D.triCat ⥤ A.triCat :=
  (F (corner δ.d x)).h

theorem corners_priced (h : ∀ i, F i = a.pin i) :
    Priced δ.d (corners δ A F) := by
  let : (show D.triCat ⥤ (axis δ ⤇ A).triCat from a.hom.h).IsEquivalence :=
    a.isEquivalence
  refine (priced δ.d A).of_equivalence a.hom.h a.hom.exact (fun _ => (F _).exact) ?_
  intro x X
  rw [corners, h]
  exact ⟨Iso.refl _⟩

end

@[instance_reducible]
def edge (e : Step s i t) : Probe.Card δ (room (axis δ) A s) (room (axis δ) A t) where
  eval := corners δ _ (tap (axis δ) A e)
  priced := corners_priced δ _ _ _ (tap_pin _ _ e)
  exact _ := (tap (axis δ) A e _).exact

@[instance_reducible]
def net : Net (fun _ => δ) (room (axis δ) A) where
  edge e := edge δ A e
  swap a b c d x y X :=
    ⟨eqToIso (congrArg (fun g => Strict.obj g X)
      (tap_swap (axis δ) A a b c d (corner δ.d x) (corner δ.d y)))⟩

omit [PricingAPI] in
private theorem card_ext {D : DGCat.{0}} [Stable D] (p q : Probe.Card δ A D)
    (h : p.eval = q.eval) : p = q := by
  cases p; cases q; cases h; rfl

theorem edge_fresh (i) : (net δ A).edge (fresh i) = card δ A :=
  card_ext δ A _ _ (funext fun x => congrArg Strict.h (tap_fresh _ _ i (corner δ.d x)))

theorem net_fresh [FrontAPI] (P : Val A) (i) :
    (((net δ A).edge (fresh i)).run P Complex.I).1 = after δ A P :=
  (congrArg (fun c : Probe.Card δ A (axis δ ⤇ A) => (c.run P Complex.I).1)
    (edge_fresh δ A i)).trans (run_card δ A P)

end OAI.NumberTheory.Langlands.Fock.Slots
