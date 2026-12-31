module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
public import OAI.NumberTheory.Langlands.Transverse.SawTable
public import OAI.NumberTheory.Langlands.Transverse.FlagAPI

/-!
# Supply of fuel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {W : WireSys B.N}

open Transverse

namespace Foundry

variable (r : B.N → ℝ) (hr : Spigot.IsRank (fun X : B.N.op => r X.unop))
  (hu : r (tUnit B.N) = 1) (supply : Spigot.Supply (fun X : B.N.op => r X.unop))
  (hl : ∀ w, (B.lib S).Strong w)
  (hk : FlagKit r) (hk' : FlagKit (fun X : B.N.op => r X.unop))

include hr hu hk in
private theorem make_ribbon :
    ∃ R : Book B.N.op Sigil,
      (∀ w, R.Strong w) ∧ (∀ w, r (R.v w).unop = (B.fuel S).ribbon w) ∧
      ∀ w : Sigils, w.Nonempty → (ruler r ((B.lib S).v w) (R.v w).unop).Good r := by
  obtain ⟨D,d,hd⟩ := hk.flagged.table hk.tails hu
    (fun X Y => hr.tensor X.op Y.op) (Set.countable_range (B.lib S).v)
  choose H hH using fun i => hk.strong.all_sizes _ ((B.fuel S).load_pos i).le
  let piece : Sigil → B.N.op := fun i => D.op ⊗ₒ (H i).op
  refine ⟨tensorBook piece, tensorBook.strong _, ?_, ?_⟩
  · intro w
    refine (tensorBook.ribbon_rank piece hr hu w).trans ?_
    unfold Fuel.ribbon
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (hr.tensor D.op (H i).op).trans (by simp only [Ac.Obj.unop_op, d, hH, one_mul])
  · rintro w ⟨i,hi⟩
    refine hd _ ⟨_, rfl⟩ _ ((FitsIn.left D (H i)).trans ?_)

    exact ⟨_, ⟨(tensorBook.openOne piece hi).unop.symm⟩⟩

open Finset

theorem zoom {T T' : Tray} (n : T'.Names) (s : T ⊆ T') (b) (h : b ∈ T.badges) :
    T.badgeZoom b = T'.badgeZoom b := by
  obtain ⟨p, hp, hb⟩ := mem_biUnion.mp h
  simp only [Tray.badgeZoom, Tray.zoom, (Ticket.badge_spec hb).1,
    n.lookup (s hp), (n.mono s).lookup hp]

variable [FurnaceKit]

include hr hu supply hl hk hk' in
theorem exists_fuel
    (mix : ∀ b c : Book B.N.op Sigil, ∀ w, b.Strong w → c.Strong w → (b.tensor c).Strong w) :
    ∃ g : Foundry B S, g.rank = (fun X => r X.unop) ∧ g.Ready ∧ g.Reserve := by
  obtain ⟨R,hR,size,ruler⟩ := make_ribbon (S := S) r hr hu hk
  choose src hsrc using supply
  choose aux haux using fun t => hk'.strong.all_sizes (max t 0) (le_max_right _ _)
  let L : Furnace B.N.op := ⟨(B.lib S).op.tensor R, src⟩
  obtain ⟨D,d,hd⟩ := hk'.flagged.table hk'.tails hu hr.tensor (FurnaceKit.law.countable L)
  let g : Foundry B S := ⟨fun X => r X.unop,src,aux,R,D⟩
  refine ⟨g,rfl,⟨?_,hl,hR,size⟩,⟨ruler,d,hd⟩⟩

  have good w : L.b.Strong w := mix _ _ w (hl w).op (hR w)
  have lit : L.Lit g.rank := ⟨hr, hu, hsrc⟩
  refine ⟨hr, hu, hsrc, fun {t} ht => (haux t).trans (max_eq_left ht), ?_, ?_⟩
  · intro T _
    exact (FurnaceKit.law.lit L lit _ _ (good _).toValid).2 _ d
  · intro T T' n s
    exact FurnaceKit.law.padded_same L (zoom n s) _

end Foundry
end OAI.NumberTheory.Langlands.LatticeModifications
