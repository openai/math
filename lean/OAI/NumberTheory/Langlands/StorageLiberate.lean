module

public import OAI.NumberTheory.Langlands.Stored.Active
public import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Liberating spectators

Any active isomorphism from 1 to E lets us open an arrow on explicit
wires with additional spectator E (and conversely close).
For any handle at a tiny region, on a wire isomorphic to 1, we can find
an opening that liberates that region.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {S : Store} {N C : Ac} [Tensor N] {F : AF N C} {E E' X Y Z : N}

namespace Active

variable (A : Active F)

/-- Add E via e. -/
def addIso (e : IsoA (F (tUnit N)) (F E)) (X : N) : IsoA (F X) (F (X ⊗ₒ E)) :=
  (F.iso (tRUnit X)).symm.trans (A.wlIso X e)

/-- Open an arrow with spectator E on the right. -/
def openR (e : IsoA (F (tUnit N)) (F E)) (f : Mor (F X) (F Y)) :
    Mor (F (X ⊗ₒ E)) (F (Y ⊗ₒ E)) :=
  (A.addIso e X).inv ≫ₐ f ≫ₐ (A.addIso e Y).hom

/-- Close the spectator E on the right (inverse operation to opening). -/
def closeR (e : IsoA (F (tUnit N)) (F E)) (g : Mor (F (X ⊗ₒ E)) (F (Y ⊗ₒ E))) :
    Mor (F X) (F Y) :=
  (A.addIso e X).hom ≫ₐ g ≫ₐ (A.addIso e Y).inv

variable (e : IsoA (F (tUnit N)) (F E))

@[simp]
theorem closeR_openR (f : Mor (F X) (F Y)) :
    A.closeR e (A.openR e f) = f := by simp [closeR, openR]

@[simp]
theorem openR_aid (X : N) : A.openR e (aid (F X)) = aid _ := by simp [openR]

@[simp]
theorem openR_seq (f : Mor (F X) (F Y))
    (g : Mor (F Y) (F Z)) :
    A.openR e (f ≫ₐ g) = A.openR e f ≫ₐ A.openR e g := by simp [openR]

@[simp]
theorem openR_zero (X Y : N) :
    A.openR e (0 : Mor (F X) (F Y)) = 0 := by simp [openR]

@[simp]
theorem openR_add (f g : Mor (F X) (F Y)) :
    A.openR e (f + g) = A.openR e f + A.openR e g := by
  rw [openR, Mor.add_seq, Mor.seq_add]
  rfl

@[simp]
theorem openR_closeR (f : Mor (F (X ⊗ₒ E)) (F (Y ⊗ₒ E))) :
    A.openR e (A.closeR e f) = f := by simp [closeR, openR]

@[simp]
theorem closeR_aid (X : N) : A.closeR e (aid (F (X ⊗ₒ E))) = aid _ := by simp [closeR]

@[simp]
theorem closeR_seq (f : Mor (F (X ⊗ₒ E)) (F (Y ⊗ₒ E)))
    (g : Mor (F (Y ⊗ₒ E)) (F (Z ⊗ₒ E))) :
    A.closeR e (f ≫ₐ g) = A.closeR e f ≫ₐ A.closeR e g := by simp [closeR]

@[simp]
theorem closeR_zero (X Y : N) :
    A.closeR e (0 : Mor (F (X ⊗ₒ E)) (F (Y ⊗ₒ E))) = 0 := by simp [closeR]

@[simp]
theorem closeR_add (f g : Mor (F (X ⊗ₒ E)) (F (Y ⊗ₒ E))) :
    A.closeR e (f + g) = A.closeR e f + A.closeR e g := by
  rw [closeR, Mor.add_seq, Mor.seq_add]
  rfl

theorem openR_eq (f : Mor (F X) (F Y)) :
    A.openR e f = A.wl X e.inv ≫ₐ A.wr f (tUnit N) ≫ₐ A.wl Y e.hom := by
  change ((A.wl X e.inv ≫ₐ F.map (tRUnit X).hom) ≫ₐ f ≫ₐ F.map (tRUnit Y).inv ≫ₐ
      A.wl Y e.hom) = _
  rw [Mor.seq_assoc, ← Mor.seq_assoc _ f, ← A.wr_unit, Mor.seq_assoc,
    ← Mor.seq_assoc (F.map (tRUnit Y).hom), ← F.map_seq, IsoA.hom_inv, F.map_aid, Mor.aid_seq]

theorem openR_trans (d : IsoA (F E) (F E')) (f : Mor (F X) (F Y)) :
    A.openR (e.trans d) f = A.wl X d.inv ≫ₐ A.openR e f ≫ₐ A.wl Y d.hom := by
  simp only [openR_eq, IsoA.trans_hom, IsoA.trans_inv, wl_seq, Mor.seq_assoc]

theorem openR_of_commute {f : Mor (F X) (F Y)} (hc : A.Commute f e.hom) :
    A.openR e f = A.wr f E := by
  rw [openR_eq, hc.eq, ← Mor.seq_assoc, ← A.wl_seq, IsoA.inv_hom, wl_aid, Mor.aid_seq]

theorem openR_passive (f : Mor X Y) : A.openR e (F.map f) = F.map (f ▷ₐ E) := by
  rw [A.openR_of_commute e (.passive_left ..), wr_passive]

end Active

namespace Stored

variable {A : Active F} {D : Stored S A} {t r b : S.Region}
  {s : Mor (F E) (F E)} {e : IsoA (F (tUnit N)) (F E)}

theorem Supports.addIso (he : D.Supports r e.hom) (X : N) :
    D.Supports r (A.addIso e X).hom :=
  (D.supports_passive r (tRUnit X).inv).seq (he.wl X)

theorem Supports.openR (he : D.Supports r e.hom)
    {f : Mor (F X) (F Y)} (hf : D.Supports r f) :
    D.Supports r (A.openR e f) :=
  (he.addIso X).inv.seq (hf.seq (he.addIso Y))

theorem Supports.closeR (he : D.Supports r e.hom)
    {g : Mor (F (X ⊗ₒ E)) (F (Y ⊗ₒ E))} (hg : D.Supports r g) :
    D.Supports r (A.closeR e g) :=
  (he.addIso X).seq (hg.seq (he.addIso Y).inv)

/-- An opening that liberates t: arrows supported there become support-free. -/
def Liberates (D : Stored S A) (t : S.Region) (e : IsoA (F (tUnit N)) (F E)) : Prop :=
  ∀ {X Y : N} {f : Mor (F X) (F Y)}, D.Supports t f → D.Supports ⊥ (A.openR e f)

/-- Iso from handle. -/
def IsHandle.iso (hs : D.IsHandle t s) : IsoA (F E) (F E) :=
  ⟨s, s, hs.invol, hs.invol⟩

theorem IsHandle.liberates (hs : D.IsHandle t s)
    (he : D.Supports r e.hom) (hd : Disjoint t r) :
    D.Liberates t (e.trans hs.iso) := by
  intro X Y f hf
  rw [A.openR_trans, A.openR_of_commute e (hf.commute he hd)]
  exact hs.release_free hf

/-- The liberation lemma. -/
theorem IsHandle.liberate (hs : D.IsHandle t s)
    (e : IsoA (F (tUnit N)) (F E)) (ht : S.Tiny t) (hb : S.Bank b) :
    ∃ u : IsoA (F (tUnit N)) (F E), D.Supports (t ⊔ b) u.hom ∧ D.Liberates t u := by
  obtain ⟨v, hv⟩ := D.exists_iso (hb.sdiff ht) e
  exact ⟨_, (hv.mono (sdiff_le.trans le_sup_right)).seq (hs.supports.mono le_sup_left),
    hs.liberates hv disjoint_sdiff_self_right⟩

end Stored
end OAI.NumberTheory.Langlands
