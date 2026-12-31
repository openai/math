module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Past
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Qualified.Furnish

/-!
# Earlier horizontal retention at a shutter
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open CategoryTheory.Langlands

open _root_.Filter

open Author

set_option autoImplicit false

open Supply Custodian Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {sc : Script} {P : Plate l E sc}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

variable {b : Album x U} {a : b.Snap}

variable [LocalCore C] [SemTensor C] [TailTensor C]
  {patch : Legend.Patch l} {z : a.Photo} {X : z.B.A.Rig}

namespace Qualified
variable (h : Qualified patch z X)

variable {f : Face} (sub : f ⊆ z.g) (ne : f.Nonempty)
include h sub ne

local notation "bd" => fun _ => S.clock.totalDim

/-- An earlier bare scene for arithmetic pose readings, at the
same records with a possibly smaller palette. -/
lemma earlier_age : b.run.years.Age U b.run.buttons bd a.d f a.m :=
  let ⟨_, e, _⟩ := h.admitted.focus
  h.enlisted.age e ne fun c u => sub.trans (h.admitted.covers c u)

variable [Serre.Available.{0}]
variable [DayLaw] [PIT.Forge.DialLaw] [PIT.LoginLaw] [Teller.DepositLaw] [Period.TillKit]

/-- Retention, instantiated on the canonical earlier wheel.
See `Teller.Deposit.Fits.retain` for any earlier ready wheel and even
across an arbitrary augmentation. -/
theorem earlier :
    ∃ i : (b.run.years.stage U).Includes f a.m z.g a.m,
      Nonempty ((z.deposit X).Retained 1 i (b.run.years.wheel b.run.buttons bd a.m f f)) := by
  have mono : f.slots ⊆ z.g.slots := Finset.image_subset_image sub
  have slots : f.slots = z.g.slots := by
    rw [h.admitted.active.slots] at mono ⊢
    exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨ne.image _, fun _ t => Finset.mem_singleton.mp (mono t)⟩
  have age := h.earlier_age sub ne
  exact ⟨_, h.fits.retain age (.self _ sub slots) (age.ready Finset.Subset.rfl)⟩

end Qualified

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
