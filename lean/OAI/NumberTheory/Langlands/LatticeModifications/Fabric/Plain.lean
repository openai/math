module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Tighten
import OAI.NumberTheory.Langlands.LatticeModifications.ChartAgreement
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic
import OAI.NumberTheory.Langlands.DustStack

/-!
# Plain pages (without spectator)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y Z : N}

variable {m m' : Mill K Badge} {B A : Badges} {c : Cell Badge}
variable (g : Chart m H)

/-- Introduce the empty dust column via the unit on its carrier. -/
def enter (X : N) (u : Mor (tUnit N) Y) :
    Mor X (bipro fun _ : Bits (∅ : Finset Badges) => X ⊗ₒ Y) :=
  (tRUnit X).inv ≫ₐ X ◁ₐ u ≫ₐ
    bipro.incl (fun _ : Bits (∅ : Finset Badges) => X ⊗ₒ Y) (Bits.top _)

theorem enter_iso (X : N) {u : Mor (tUnit N) Y} (h : u.IsIso) :
    (enter X u).IsIso := by
  have : Subsingleton (Bits (∅ : Finset Badges)) :=
    ⟨fun i j => (Bits.empty_eq i).trans (Bits.empty_eq j).symm⟩
  exact (tRUnit X).inv_isIso.seq <|
    ((IsoA.refl X).tensor h.iso).hom_isIso.seq
      (bipro.singleton (fun _ : Bits (∅ : Finset Badges) => X ⊗ₒ Y) (Bits.top _)).inv_isIso

theorem enter_same {X' Y' : N} (e : X = X')
    {u : Mor (tUnit N) Y} {u' : Mor (tUnit N) Y'} (h : ArrowEq u u') :
    ArrowEq (enter X u) (enter X' u') := by
  cases e
  cases h.tgt
  cases h.eq
  exact .rfl

def plain (A : Badges) :=
  tighten (g.col ⟨A, ∅⟩) (enter (g.base A).v g.mill.r.book.unit)

theorem plain_zero (A : Badges) : g.test ⟨A, ∅⟩ = 0 :=
  bipro.ext_in fun e => False.elim (Finset.notMem_empty _ e.mates.mem)

theorem unit_iso (v : m.Valid B) : g.mill.r.book.unit.IsIso :=
  H.unit.hom_isIso.seq (H.map_isIso v.rotor.strong.unit_iso)

theorem plain_proj (v : m.Valid B) : (plain g A).proj = (g.col ⟨A, ∅⟩).proj :=
  tighten_proj (enter_iso _ (unit_iso g v))

theorem plain_solves (T : WireSys N) (v : m.Valid B) (q : g.Quotient B)
    (a : A ⊆ B) :
    Solves T (g.col ⟨A, ∅⟩) (g.test ⟨A, ∅⟩) (plain g A) := by
  rw [plain_zero]
  exact solves_of_zero T
    (tighten_split (q.col (c := ⟨A, ∅⟩) a) (enter_iso _ (unit_iso g v)))
    (plain_proj g v)

theorem plain_same {g' : Chart m' H} (h : Chart.Agrees B g g')
    (f : (Cell.mk A ∅).Fits B) : (plain g A).Same (plain g' A) :=
  tighten_same (h.col f) (enter_same (h.base f.sub).down.tgt
    (h.ambient.carrier.map H).unit)

theorem enter_proj (X : N) (u : Mor (tUnit N) Y)
    (i : Bits (∅ : Finset Badges)) :
    enter X u ≫ₐ bipro.proj _ i = (tRUnit X).inv ≫ₐ X ◁ₐ u := by
  rw [Bits.empty_eq i]
  simp [enter]

theorem plain_flat (q : g.Quotient B) (a : A ⊆ B)
    (e : g.signed ⟨A, ∅⟩ = plain g A) (i : Bits (∅ : Finset Badges)) :
    ArrowEq (g.weave.coord ⟨A, ∅⟩ i)
      ((tRUnit (g.base A).v).inv ≫ₐ (g.base A).v ◁ₐ g.mill.r.book.unit) := by
  let c := Cell.mk A (∅ : Finset Badges)
  change ArrowEq (((g.signed c).up ≫ₐ (g.col c).down) ≫ₐ bipro.proj _ i) _
  rw [e]
  apply ArrowEq.ofEq
  change ((enter .. ≫ₐ (g.col c).up) ≫ₐ _) ≫ₐ _ = _
  erw [Mor.seq_assoc (enter ..), q.col (c := c) a, Mor.seq_aid]
  exact enter_proj (g.base A).v g.mill.r.book.unit i

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
