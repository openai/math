module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus.Rotor
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Arch

/-! # The middle hall

Label its wires by ordinary wires. Then we gain arches from both sides;
the wire charts are literally the prescribed passive comparisons.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus
open scoped Ac
open ActionA

namespace Rotor

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  {F : AF S E} {A : Active F}
  {T : Store.{0}} {d : Stored T A} {r : T.Region}
  {y : ActionA E S} {z : (regular S).ModData y F}
  {X Y Z : TriCat.{0}} {I J : Type*}
  {u : Album F X I} {v : Album F Y J}
  {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
  {b : Budget} {price : Price Z}
  {f : AF X.ac Z.ac} {g : AF Y.ac Z.ac}
  {E' : Ac.{0}} [Abel E'] [Measured E'] {e : AF E E'}
  {m : u.SetUp z d r} {n : v.SetUp z d r}
  {t : p.Point → I} {t' : p.Point → J}
  {δ : ∀ x, IsoA (u.wire (t x)) (v.wire (t' x))}
  (ρ : Rotor m n f g e b price t t' δ)

abbrev house (_ : Rotor m n f g e b price t t' δ) : House S where
  cat := Z
  w := m.hall.w.seq f
  insert B a h := f.iso (m.hall.insert B a h)
  coeff := E'
  real := F.seq e

abbrev left : Arch m.hall.toHouse ρ.house where
  send := f
  seed := .refl _
  coeff := e

abbrev right : Arch n.hall.toHouse ρ.house where
  send := g
  seed := ρ.seat.symm.pre (Pocket.passive d r)
  coeff := e

/- Atom at a panel point, read through the left square. -/
def hall : Hall S where
  toHouse := ρ.house
  ix := p.Point
  atom x := {
    view := ρ.R.view x
    wire := u.wire (t x)
    compare := ((m.hall.atom (t x)).compare.post e).trans ((ρ.a x).pre m.hall.w)
  }

abbrev cuff (x) : ρ.left.Square (m.hall.atom (t x)) (ρ.hall.atom x) :=
  ρ.a x

abbrev clasp (x) : ρ.right.Square (n.hall.atom (t' x)) (ρ.hall.atom x) :=
  ρ.c x

variable (x : p.Point)

-- Objects of the hub atoms read via different presentations of the wires.
set_option backward.isDefEq.respectTransparency false

lemma cuff_chart (B) :
    (ρ.left.chart (ρ.cuff x) B).hom = aid _ := by
  change ((_ ≫ₐ _ ≫ₐ (ρ.R.view x).map (aid _)) ≫ₐ _) = _
  rw [AF.map_aid, Mor.seq_aid]
  exact ((ρ.hall.atom x).run B).hom_inv

lemma clasp_chart (B) :
    (ρ.right.chart (ρ.clasp x) B).hom =
      (F.seq e).map ((δ x).inv ▷ₐ B) := by
  have eq := ρ.comm x (Pocket.passive d r B)
  let i := (F.seq e).iso ((tRight B).iso (δ x))
  let s := (ρ.R.view x).iso (ρ.seat.app (Pocket.passive d r B))
  let h := ((orbit n (ρ.c x)).app (Pocket.passive d r B))
  let k := (ρ.hall.atom x).run B
  change k.hom ≫ₐ s.hom = i.hom ≫ₐ h.hom at eq
  have key : (h.hom ≫ₐ s.inv) ≫ₐ k.inv = i.inv := by
    refine i.hom_isIso.cancel_left.mp ?_
    rw [← Mor.seq_assoc, ← Mor.seq_assoc, ← eq, Mor.seq_assoc _ s.hom,
      s.hom_inv, Mor.seq_aid, k.hom_inv, i.hom_inv]
    rfl
  change ((_ ≫ₐ _ ≫ₐ s.inv) ≫ₐ k.inv) = _
  rw [← Mor.seq_assoc _ _ s.inv]
  exact key

lemma cuff_match (B) (U : Sb (u.wire (t x) ⊗ₒ B)) :
    ρ.left.Match (ρ.cuff x) U U := by
  rw [Arch.Match, cuff_chart, Mor.aid_pull]
  exact (m.shared.scale.exact.seq_sub e U).symm

lemma clasp_match (ex : e.Exact) (B) (U : Sb (u.wire (t x) ⊗ₒ B)) :
    ρ.right.Match (ρ.clasp x) (((δ x).inv ▷ₐ B).pull U) U := by
  rw [Arch.Match, clasp_chart]
  have ef := n.shared.scale.exact
  exact (ef.seq_sub e _).symm.trans ((ef.seq ex).sub_pull ..)

abbrev mosaic : Mosaic ρ.hall p where
  tile := id
  edge := ρ.R.edge
  printArrow := fun _ _ _ _ => 0

end Rotor
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus
