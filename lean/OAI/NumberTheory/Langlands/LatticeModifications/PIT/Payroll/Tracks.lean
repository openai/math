module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Propeller
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Field
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.Shank

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {n : ℕ} {J : I → Type} {i : I}
variable {X : Board M D n} {d : Entry I D}


abbrev Seats (X : Board M D n) (J : I → Type) := ∀ u, Placing (X.obj u).box J

abbrev tapes (o : Office M D) (X : Board M D n) : Tapes (fun u => (X.obj u).box) :=
  fun _ _ e => (X.map e.le).tape o.mask

def Tracks (o : Office M D) (X : Board M D n) (r : Seats X J) :=
  ∀ i u v e, Stripe (tapes o X u v e) (r u i) (r v i)

abbrev Groups (x : Sheet M.N D) (J : I → Type) (i : I) := (x.box i).idx × J i

abbrev links (r : Seats X J) (x : Sheet M.N D) : Seats (X.wl x) (Groups x J) :=
  fun u i => Equiv.prodCongr (.refl _) (r u i)

variable {r : Seats X J}

lemma Tracks.links (h : Tracks o X r) (x) : Tracks o (X.wl x) (links r x) := by
  intro i u v e
  rintro ⟨k,a⟩ ⟨l,b⟩ ne
  show (Mat.wl (x.box i) ((tapes o X u v e).val i)).at (k,r u i a) (l,r v i b) = 0
  obtain rfl|n := eq_or_ne k l
  · rw [Mat.wl_same,h i u v e a b (fun q => ne (by rw [q])),Ent.wl_zero]
  · exact Mat.wl_ne _ _ _ _ n

variable {Y : Fin n → I → Tokens} {E : Battery M}

abbrev leg (r : Seats X J) (j : J i) := fun u => r u i j


/-- Picked seat rotates with any context attached. -/
def Driven (o : Office M D) (X : Board M D n) (r : Seats X J) (i) (j)
    (f : ∀ k, Op (Y k) E) :=
  ∀ x, Spin f i (jump (column (tapes o X) (leg r j)) x)

lemma Driven.linksSpin {x} {u : Groups x J i} {f : ∀ k, Op (Y k) E}
    (h : Driven o X r i u.2 f) :
    Spin f i (column (tapes o (X.wl x)) (leg (links r x) u)) := by
  have e : column (tapes o (X.wl x)) (leg (links r x) u) =
      jump (column (tapes o X) (leg r u.2)) ((x.box i).term u.1) := by
    funext v w e
    exact Mat.wl_same ((tapes o X v w e).val i) (x.box i) ..
  rw [e]
  exact h _

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
