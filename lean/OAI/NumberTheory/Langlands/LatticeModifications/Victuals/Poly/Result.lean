module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Tensor
public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Projection

/-!
# Homogeneous realization in several slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open AG CategoryTheory Space QC
variable {k : Type} [Field k]

variable {A : CommAlgCat.{0} k} {X Y : Space k} {I : Type} [Fintype I]
variable (L : I → Slot X)
variable (f : X ⟶ Y)

def Seen : Prop :=
  ∀ {K : CommAlgCat.{0} k}, IsField K → ∀ x y : X K,
    f.app x = f.app y → (∀ i, (L i).Match x y) → x = y

abbrev Key := Σ i, (L i).idx

def stretch (z : Key L → A) (r : I → A) (a : Key L) : A :=
  r a.1 * z a

structure Realizes (M : Line X) (s : M.sheaf.Sec)
    (n : I → ℕ) (d : ℕ) (P : Form Y (Key L)) : Prop where
  pos (i) : 0 < n i
  pow : 0 < d
  scale {A : CommAlgCat.{0} k} (y : Y A) z r : read P y (stretch L z r) = (∏ i, r i ^ n i) * read P y z
  value {A : CommAlgCat.{0} k} [IsDomain A] (x : X A) (e : ∀ i, (L i).Frame x)
    (a : M.Frame x) :
    ∃ u : Aˣ, read P (f.app x) (row L x e) = u * a.coeff (s.eval x) ^ d

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
