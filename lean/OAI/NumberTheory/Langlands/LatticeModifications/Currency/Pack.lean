module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.CoreAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.BatchDeal

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac

/-!
# Packing a mint

The packing operation allows finite sums among the credentialed observations,
moving to a batched hall with unchanged underlying category.
Form the new gauges in the category of morphisms with support in the
complement of the chosen storage zone, to meet the support requirement
automatically.

Note that indices and wires batch like the downstairs Hall, but comparisons
are defined by gauge, not definitionally by addition. We also pack the ledger,
using batching of deals.
-/

namespace Splice

variable {C D E : Ac.{0}} (G : AF C E) (H : AF D E)
  {I J : Type} [Finite I] [Finite J]
  {X : I → C} {Y : I → D}

/-- Add up gauge isomorphisms. -/
def add (α : ∀ i, IsoA (G (X i)) (H (Y i))) :
    IsoA (G (bipro X)) (H (bipro Y)) :=
  (G.biproIso X).trans ((bipro.iso α).trans (H.biproIso Y).symm)

theorem proj (α : ∀ i, IsoA (G (X i)) (H (Y i))) (i) :
    (add G H α).hom ≫ₐ H.map (bipro.proj Y i) = G.map (bipro.proj X i) ≫ₐ (α i).hom := by
  change (_ ≫ₐ bipro.map _ ≫ₐ (H.biproIso Y).inv) ≫ₐ _ = _
  rw [Mor.seq_assoc, Mor.seq_assoc, H.biproIso_inv_proj, bipro.map_proj, G.biproIso_hom_proj_seq]

open bipro

theorem square {X' : J → C} {Y' : J → D}
    (α : ∀ i, IsoA (G (X i)) (H (Y i))) (β : ∀ j, IsoA (G (X' j)) (H (Y' j)))
    (f : ∀ j i, Mor (X i) (X' j)) (g : ∀ j i, Mor (Y i) (Y' j))
    (h : ∀ j i, (α i).hom ≫ₐ H.map (g j i) = G.map (f j i) ≫ₐ (β j).hom) :
    (add G H α).hom ≫ₐ H.map (matrix g) = G.map (matrix f) ≫ₐ (add G H β).hom := by
  apply (H.biproIso Y').hom_isIso.cancel_right.mp
  change (((G.biproIso X).hom ≫ₐ map _ ≫ₐ (H.biproIso Y).inv) ≫ₐ _) ≫ₐ _ =
    (_ ≫ₐ (G.biproIso X').hom ≫ₐ map _ ≫ₐ (H.biproIso Y').inv) ≫ₐ _
  simp only [Mor.seq_assoc, H.biproIso_matrix, IsoA.inv_hom_seq, IsoA.inv_hom, Mor.seq_aid]
  rw [← Mor.seq_assoc (G.map _), G.biproIso_matrix, Mor.seq_assoc]
  exact congrArg ((G.biproIso X).hom ≫ₐ ·) (bipro.ext fun j i => by
    rw [entry_map_seq, entry_seq_map, entry_matrix, entry_matrix]
    exact h j i)

end Splice

variable {R S E : Ac.{0}} [Tensor R] [Abel R] [Measured R]
  [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
variable {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
variable {t : Tax R S} {s : Pocketlet T r} {v w : Venue.{0} d r}

namespace Mint

open Pocket
variable (x : Mint.{0,0} t (s.shrink v)) {I J : Type} [Finite I] [Finite J]

abbrev target (i : x.ix) : S := v.hall.wire (x.idx i)

abbrev wrapped (i : x.ix) :
    IsoA (passive d s.zoneᶜ (t (x.wire i))) (passive d s.zoneᶜ (x.target i)) :=
  package (x.twist i) (x.support i)

def wrapSum (f : I → x.ix) :
    IsoA (passive d s.zoneᶜ (t (bipro (x.wire ∘ f))))
      (passive d s.zoneᶜ (bipro (x.target ∘ f))) :=
  Splice.add (X := x.wire ∘ f) (Y := x.target ∘ f)
    (t.toAF.seq (passive d s.zoneᶜ)) _ (fun i => x.wrapped (f i))

@[implicit_reducible]
def packIdx : Batch x.lodge.down → Batch v.hall
  | .unit i => .unit (x.idx i)
  | @Batch.sum _ _ _ _ _ _ _ f => .sum (x.idx ∘ f)

def packWrap (b : Batch x.lodge.down) :
    IsoA (passive d s.zoneᶜ (t b.atom.wire))
      (passive d s.zoneᶜ (x.packIdx b).atom.wire) :=
  match b with
  | .unit i => x.wrapped i
  | @Batch.sum _ _ _ _ _ _ _ f => x.wrapSum f

/-- Packed mint. `packIdx` is defined on batches of mint indices; its
target is batches in the **original** hall (not in the shrunk hall). -/
@[implicit_reducible]
def pack : Mint t (s.shrink v.batch) where
  ix := Batch x.lodge.down
  wire b := b.atom.wire
  idx := x.packIdx
  twist b := (forget d s.zoneᶜ).iso (x.packWrap b)
  support b := (x.packWrap b).hom.2

theorem sum_range (f : I → v.ix) (h : ∀ i, f i ∈ Set.range x.idx) :
    Batch.sum f ∈ Set.range x.pack.idx := by
  choose g e using h
  exact ⟨Batch.sum g, congrArg Batch.sum (show x.idx ∘ g = f from funext e)⟩

abbrev sumTwist (f : I → x.ix) :
    IsoA (F (t (bipro (x.wire ∘ f)))) (F (bipro (x.target ∘ f))) :=
  x.pack.twist (Batch.sum f)

theorem proj (f : I → x.ix) (i) :
    (x.sumTwist f).hom ≫ₐ F.map (bipro.proj (x.target ∘ f) i) =
      F.map (t.map (bipro.proj (x.wire ∘ f) i)) ≫ₐ (x.twist (f i)).hom :=
  congrArg (forget d s.zoneᶜ).map
    (Splice.proj (X := x.wire ∘ f) (Y := x.target ∘ f)
      (t.toAF.seq (passive d s.zoneᶜ)) (passive d s.zoneᶜ)
      (fun i => x.wrapped (f i)) i)

theorem square (f : I → x.ix) (g : J → x.ix)
    (e : ∀ j i, Mor (x.wire (f i)) (x.wire (g j)))
    (c : ∀ j i, Mor (x.target (f i)) (x.target (g j)))
    (h : ∀ j i, (x.twist (f i)).hom ≫ₐ F.map (c j i) =
      F.map (t.map (e j i)) ≫ₐ (x.twist (g j)).hom) :
    (x.sumTwist f).hom ≫ₐ F.map (bipro.matrix c) =
      F.map (t.map (bipro.matrix e)) ≫ₐ (x.sumTwist g).hom :=
  congrArg (forget d s.zoneᶜ).map
    (Splice.square (X := x.wire ∘ f) (X' := x.wire ∘ g)
      (t.toAF.seq (passive d s.zoneᶜ)) (passive d s.zoneᶜ)
      (fun i => x.wrapped (f i)) (fun j => x.wrapped (g j)) e c
      (fun j i => Subtype.ext (h j i)))

end Mint

variable {M : Type}

/-- Batch the contacts, keeping the batched downstairs wires. -/
def packDeal {x : Mint.{0,0} t (s.shrink v)} {y : Mint.{0,0} t (s.shrink w)}
    (D : Deal x.lodge.down y.lodge.down M) :
    Deal x.pack.lodge.down y.pack.lodge.down M :=
  ⟨D.batch.ker, D.batch.mass⟩

@[implicit_reducible]
def Ledger.pack {x y u : Venue.{0} d r} (l : Ledger.{0,0} t s x y u M) :
    Ledger t s x.batch y.batch u.batch M where
  X := l.X.pack
  Y := l.Y.pack
  U := l.U.pack
  ordinary := packDeal l.ordinary
  paid := packDeal l.paid
  bank := l.bank

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
