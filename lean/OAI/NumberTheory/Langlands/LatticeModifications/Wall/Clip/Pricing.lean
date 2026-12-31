module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Book
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Marker
public import OAI.NumberTheory.Langlands.AG.Bev.Cuts
public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic

/-!
Pricing interface for clipping stocks at a marker over the Witt ring.

Input fixed: marker and book (candidate stocks for some bare market).
Output fixed: a quote for marked prices, a residue cutting presentation.
For any marked goal and form and epoch (usable ordnance),
if the book has assets and is honest and the bare trading rules hold,
the quote yields marked trading rules and renders from the bare market.
Stock portability always transfers.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open AG Space _root_.CategoryTheory _root_.WittVector

section Desks
variable {k : Type} [CommRing k] {X D : Space k} {β : Type}

def deskD (i : D ⟶ X) (L : β → QC.Line X) (j : β) := (L j).pull i

def deskE (Q : QC X) (L : β → QC.Line X) : Option β → QC.Line (ProjB Q)
  | some j => (L j).pull (Grass.π Q 1)
  | none => (ProjB.O1 Q).dual

end Desks

variable {R : Roster} {S : Shape R} {Z : Space (WittVector R.p R.k)}
  {Seal : Setting R → Type} {j : S.Panel} {D : Space R.k}

/-- The panel classes from panel lines. -/
def panels (S : Shape R) (L : S.Panel → QC.Line (Z.baseChange constantCoeff)) :
    Panels S Z :=
  fun k => EPicR.cls (L k).quiet

structure Verdict (I : QIdeal Z) (i : D ⟶ Z.baseChange constantCoeff)
    (L : S.Panel → QC.Line (Z.baseChange constantCoeff))
    (bare : Brocade S) (b : Book Z j Seal) (q : Quote S Seal)
    (Q : QC (Z.baseChange constantCoeff)) (goal : Goal S Seal) (form : Form S) : Prop where
  port {A : Ordnance S} {E : Setting R} {v : E.View A.D} {c c' n U} :
    b.Portable A v c c' n U → (q.market goal form).Portable A v c c' n U
  deal {A : Ordnance S} {c c₀ n} :
    A.Usable → A.Epoch → bare.Trade A c₀ n →
      b.Assets bare A c c₀ n (panels S L) → b.Honest A c n I goal →
        (q.market goal form).Trade A c n ∧
        (q.market goal form).Renders bare A c c₀ n (deskD i L) (deskE Q L)

/-- Clipping a book for a marker on the cast space over Witt vectors. -/
class PricingAPI (S : Shape R) : Prop where
  prices {n : ℕ} {E : Type} {P : Profile n E}
    {a : Mosaic P.word} (z : P.Marker a (WittVector R.p R.k)) (idx : P.Panel ≃ S.Panel)
    (bare : Brocade S) {Seal : Setting R → Type} {j : S.Panel}
    (b : Book (P.castSpace a (WittVector R.p R.k)) j Seal) :
    ∃ q : Quote S Seal, 0 < q.aperture ∧
      ∃ (Q : QC (P.castSpace a R.k)) (m : Q ⟶ QC.unit _),
      Bev.Cuts (z.baseChange constantCoeff).ι m ∧
      ∀ goal form,
        Verdict z.closed.ideal (z.baseChange constantCoeff).ι
          (fun k => P.castLine a R.k (idx.symm k)) bare b q Q goal form

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
