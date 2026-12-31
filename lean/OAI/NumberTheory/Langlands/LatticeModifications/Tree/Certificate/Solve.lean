module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Approx
public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Built
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Join
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Change
import all OAI.NumberTheory.Langlands.LatticeModifications.Tree.Quotient

/-!
# Assembling finite certificates on a tree

Like `treeQuotient` we induct with further change of coefficients
as part of the statement. We need here access to the private
`Edge.descent` of the quotient proof, hence the all-import.
-/

section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate

open scoped Ac

open CategoryTheory

variable {S T : Type} {w : S → ℝ} {v : T → ℝ}
  {V W : Ac.{0}} [Abel V] [Measured V] [LengthComplete V]
  [Abel W] [Measured W] [LengthComplete W]
  {X : Node w V} {Y : Node v W} {G : X.Act ⥤ Y.Act} {M N : Type} {t : T}
  {e : Edge X Y G t N} {A E : X.Act} {r : M → (A ⟶ E)} {l : ℝ}
  {Seed : ℝ → X.Act → Prop} {d : ℕ} {c : ℝ}
  {B : Y.Act} {i : IsoA (Y.val t B) (e.F (X.val e.s A))} {g : N → (B ⟶ G.obj A)}

private lemma step
    (hX : X.Basis Seed d) (he : e.Law Seed c) (hc : l < c)
    (hr : X.Regular r l) (hl : e.Lift i g)
    {U : Ac.{0}} [Abel U] [Measured U] [LengthComplete U]
    {L : AF W U} (hL : Passive L)
    {st : Stencil (X.val e.s A) M}
    (old : Solved (st.map (e.F.seq L))
      (fun m => L.map (e.F.map (X.row r e.s m)))) :
    Solved ((e.attach i st).map L)
      (fun p => L.map (Y.row (Tree.attach G g r) t p)) := by
  have dsc := Edge.descent hX he hc hr hL
  have eq : (fun p => L.map (Y.row (Tree.attach G g r) t p)) =
      fun (p : M × N) => L.map i.hom ≫ₐ
        (L.map (e.beta A p.2) ≫ₐ L.map (Y.map t (G.map (r p.1)))) := by
    funext ⟨m,n⟩
    change L.map (Y.map t (g n ≫ G.map (r m))) = _
    have a : Y.map t (g n) = i.hom ≫ₐ e.beta A n := hl.comm n
    rw [Node.map_comp, a, Mor.seq_assoc, L.map_seq, L.map_seq]
  rw [eq, Edge.attach, map_pre, map_attach]
  exact (join dsc old).pre (L.iso i)

public theorem solve {st : ∀ s, l < w s → Stencil (X.val s A) M}
    (b : Built X l r st) (s : S) (hs : l < w s)
    {L : AF V W} (hL : Passive L) :
    Solved ((st s hs).map L) (fun m => L.map (X.row r s m)) := by
  induction b with
  | @root S w V _ _ _ X _ A _ =>
    have a : X.row (start A) s = fun _ => aid (X.val s A) :=
      funext fun _ => X.map_id s A
    simp only [a, L.map_aid]
    exact solved_aid _
  | join prev G g basis e i lift law ih =>
    obtain ⟨c,hc,he⟩ := law s hs
    exact step basis he hc (fun t ht => (treeQuotient prev t ht).1) (lift s hs) hL
      (ih _ (hc.trans_le he.room) (he.passive.seq hL))

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate
