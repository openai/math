module

public import OAI.NumberTheory.Langlands.WireSys.Pull
public import OAI.NumberTheory.Langlands.WireSys.Spectate
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# A single cell for pins

The pulled spectator wire system; operators coded on it by a single
graph predicate. No abelian model needed to write the code.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins

open scoped Ac
open ActionA

/-- Moving an isomorphism past preimage. -/
lemma square_pre {D : Ac} (P : PP D) {X X' Y Y' : D}
    (e : IsoA X X') (d : IsoA Y Y')
    {f : Mor X Y} {g : Mor X' Y'} (h : f ≫ₐ d.hom = e.hom ≫ₐ g)
    (p : P.pred Y) :
    P.map e.hom (P.pre f p) = P.pre g (P.map d.hom p) := by
  have t : e.inv ≫ₐ f = g ≫ₐ d.inv := by
    rw [← Mor.seq_aid (e.inv ≫ₐ f), ← d.hom_inv,
      Mor.seq_assoc, ← Mor.seq_assoc f, h, Mor.seq_assoc, IsoA.inv_hom_seq]
  rw [P.map_hom, P.map_hom, ← P.pre_seq, t, P.pre_seq]

variable {A C : Ac.{0}} [Tensor A] [Tensor C]

abbrev panelAct (J : TFun A C) := (regular C).restrict J

abbrev fork (A : Ac) [Tensor A] : A := bip (tUnit A) (tUnit A)

/-- Graph writing device: the kernel of this arrow is the code. -/
def key (J : TFun A C) {R} (a : Mor R R) :
    Mor (R ⊗ₒ J (fork A)) (R ⊗ₒ J (tUnit A)) :=

  a ⊗ₐ J.map bip.fst - R ◁ₐ J.map bip.snd

abbrev cell (P : WireSys C) (J : TFun A C) {R} (h : P.mass R = 1) : WireSys A :=
  (P.spectate R h).pull J

/-- The graph predicate for an operator on a battery. -/
def code (P : WireSys C) (J : TFun A C) {R} (a : Mor R R) :
    P.pred (R ⊗ₒ J (fork A)) := P.pre (key J a) ⊥

abbrev label (P : WireSys C) (J : TFun A C) {R} (h : P.mass R = 1) (a : Mor R R) :
    (cell P J h).pred (fork A) := code P J a

lemma cell_cyl (P : WireSys C) (J : TFun A C) {R} (h : P.mass R = 1) {X}
    (p : P.pred (R ⊗ₒ J X)) (Y) :
    (cell P J h).ten.cyl Y (X := X) p =
      P.map ((panelAct J).assoc R X Y).hom (P.ten.cyl (J Y) p) := by
  exact (P.toPP.map_seq (tAssoc ..).hom (R ◁ₐ (J.mul X Y).hom) _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Pins
