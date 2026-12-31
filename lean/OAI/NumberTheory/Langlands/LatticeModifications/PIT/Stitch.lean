module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterDial
public import OAI.NumberTheory.Langlands.LatticeModifications.Sew
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-!
# Prefix sewing for packets

A prefix packet presented on a dial. The wire of
this prefix times a packet is a biproduct indexed by the dial. Each
component uses the simpler text prefix and adds the auxiliary
spectator afterward. On a left-whiskered matrix, the action is
componentwise right-whiskering the values with text prefixes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac
open Supply

namespace Cable

variable {C : Ac.{0}} {I J : Type} [Fintype I] [Fintype J]
variable {X : I × J → C} {x : C} {Y : I → C}
variable (a : Cable X x) (b : ∀ i, Cable (fun j => X (i,j)) (Y i))

/-- Regroup a cable by rows. -/
def gather : Cable Y x :=
  (bp Y).out (((bp Y).prod b).iso a)

theorem incl_gather (i j) :
    (b i).incl j ≫ₐ (a.gather b).incl i = a.incl (i,j) := by
  simp only [gather, out, ← Mor.seq_assoc]
  exact ((bp Y).prod b).incl_compare _ (i,j)

theorem gather_proj (i j) :
    (a.gather b).proj i ≫ₐ (b i).proj j = a.proj (i,j) := by
  simp only [gather, out, Mor.seq_assoc]
  exact a.compare_proj _ (i,j)

end Cable

variable {I : Type} (M : Machine I) (i : I)

@[instance_reducible] def Machine.perch (A : Tokens) : Pkt (M.N i) Grade :=
  .atom (deg A) (tUnit _)

def Machine.loomCable (p : Pkt (M.N i) Grade) :
    Cable (fun j => M.base i (p.term j)) (M.wire i p) :=
  Cable.bp _

variable {M i}

namespace Dial

variable {J : Type} [Fintype J] {A : J → Tokens} {E : J → M.N i}
variable {z : Pkt (M.N i) Grade} (c : Dial M i z A E) (p : Pkt (M.N i) Grade)

/-- Small cable after spectator. -/
def twig (B : Tokens) (X : M.N i) :
    Cable (fun k : p.idx => M.base i ((Posture.stub _ (deg B)).mul (p.term k)) ⊗ₒ X)
      (M.wire i ((M.perch i B).mul p) ⊗ₒ X) :=
  ((M.loomCable i ((M.perch i B).mul p)).map (tRight X)).reindex ((Equiv.punitProd _).symm)

/-- Rowwise cable on joint wires. -/
def thicket :
    Cable (fun jk : J × p.idx =>
        M.base i ((Posture.stub _ (deg (A jk.1))).mul (p.term jk.2)) ⊗ₒ E jk.1)
      (M.wire i (z.mul p)) :=
  ((M.loomCable i _).reindex (c.idx.prodCongr (.refl _))).via
    fun jk => (c.pos jk.1).sew (M.R i) _

/-- Peel off auxiliaries in a prefix. -/
def stitch :
    Cable (fun j => M.wire i ((M.perch i (A j)).mul p) ⊗ₒ E j)
      (M.wire i (z.mul p)) :=
  (c.thicket p).gather fun j => twig p (A j) (E j)

theorem incl_stitch (j k) :
    (twig p (A j) (E j)).incl k ≫ₐ (c.stitch p).incl j = (c.thicket p).incl (j,k) :=
  (c.thicket p).incl_gather (fun j => twig p (A j) (E j)) j k

theorem stitch_proj (j k) :
    (c.stitch p).proj j ≫ₐ (twig p (A j) (E j)).proj k = (c.thicket p).proj (j,k) :=
  (c.thicket p).gather_proj (fun j => twig p (A j) (E j)) j k

variable {p} {q : Pkt (M.N i) Grade} (f : Mat (M.R i) (M.bench i).A p q)

private theorem twig_cell (B X k l) :
    (M.bench i).F.map ((twig p B X).incl k) ≫ₐ
      (M.bench i).A.wr (M.fire i (f.wl (M.perch i B))) X ≫ₐ
      (M.bench i).F.map ((twig q B X).proj l) =
        (M.bench i).A.wr ((f.at k l).wl (Posture.stub _ (deg B))).eval X := by
  change (M.bench i).F.map ((M.into i ((M.perch i B).mul p) ((),k)) ▷ₐ X) ≫ₐ _ ≫ₐ
      (M.bench i).F.map ((M.off i ((M.perch i B).mul q) ((),l)) ▷ₐ X) = _
  rw [← (M.bench i).A.wr_passive,← (M.bench i).A.wr_passive,
    ← (M.bench i).A.wr_seq,← (M.bench i).A.wr_seq, M.fire_cell, f.wl_same]
  rfl

private theorem thicket_cell (j j' k l) :
    (M.bench i).F.map ((c.thicket p).incl (j,k)) ≫ₐ
      M.fire i (f.wl z) ≫ₐ
      (M.bench i).F.map ((c.thicket q).proj (j',l)) =
    (M.bench i).F.map (((c.pos j).sew (M.R i) (p.term k)).hom) ≫ₐ
      ((f.wl z).at (c.idx j,k) (c.idx j',l)).eval ≫ₐ
      (M.bench i).F.map (((c.pos j').sew (M.R i) (q.term l)).inv) := by
  rw [← M.fire_cell]
  simp only [thicket,Cable.via,(M.bench i).F.map_seq,Mor.seq_assoc]
  rfl

private theorem stitches (j j' k l) :
    (M.bench i).F.map ((c.thicket p).incl (j,k)) ≫ₐ M.fire i (f.wl z) ≫ₐ
      (M.bench i).F.map ((c.thicket q).proj (j',l)) =
    (M.bench i).F.map ((twig p (A j) (E j)).incl k) ≫ₐ
      (M.bench i).A.wr (M.fire i (f.wl (M.perch i (A j)))) (E j) ≫ₐ
      (M.bench i).F.map ((c.stitch q).incl j) ≫ₐ
      (M.bench i).F.map ((c.thicket q).proj (j',l)) := by
  rw [thicket_cell, ← (M.bench i).F.map_seq, ← stitch_proj, ← Mor.seq_assoc]
  rw [← Mor.seq_assoc ((c.stitch _).incl _)]
  obtain rfl|ne := eq_or_ne j j'
  · rw [Cable.diag, Mor.aid_seq, twig_cell, Mat.wl_same,← Posture.sew_natural,
      Mor.seq_assoc, ← (M.bench i).F.map_seq]
    simp
  · rw [Mat.wl_ne _ _ _ _ (c.idx.injective.ne ne), Cable.off _ ne]
    simp

theorem stitch_natural (j) :
    (M.bench i).F.map ((c.stitch p).incl j) ≫ₐ M.fire i (f.wl z) =
      (M.bench i).A.wr (M.fire i (f.wl (M.perch i (A j)))) (E j) ≫ₐ
      (M.bench i).F.map ((c.stitch q).incl j) := by
  apply ((twig p (A j) (E j)).map (M.bench i).F).ext_out
  intro k
  dsimp only [Cable.map]
  rw [← Mor.seq_assoc, ← (M.bench i).F.map_seq, incl_stitch]
  apply ((c.thicket q).map (M.bench i).F).ext_in
  rintro ⟨j',l⟩
  simp only [Mor.seq_assoc]
  exact c.stitches ..

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
