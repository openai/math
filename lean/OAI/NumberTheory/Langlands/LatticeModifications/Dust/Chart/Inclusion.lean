module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Gear
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ChartAgreement
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Including a smaller signed award

On one actor and one tray, compare two signed charts. Hypotheses:
ordinary quotient pages agree; first signed award merely valid;
those signed solutions factor into the second signed award.
Construct the split injections on the signed pages
compatible with multiplication. These are the raw arrows needed when
approaching a packet tie; while specializing **from** generic, the smaller
signed solutions need not be all solutions in the tied theory.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart
open Supply
open scoped Ac

variable {K N : Ac.{0}} [Tensor K] [Tensor N]
variable {m : Mill K Badge} {G : TFun K N} {B : Badges}

variable (u v : Chart m G)

def baseHem (A) : Mor (u.book.v A) (v.book.v A) :=
  (u.base A).up ≫ₐ v.π A

def termHem (A H) : Mor (u.weave.term A H) (v.weave.term A H) :=
  u.baseHem v A ▷ₐ _

/-- Arrow on a signed piece: lift to the ambient column then descend.
We do not choose it via a kernel, so agreement in a growing inventory
is immediate. -/
def hem (c) : Mor (u.weave.v c) (v.weave.v c) :=
  ((u.signed c).up ≫ₐ (v.col c).down) ≫ₐ v.weave.retract c

/-- Hem hypotheses on a tray. -/
structure Hemmed (B : Badges) : Prop where
  fst : u.Valid B
  snd : v.Valid B
  flat₁ : u.weave.Flat B
  flat₂ : v.weave.Flat B
  base₁ {A} : A ⊆ B → u.π A ≫ₐ u.baseHem v A = v.π A
  base₂ {A} : A ⊆ B → v.π A ≫ₐ v.baseHem u A = u.π A
  factors {c : Cell Badge} : c.Fits B →
    ((u.signed c).up ≫ₐ (v.col c).down) ≫ₐ v.weave.retract c ≫ₐ v.weave.inc c =
    (u.signed c).up ≫ₐ (v.col c).down

variable {u v}

theorem Agrees.hem {m' : Mill K Badge} {u' v' : Chart m' G}
    (hu : Agrees B u u') (hv : Agrees B v v')
    {c : Cell Badge} (hc : c.Fits B) : ArrowEq (u.hem v c) (u'.hem v' c) :=
  ((hu.signed hc).up.seq (hv.col hc).down).seq (hv.weave.retract hc)

namespace Hemmed

variable (h : Hemmed u v B)
include h

theorem base_iso {A} (a : A ⊆ B) : (u.baseHem v A).IsIso := by
  refine ⟨v.baseHem u A, ?_, ?_⟩
  · erw [baseHem, Mor.seq_assoc, h.base₂ a]
    exact h.fst.quotient.split a
  · erw [baseHem, Mor.seq_assoc, h.base₁ a]
    exact h.snd.quotient.split a

theorem term_iso {A} (a : A ⊆ B) (H) : (u.termHem v A H).IsIso :=
  ((h.base_iso a).iso.tensor (.refl _)).hom_isIso

theorem term {A} (a : A ⊆ B) (H) : u.termπ A H ≫ₐ u.termHem v A H = v.termπ A H := by
  change ((G.mul ..).inv ≫ₐ u.π A ▷ₐ _) ≫ₐ u.baseHem v A ▷ₐ _ = _
  erw [Mor.seq_assoc, ← wr_seq, h.base₁ a]
  rfl

theorem terms {ι : Type} [Finite ι] {A : ι → Badges} (a : ∀ i, A i ⊆ B) (H) :
    u.termsπ H A ≫ₐ bipro.map (fun i => u.termHem v (A i) H) = v.termsπ H A := by
  apply bipro.ext_in
  intro i
  erw [Mor.seq_assoc, bipro.map_proj, ← Mor.seq_assoc, termsπ_proj, termsπ_proj,
    Mor.seq_assoc, h.term (a i)]
  rfl

theorem row {c : Cell Badge} (hc : c.Fits B) :
    (u.row c).down ≫ₐ bipro.map (fun e : Pair c.G => u.termHem v (c.A ∪ e.j) c.G) =
      (v.row c).down :=
  h.terms (fun e : Pair c.G => Finset.union_subset hc.sub
    (Finset.mem_powerset.mp (hc.grains e.mates.mem))) c.G

theorem col {c : Cell Badge} (hc : c.Fits B) :
    (u.col c).down ≫ₐ bipro.map (fun _ : Bits c.G => u.termHem v c.A c.G) =
      (v.col c).down :=
  h.terms (fun _ => hc.sub) c.G

theorem cycle {c : Cell Badge} (hc : c.Fits B) :
    ((u.signed c).up ≫ₐ (v.col c).down) ≫ₐ (v.mill.cell c).d = 0 := by
  erw [Mor.seq_assoc, ← h.snd.quotient.test hc]
  unfold test
  erw [← h.row hc, ← Mor.seq_assoc (G.map _), ← Mor.seq_assoc, (h.fst.splits hc).cycle, Mor.zero_seq]

theorem inc {c : Cell Badge} (hc : c.Fits B) :
    u.hem v c ≫ₐ v.weave.inc c =
      u.weave.inc c ≫ₐ bipro.map (fun _ : Bits c.G => u.termHem v c.A c.G) := by
  erw [hem, Mor.seq_assoc, h.factors hc, ← h.col hc,
    ← Mor.seq_assoc]; rfl

theorem coord {c : Cell Badge} (hc : c.Fits B) (i) :
    u.hem v c ≫ₐ v.weave.coord c i = u.weave.coord c i ≫ₐ u.termHem v c.A c.G := by
  unfold Weave.coord
  erw [← Mor.seq_assoc, h.inc hc]
  erw [Mor.seq_assoc, bipro.map_proj, ← Mor.seq_assoc]
  rfl

theorem split {c : Cell Badge} (hc : c.Fits B) :
    ∃ r, u.hem v c ≫ₐ r = aid _ := by
  obtain ⟨p,hp,-⟩ := (bipro.iso (fun _ : Bits c.G => (h.term_iso hc.sub c.G).iso)).hom_isIso
  refine ⟨v.weave.inc c ≫ₐ p ≫ₐ u.weave.retract c, ?_⟩
  erw [← Mor.seq_assoc _ (v.weave.inc c), h.inc hc, Mor.seq_assoc,
    ← Mor.seq_assoc _ p, hp, Mor.aid_seq, h.fst.signed.split hc]

theorem mul_base {A D E} (j : CatWords A D E) (s : E ⊆ B) :
    u.book.mul A D E ≫ₐ u.baseHem v E =
      u.baseHem v A ⊗ₐ u.baseHem v D ≫ₐ v.book.mul A D E := by
  change ((u.base A).up ⊗ₐ (u.base D).up ≫ₐ (m.b.map G).mul A D E ≫ₐ u.π E) ≫ₐ _ = _
  erw [Mor.seq_assoc, Mor.seq_assoc, h.base₁ s, h.snd.quotient.mul j s, ← Mor.seq_assoc,
    tMap_seq_tMap]
  rfl

omit h in
private theorem interchange {W W' X X' Y Z : N} (f : Mor W W') (g : Mor X X') :
    (f ▷ₐ Y) ⊗ₐ (g ▷ₐ Z) ≫ₐ (tInterchange ..).hom =
      (tInterchange ..).hom ≫ₐ (f ⊗ₐ g) ▷ₐ (Y ⊗ₒ Z) := by
  unfold tInterchange
  strings

theorem mul_term {c d e : Cell Badge} (j : Join c d e) (s : e.Fits B) :
    u.mill.mul c d e ≫ₐ u.termHem v e.A e.G =
      u.termHem v c.A c.G ⊗ₐ u.termHem v d.A d.G ≫ₐ v.mill.mul c d e := by
  unfold termHem Mill.mul
  conv => rhs; erw [← Mor.seq_assoc, interchange]
  erw [Mor.seq_assoc, tMap_seq_tMap, h.mul_base j.base s.sub, Mor.seq_aid]
  conv => rhs; erw [Mor.seq_assoc, tMap_seq_tMap, Mor.aid_seq]
  rfl

private theorem coord_ext {e : Cell Badge} (s : e.Fits B)
    {X} {a b : Mor X (v.weave.v e)}
    (eq : ∀ i, a ≫ₐ v.weave.coord e i = b ≫ₐ v.weave.coord e i) :
    a = b := by
  have ee : a ≫ₐ v.weave.inc e = b ≫ₐ v.weave.inc e := by
    apply bipro.ext_in
    intro i
    rw [Mor.seq_assoc, Mor.seq_assoc]; exact eq i
  rw [← Mor.seq_aid a, ← Mor.seq_aid b, ← h.snd.signed.split s, ← Mor.seq_assoc, ee,
    Mor.seq_assoc]

theorem mult {c d e : Cell Badge} (j : Join c d e)
    (a : c.Fits B) (b : d.Fits B) (s : e.Fits B) :
    u.weave.mult c d e ≫ₐ u.hem v e =
      u.hem v c ⊗ₐ u.hem v d ≫ₐ v.weave.mult c d e := by
  apply h.coord_ext s
  intro i
  rw [Mor.seq_assoc, h.coord s, ← Mor.seq_assoc, h.fst.signed.compat j s, Mor.seq_assoc]
  conv =>
    rhs
    rw [Mor.seq_assoc, h.snd.signed.compat j s, ← Mor.seq_assoc, tMap_seq_tMap,
      h.coord a, h.coord b, ← tMap_seq_tMap, Mor.seq_assoc]
  erw [h.mul_term j s]
  rfl

theorem plain {A} (a : A ⊆ B) : ArrowEq (u.hem v ⟨A, ∅⟩) (u.baseHem v A) := by
  have hc := castArrow_arrowEq (h.flat₁ A a (Bits.top _)).src.symm
    (h.flat₂ A a (Bits.top _)).src.symm (u.baseHem v A)
  refine (ArrowEq.ofEq ?_).trans hc
  have fit : (Cell.mk A ∅).Fits B :=
    ⟨a, Finset.empty_subset _, by simp⟩
  apply h.coord_ext fit
  intro i
  rw [h.coord fit]
  refine ((h.flat₁ A a i).seq .rfl).transfer (hc.seq (h.flat₂ A a i)) ?_
  unfold termHem
  erw [Mor.seq_assoc, wl_seq_wr]
  conv =>
    rhs
    erw [← Mor.seq_assoc, tRUnit_inv_nat, Mor.seq_assoc, wr_seq_wl]
  rfl

end Hemmed
end OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart
