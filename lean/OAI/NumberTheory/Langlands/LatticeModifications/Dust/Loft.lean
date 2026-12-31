module

public import OAI.NumberTheory.Langlands.LatticeModifications.Furnace
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Enlarge
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Compatibility of the added pad
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust

open scoped Ac

variable {K : Ac.{0}} [Tensor K]

private lemma packed_emit (m : Mill K Badge) (r : Book K Badges)
    (A B H j k) :
    (tAssoc _ _ (r.v H)).hom ≫ₐ (m.pad r).emit A B H j k =
      m.emit A B H j k ▷ₐ _ ≫ₐ (tAssoc ..).hom := by
  have h : (m.pad r).turn H j k = (m.turn H j k ▷ₐ _ ≫ₐ (tAssoc ..).hom) := by
    change (m.r.turn H j ▷ₐ _ ≫ₐ (tAssoc ..).hom) ≫ₐ m.proj j k ▷ₐ _ =
      (m.r.turn H j ≫ₐ m.proj j k ▷ₐ _) ▷ₐ _ ≫ₐ (tAssoc ..).hom
    strings!
  unfold Mill.emit
  rw [h]
  strings!

private lemma packed_d (m : Mill K Badge) (r : Book K Badges) (c : Cell Badge) :
    (m.cell c).d ▷ₐ _ ≫ₐ (m.padRow r c).hom =
      (m.padCol r c).hom ≫ₐ ((m.pad r).cell c).d := by
  have h : Problem.Coupled (m.cell c) ((m.pad r).cell c)
      (fun _ => (tAssoc _ _ (r.v c.G)).hom) (fun _ => (tAssoc ..).hom) := by
    intro e k
    exact congrArg (_ ≫ₐ ·) (packed_emit m r _ _ _ e.j k)
  exact h.d.symm

variable {N : Ac.{0}} [Tensor N] {G : TFun K N}
variable {ι : Type} [Finite ι]
variable {m : Mill K Badge} {r : Book K Badges}

private lemma diagonal (g : Chart m G) (H) (A : ι → Badges) (i) :
    (g.terms H A).proj ≫ₐ G.map (bipro.proj _ i) =
      G.map (bipro.proj _ i) ≫ₐ (g.term (A i) H).proj := by
  erw [Slice.proj, Slice.proj, Mor.seq_assoc, g.terms_up_proj,
    ← Mor.seq_assoc, g.termsπ_proj, Mor.seq_assoc]

private def pack (G : TFun K N) (m : Mill K Badge) (r : Book K Badges) (H) (A : Badges) :
    Mor (G (m.term A H) ⊗ₒ G (r.v H)) (G ((m.pad r).term A H)) :=
  (G.mul ..).hom ≫ₐ G.map (tAssoc ..).hom

private def packMany (G : TFun K N) (m : Mill K Badge) (r : Book K Badges)
    (H) (A : ι → Badges) :
    Mor (G (bipro fun i => m.term (A i) H) ⊗ₒ G (r.v H))
        (G (bipro fun i => (m.pad r).term (A i) H)) :=
  (G.mul ..).hom ≫ₐ G.map (Problem.expand fun _ => (tAssoc ..).hom)

private lemma packMany_proj (H) (A : ι → Badges) (i) :
    packMany G m r H A ≫ₐ G.map (bipro.proj _ i) =
      G.map (bipro.proj _ i) ▷ₐ _ ≫ₐ pack G m r H (A i) := by
  unfold packMany pack
  erw [Mor.seq_assoc, ← AF.map_seq, Problem.expand_proj]
  strings! [G]

private lemma pack_proj {g : Chart m G} {h : Chart (m.pad r) G}
    (e : g.base = h.base) (H) (A : Badges) :
    (g.term A H).proj ▷ₐ _ ≫ₐ pack G m r H A =
      pack G m r H A ≫ₐ (h.term A H).proj := by
  change (((G.mul ..).inv ≫ₐ (g.base A).down ▷ₐ _) ≫ₐ
      (g.base A).up ▷ₐ _ ≫ₐ (G.mul ..).hom) ▷ₐ _ ≫ₐ pack G m r H A =
    pack G m r H A ≫ₐ ((G.mul ..).inv ≫ₐ (h.base A).down ▷ₐ _) ≫ₐ
      (h.base A).up ▷ₐ _ ≫ₐ (G.mul ..).hom
  unfold pack
  erw [e]
  strings! [G]

private lemma packMany_diagonal {g : Chart m G} {h : Chart (m.pad r) G}
    (e : g.base = h.base) (H) (A : ι → Badges) :
    (g.terms H A).proj ▷ₐ _ ≫ₐ packMany G m r H A =
      packMany G m r H A ≫ₐ (h.terms H A).proj := by
  apply (G.biproIso _).hom_isIso.cancel_right.mp
  apply bipro.ext_in
  intro i
  simp only [Mor.seq_assoc, AF.biproIso_hom_proj]
  rw [packMany_proj, diagonal, ← Mor.seq_assoc, ← wr_seq, diagonal, wr_seq, Mor.seq_assoc,
    pack_proj e, ← Mor.seq_assoc (packMany ..), packMany_proj, Mor.seq_assoc]

theorem pad_law (m : Mill K Badge) (r : Book K Badges) : PadLaw m r where
  d := packed_d m r
  col _ _ e c := packMany_diagonal e c.G (fun _ : Bits c.G => c.A)
  row _ _ e c := packMany_diagonal e c.G (fun k : Pair c.G => c.A ∪ k.j)

end OAI.NumberTheory.Langlands.LatticeModifications.Dust
