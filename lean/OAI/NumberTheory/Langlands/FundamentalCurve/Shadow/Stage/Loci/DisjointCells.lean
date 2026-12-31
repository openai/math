module
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowLoci

/-! # Cells for disjoint supports are comaximal -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open TopologicalSpace
variable {k W M : Type} [Field k] {P : Pool W} {m : M → Model k P}
variable {G : Ground} {A : Arena G}
variable {B : Stage m} {i : M} {s : Scores A (m i).R}

theorem Loci.disjoint_cells (h : B.Loci i s) {C D}
    (hd : Disjoint (C : Compacts G.Pt).carrier (D : Compacts G.Pt).carrier) :
    B.cell i s C ⊔ B.cell i s D = ⊤ := by
  by_contra hn
  obtain ⟨J,hJ,hj⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨hc,hd'⟩ := sup_le_iff.mp hj
  obtain ⟨p,hp,hpj⟩ := (h.union _ _ hJ.isPrime).mp hd'
  have hnot : ¬B.cell i s C ≤ B.cell i s {p} := fun he =>
    Set.disjoint_left.mp hd ((h.cell_le.mp he) (Set.mem_singleton _)) hp
  have hm : B.Misses i s (B.cell i s C) (A.inc p) :=
    not_not.mp (mt (h.point_le (h.cell_closed C) p).mpr hnot)
  apply hJ.ne_top
  exact top_unique (((h.disjoint (h.cell_closed C) p).mpr hm).symm.le.trans (sup_le hc hpj))

theorem Loci.coprime (h : B.Loci i s) {C D} {x y : B.Chart}
    (hd : Disjoint (C : Compacts G.Pt).carrier (D : Compacts G.Pt).carrier)
    (hx : B.cell i s C ≤ (Ideal.span {x}).radical)
    (hy : B.cell i s D ≤ (Ideal.span {y}).radical) :
    IsCoprime x y := by
  apply (Ideal.isCoprime_span_singleton_iff ..).mp
  rw [Ideal.isCoprime_iff_sup_eq]
  apply Ideal.radical_eq_top.mp
  apply top_unique
  rw [← h.disjoint_cells hd]
  exact sup_le (hx.trans (Ideal.radical_mono le_sup_left))
    (hy.trans (Ideal.radical_mono le_sup_right))

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
