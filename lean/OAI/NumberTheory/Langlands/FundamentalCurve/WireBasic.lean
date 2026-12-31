module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Pres

/-! # Elementary consequences on wires -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable (W : Wires A k) [W.Laws]
variable {X Y Z X' Y' : W.C}

namespace Wires

omit [W.Laws] in
@[simp] theorem rank_aid (X) : W.score.rank (aid X) = W.size X := rfl

theorem size_nonneg (X) : 0 ≤ W.size X := W.score.rank_nonneg _

theorem rank_le_src (f : Mor X Y) : W.score.rank f ≤ W.size X := by
  simpa only [rank_aid, Mor.aid_seq] using W.seq.rank_left (aid X) f

theorem rank_le_tgt (f : Mor X Y) : W.score.rank f ≤ W.size Y := by
  simpa only [rank_aid, Mor.seq_aid] using W.seq.rank_right f (aid Y)

theorem rank_iso (i : IsoA X Y) : W.score.rank i.hom = W.size X := by
  refine le_antisymm (W.rank_le_src _) ?_
  simpa only [rank_aid, i.hom_inv] using W.seq.rank_left i.hom i.inv

theorem size_iso (i : IsoA X Y) : W.size X = W.size Y :=
  le_antisymm ((W.rank_iso i).symm.trans_le (W.rank_le_tgt _))
    ((W.rank_iso i.symm).symm.trans_le (W.rank_le_tgt _))

@[simp] theorem size_zero : W.size 0 = 0 := by
  rw [size, Mor.aid_zero]; exact W.score.rank_zero

@[simp] theorem size_tensor (X Y) : W.size (X ⊗ₒ Y) = W.size X * W.size Y := by
  simpa only [rank_aid, tMap_aid] using (W.tensorPair (aid X) (aid Y)).rank

theorem eq_zero_src (h : W.size X = 0) (f : Mor X Y) : f = 0 :=
  W.score.rank_eq_zero.mp (le_antisymm ((W.rank_le_src f).trans_eq h) (W.score.rank_nonneg _))

theorem clear_inv {i : IsoA X Y} (hi : W.score.Clear i.hom) : W.score.Clear i.inv :=
  (W.inverse i).clear hi

theorem clear_inv_iff (i : IsoA X Y) : W.score.Clear i.inv ↔ W.score.Clear i.hom :=
  ⟨W.clear_inv (i := i.symm), W.clear_inv⟩

theorem post (X) {i : IsoA Y Y'} (hi : W.score.Clear i.hom) :
    W.score.Pres W.score 1 (fun f : Mor X Y => f ≫ₐ i.hom) :=
  W.seq.pres W.seq hi (W.clear_inv hi) (by simp)

theorem pre (Y) {i : IsoA X' X} (hi : W.score.Clear i.hom) :
    W.score.Pres W.score 1 (fun f : Mor X Y => i.hom ≫ₐ f) :=
  W.seq.swap.pres W.seq.swap hi (W.clear_inv hi) (by simp)

theorem transport {i : IsoA X X'} {j : IsoA Y Y'} (hi : W.score.Clear i.hom) (hj : W.score.Clear j.hom) :
    W.score.Pres W.score 1 (fun f : Mor X Y => i.inv ≫ₐ f ≫ₐ j.hom) :=
  ((W.post _ hj).trans (W.pre _ (i := i.symm) (W.clear_inv hi))).adjust (one_mul _) (by intros; rfl)

theorem whiskerL (Z) (h : 0 < W.size Z) :
    W.score.Pres W.score (W.size Z) (fun f : Mor X Y => Z ◁ₐ f) := by
  apply ((W.whisker Z h).trans
    (W.transport (W.clear_tBraid X Z) (W.clear_tBraid Y Z))).adjust (mul_one _)
  intro f
  rw [tBraid_nat, IsoA.inv_hom_seq]

/-- Scores on tensor products, by whiskering with positive size or zero. -/
structure TensorFacts (f : Mor X X') (g : Mor Y Y') : Prop where
  rat : W.score.rat (f ⊗ₐ g)
  height : W.score.height (f ⊗ₐ g) ≤ W.score.height f * W.size Y + W.score.height g * W.size X'
  tr (z) : W.score.tr z (f ⊗ₐ g) = W.score.tr z f ⊗ₐ W.score.tr z g
  tan (p) : W.score.StrictAt p f → W.score.StrictAt p g →
    W.score.tan p (f ⊗ₐ g) = W.score.tan p f ⊗ₐ W.score.tan p g

theorem tensorFacts {f : Mor X X'} {g : Mor Y Y'} (hf : W.score.rat f) (hg : W.score.rat g) :
    W.TensorFacts f g := by
  by_cases h : 0 < W.size Y ∧ 0 < W.size X'
  · have r := W.whisker (X := X) (Y := X') Y h.1
    have l := W.whiskerL (X := Y) (Y := Y') X' h.2
    constructor
    · rw [← wr_seq_wl]
      exact W.seq.rat (r.rat hf) (l.rat hg)
    · simpa only [r.height hf, l.height hg, wr_seq_wl] using W.seq.height (r.rat hf) (l.rat hg)
    · intro z
      rw [← wr_seq_wl, W.seq.tr z (r.rat hf) (l.rat hg), r.tr z hf, l.tr z hg, wr_seq_wl]
    · intro p a b
      rw [← wr_seq_wl, W.seq.tan (r.strictAt a) (l.strictAt b), r.tan a, l.tan b, wr_seq_wl]
  · have : Subsingleton (Mor (X ⊗ₒ Y) (X' ⊗ₒ Y')) := by
      constructor
      intro a b
      rw [← sub_eq_zero, ← W.score.rank_eq_zero]
      refine le_antisymm ?_ (W.score.rank_nonneg _)
      rcases not_and_or.mp h with h|h
      · refine (W.rank_le_src _).trans ?_
        rw [W.size_tensor, le_antisymm (le_of_not_gt h) (W.size_nonneg _), mul_zero]
      · refine (W.rank_le_tgt _).trans ?_
        rw [W.size_tensor, le_antisymm (le_of_not_gt h) (W.size_nonneg _), zero_mul]
    constructor
    · rw [Subsingleton.elim (f ⊗ₐ g) 0]
      exact W.score.rat_zero
    · rw [Subsingleton.elim (f ⊗ₐ g) 0, W.score.height_zero]
      exact add_nonneg (mul_nonneg (W.score.height_nonneg hf) (W.size_nonneg _))
        (mul_nonneg (W.score.height_nonneg hg) (W.size_nonneg _))
    · exact fun _ => Subsingleton.elim ..
    · exact fun _ _ _ => Subsingleton.elim ..

theorem depth_tensor (p) {f : Mor X X'} {g : Mor Y Y'} (hf : W.score.rat f) (hg : W.score.rat g) :
    W.score.depth p f + W.score.depth p g ≤ W.score.depth p (f ⊗ₐ g) := by
  by_cases a : W.score.depth p f = ⊥
  · rw [a, EReal.bot_add]; exact bot_le
  by_cases b : W.score.depth p g = ⊥
  · rw [b, EReal.add_bot]; exact bot_le
  exact ((W.tensorPair f g).depth p hf hg a b).symm.le

end Wires

namespace Scores

variable {W} {p : A.Pt}

theorem StrictAt.seq {f : Mor X Y} {g : Mor Y Z}
    (hf : W.score.StrictAt p f) (hg : W.score.StrictAt p g) : W.score.StrictAt p (f ≫ₐ g) :=
  W.seq.strictAt hf hg

theorem StrictAt.tensor {f : Mor X X'} {g : Mor Y Y'}
    (hf : W.score.StrictAt p f) (hg : W.score.StrictAt p g) : W.score.StrictAt p (f ⊗ₐ g) :=
  ⟨(W.tensorFacts hf.rat hg.rat).rat,
    (add_nonneg hf.ok hg.ok).trans (W.depth_tensor p hf.rat hg.rat)⟩

theorem Strict.seq {f : Mor X Y} {g : Mor Y Z}
    (hf : W.score.Strict f) (hg : W.score.Strict g) : W.score.Strict (f ≫ₐ g) :=
  W.seq.strict hf hg

theorem Strict.tensor {f : Mor X X'} {g : Mor Y Y'}
    (hf : W.score.Strict f) (hg : W.score.Strict g) : W.score.Strict (f ⊗ₐ g) :=
  ⟨(W.tensorFacts hf.rat hg.rat).rat,
    fun p => ((hf.strictAt p).tensor (hg.strictAt p)).ok⟩

theorem Clear.seq {f : Mor X Y} {g : Mor Y Z}
    (hf : W.score.Clear f) (hg : W.score.Clear g) : W.score.Clear (f ≫ₐ g) :=
  W.seq.clear hf hg

theorem Clear.tensor {f : Mor X X'} {g : Mor Y Y'}
    (hf : W.score.Clear f) (hg : W.score.Clear g) : W.score.Clear (f ⊗ₐ g) :=
  by
    have h := W.tensorFacts hf.rat hg.rat
    refine ⟨h.rat, le_antisymm ?_ (W.score.height_nonneg h.rat)⟩
    simpa only [hf.ht, hg.ht, zero_mul, add_zero] using h.height
