module
public import OAI.NumberTheory.ShaFiniteness.Jets.Padding

/-!
## Coordinatewise padding

We need partitions on a torus such that most samples (including
repetitions) have a small buffer zone inside their label. Apply the
two-dimensional result `SF.Jets.padding` separately to each circle
coordinate, with exceptional fractions summable over coordinates.

Here labels are chosen on a set of sites `S` with a given address `pos`
into the torus. The result simultaneous for two samples will be used
to partition the source and target indices of an evaluation matrix.
-/

@[expose] public section

noncomputable section
namespace SAV.MX.Loc
open Finset OAI.NumberTheory.RankCircuits.EC Classical

/-- Buffer distance for torus labels. -/
@[money_unfold] def gap (n : ℕ) (ε R : ℝ) := ε * R / (10^8 * (n+1))

private def embed (x : UnitAddCircle) : Grid 0 :=
  ⟨(x, 0), mem_grid.mpr (zero_smul _ _)⟩

private lemma dist_embed (x y : UnitAddCircle) :
    dist (embed x).val (embed y).val = dist x y := by
  change max (dist x y) (dist (0:UnitAddCircle) 0) = _
  simp

variable {ι S : Type*} [Fintype ι] {n : ℕ} {ε R : ℝ}

/-- A buffered label at a single site. -/
def Padded (pos : S → Fin n → UnitAddCircle) (r : ℝ) (label : S → S) (s : S) : Prop :=
  ∀ t, dist (pos s) (pos t) ≤ r → label s = label t

private lemma padding_aux [Nonempty S] (pos : S → Fin n → UnitAddCircle)
    (p : ι → S) (he : 0 < ε) (he' : ε ≤ 1) (hR : 0 < R) (hR' : R ≤ 1) :
    ∃ (label : S → S) (bad : Finset ι),
      (∀ s, dist (pos s) (pos (label s)) ≤ R) ∧
      (#bad : ℝ) ≤ ε / 8 * Fintype.card ι ∧
      ∀ i ∉ bad, Padded pos (gap n ε R) label (p i) := by
  let δ : ℝ := ε / (8 * (n+1))
  choose code B hnear hcard hbuf using fun k : Fin n =>
    OAI.NumberTheory.ShaFiniteness.Jets.padding (ε := δ) (R := R / 2) (fun i => embed (pos (p i) k))
      (by money) (by money) (by money) (by money)
  let addr s k := code k (embed (pos s k))
  let label s := Function.invFun addr (addr s)
  refine ⟨label, univ.biUnion B, ?_, ?_, ?_⟩
  · intro s
    rw [dist_pi_le_iff hR.le]
    intro k
    rw [← dist_embed]
    have heq : addr (label s) = addr s := Function.invFun_eq (by exact ⟨s,rfl⟩)
    have hn a : dist (embed (pos a k)).val (addr a k).val ≤ R / 2 := hnear ..
    have h := hn (label s)
    rw [heq] at h
    exact (dist_triangle_right ..).trans (by linarith [hn s])
  · calc
      _ ≤ ∑ k, (#(B k) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ _ := (sum_le_sum fun k _ => hcard k).trans (by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        money only [he])
  · intro i hi t hd
    apply congrArg (Function.invFun addr)
    funext k
    have hi' : i ∉ B k := fun h => hi (mem_biUnion.mpr ⟨k, mem_univ _, h⟩)
    apply hbuf k i hi'
    rw [dist_embed]
    exact (dist_le_pi_dist ..).trans (hd.trans (by money only [he,hR]))

/-- Choose labels padded for both a source and target sample. -/
lemma padding [Nonempty S] (pos : S → Fin n → UnitAddCircle)
    (src dst : ι → S) (he : 0 < ε) (he' : ε ≤ 1) (hR : 0 < R) :
    ∃ (label : S → S) (bad : Finset ι),
      (∀ s, dist (pos s) (pos (label s)) ≤ R) ∧
      (#bad : ℝ) ≤ ε / 4 * Fintype.card ι ∧
      (∀ i ∉ bad, Padded pos (gap n ε R) label (src i)) ∧
      (∀ i ∉ bad, Padded pos (gap n ε R) label (dst i)) := by
  rcases le_total 1 R with h|h
  · refine ⟨fun _ => Classical.ofNonempty, ∅, ?_, ?_, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    · intro s
      apply (dist_pi_le_iff hR.le).mpr
      intro k
      rw [← dist_embed, dist_eq_norm]
      exact (Pt.norm_le _).trans (by linarith)
    · rw [card_empty, Nat.cast_zero]; positivity
  obtain ⟨label, b, hnear, hc, hp⟩ := padding_aux pos (Sum.elim src dst) he he' hR h
  refine ⟨label, b.image (Sum.elim id id), hnear, ?_, fun i hi => hp (Sum.inl i) ?_,
    fun i hi => hp (Sum.inr i) ?_⟩
  · rw [Fintype.card_sum] at hc
    exact (Nat.cast_le.mpr card_image_le).trans (by push_cast at hc; linarith)
  · exact fun hb => hi (mem_image.mpr ⟨Sum.inl i, hb, rfl⟩)
  · exact fun hb => hi (mem_image.mpr ⟨Sum.inr i, hb, rfl⟩)

end SAV.MX.Loc
