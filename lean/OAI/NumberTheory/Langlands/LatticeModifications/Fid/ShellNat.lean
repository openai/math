module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fid.Shell

/-!
# Successive placement
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fid

open scoped Ac


variable {H : Heart} {X Y : ℕ → H.C}

open Filter Topology bip

variable (f : ∀ n, IsoA (Y n) (bip (X n) (Y (n+1))))

private def down : ∀ n, Mor (Y 0) (Y n)
  | 0 => aid _
  | n+1 => down n ≫ₐ (f n).hom ≫ₐ snd

private def up : ∀ n, Mor (Y n) (Y 0)
  | 0 => aid _
  | n+1 => inr ≫ₐ (f n).inv ≫ₐ up n

@[simp] private lemma upDown (n : ℕ) : up f n ≫ₐ down f n = aid _ := by
  induction n with
  | zero => simp [up,down]
  | succ n ih =>
    rw [up,down,Mor.seq_assoc,Mor.seq_assoc,← Mor.seq_assoc (up ..),ih]
    simp

private def germ (n : ℕ) : Mor (X n) (Y 0) :=
  inl ≫ₐ (f n).inv ≫ₐ up f n

private def leaf (n : ℕ) : Mor (Y 0) (X n) :=
  down f n ≫ₐ (f n).hom ≫ₐ fst

private lemma skip {i j : ℕ} (h : i < j) : germ f i ≫ₐ down f j = 0 := by
  induction j,h using Nat.le_induction with
  | base =>
    rw [germ,down,Mor.seq_assoc,Mor.seq_assoc,← Mor.seq_assoc (up ..),upDown]
    simp
  | succ j hj ih =>
    rw [down,← Mor.seq_assoc,ih]
    simp

private lemma unskip {i j : ℕ} (h : i < j) : up f j ≫ₐ leaf f i = 0 := by
  induction j,h using Nat.le_induction with
  | base =>
    rw [leaf,up,Mor.seq_assoc,Mor.seq_assoc,← Mor.seq_assoc (up ..),upDown]
    simp
  | succ j hj ih =>
    rw [up]
    simp [ih]

private lemma telescope (n : ℕ) :
    (∑ i ∈ Finset.range n, leaf f i ≫ₐ germ f i) = aid _ - down f n ≫ₐ up f n := by
  induction n with
  | zero => simp [down,up]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,eq_sub_iff_add_eq,add_assoc,sub_add_eq_add_sub,add_sub_assoc]
    apply add_eq_left.mpr
    apply sub_eq_zero.mpr
    rw [down,up,leaf,germ]
    have h := congrArg (fun p => down f n ≫ₐ (f n).hom ≫ₐ p ≫ₐ (f n).inv ≫ₐ up f n)
      (bip.total (X n) (Y (n+1)))
    simpa [Mor.add_seq,Mor.seq_add,-bip.total] using h

variable [LengthComplete H.C]

private lemma yield (summ : Summable (fun n => len _ (X n)))
    (h : Tendsto (fun n => len _ (Y n)) atTop (𝓝 0))
    (f : ∀ n, IsoA (Y n) (bip (X n) (Y (n+1)))) :
    Nonempty (Shell X (Y 0)) := by
  exact ⟨{
    germ := germ f
    leaf := leaf f
    diag i := by
      rw [germ,leaf,Mor.seq_assoc,Mor.seq_assoc,← Mor.seq_assoc (up ..),upDown]
      simp
    off := by
      intro i j e
      rcases lt_or_gt_of_ne e with m|m
      · rw [leaf,← Mor.seq_assoc,skip f m]
        simp
      simp [germ,unskip f m]
    sum := by
      rw [Summable.hasSum_iff_tendsto_nat]
      · simp_rw [telescope]
        simpa only [sub_zero] using
          (squeeze_zero_norm (fun n => bound (down f n) (up f n)) h).const_sub (aid (Y 0))
      exact summ.of_norm_bounded (fun n => bound ..)
  }⟩

lemma around_nat (rich : Rich H) (summ : Summable (fun n => len _ (X n))) :
    Around X := by
  choose Y y using fun n : ℕ => rich.attains (∑' i, len _ (X (i+n)))
    (tsum_nonneg fun i => (len _).nonneg _)
  refine ⟨Y 0,y 0,yield (Y := Y) summ ?_ ?_⟩
  · simp_rw [y]
    exact tendsto_sum_nat_add (fun n => len _ (X n))
  intro n
  exact (rich.iso (by
    rw [Length.bip,y,y,((summable_nat_add_iff n).mpr summ).tsum_eq_zero_add]
    simp [add_assoc,add_comm 1 n])).some

end OAI.NumberTheory.Langlands.LatticeModifications.Fid
