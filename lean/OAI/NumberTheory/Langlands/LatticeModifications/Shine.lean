module

public import OAI.NumberTheory.Langlands.LatticeModifications.BSCourt
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.Grass.API

import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Palace
import OAI.NumberTheory.Langlands.AG.Ample

/-!
# Some integral combination is ample
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG _root_.CategoryTheory

variable {k : Type} [CommRing k]
open Space QC

variable {X : Space k} {ι : Type*} [Fintype ι]

private lemma PicGenerated.clear' {L : ι → Line X} {x} (h : PicGenerated L x) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ r : ι → ℤ, n • x = ∑ i, r i • (L i).cls := by
  induction h with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | line i =>
    classical
    refine ⟨1, one_ne_zero, Pi.single i 1, ?_⟩
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ h
      rw [Pi.single_eq_of_ne h, zero_smul]
    · simp
  | add _ _ ix iy =>
    obtain ⟨n, hn, r, hr⟩ := ix
    obtain ⟨m, hm, s, hs⟩ := iy
    refine ⟨m*n, mul_ne_zero hm hn, fun i => m * r i + n * s i, ?_⟩
    rw [smul_add, mul_smul, hr, mul_comm m, mul_smul, hs]
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  | root n hn _ ih =>
    obtain ⟨m, hm, r, hr⟩ := ih
    exact ⟨m * n, mul_ne_zero hm hn, r, by rw [mul_smul, hr]⟩

lemma PicGenerated.clear {L : ι → Line X} {x} (h : PicGenerated L x) :
    ∃ n : ℤ, 0 < n ∧ ∃ r : ι → ℤ, n • x = ∑ i, r i • (L i).cls := by
  obtain ⟨n, hn, r, hr⟩ := h.clear'
  rcases lt_or_gt_of_ne hn with hn|hn
  · exact ⟨-n, neg_pos.mpr hn, -r, by rw [neg_smul, hr]; simp⟩
  · exact ⟨n, hn, r, hr⟩

variable [Grass.API] [AmpleAPI] {d : ℕ}

lemma Palace.ample {S} (h : Palace X d S)
    (zero : 0 ∈ S) (merge : ∀ {x y}, x ∈ S → y ∈ S → ∀ n : ℤ, x + n • y ∈ S) :
    ∃ L : Line X, Ample L ∧ L.cls ∈ S := by
  induction h with
  | start =>
    exact ⟨.one _, AmpleAPI.is_affine_ample ⟨_, ⟨(ptIso k).symm⟩⟩ _, zero⟩
  | iso e _ ih =>
    obtain ⟨L, h, mem⟩ := ih (by simpa) (by
      intro x y hx hy n
      simp only [Set.mem_preimage, map_add, map_zsmul]
      exact merge hx hy n)
    exact ⟨L.pull e.hom, h.pull_affine (Affine.of_isIso _), mem⟩
  | step M rk _ t hl ih =>
    obtain ⟨L, h, mem⟩ := ih (by simpa) (by
      intro x y hx hy n
      simp only [Set.mem_preimage, map_add, map_zsmul]
      exact merge hx hy n)
    have fin : M.IsFinite := fun _ x => (rk.isBundle x).finite
    obtain ⟨n, hn⟩ := (((ProjB.relAmple_O1 fin).mul_pull t.rep).eventually_ample h).exists
    refine ⟨_, hn, ?_⟩
    rw [Line.cls_mul, Line.cls_mul, Line.cls_pow, ← Pic.pull_cls, Pic.cls_rep]
    exact merge hl mem n

lemma Palace.shine {L : ι → Line X} (h : Palace X d (picSpan L)) :
    ∃ A : Line X, Ample A ∧ ∃ r : ι → ℤ, A.cls = ∑ i, r i • (L i).cls := by
  obtain ⟨A, ample, gen⟩ := h.ample PicGenerated.zero
    (fun hx hy n => PicGenerated.add hx (PicGenerated.zsmul hy n))
  obtain ⟨n, hn, r, hr⟩ := PicGenerated.clear gen
  exact ⟨A.pow n, ample.pow hn, r, (Line.cls_pow ..).trans hr⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile
open AG Rialto

lemma cast_ample [CourtAPI] [Grass.API] [AmpleAPI] {n : ℕ} {E : Type} (P : Profile n E)
    (a : Mosaic P.word) (k : Type) [CommRing k] :
    ∃ L : QC.Line (P.castSpace a k), Ample L ∧
      ∃ r : P.Panel → ℤ, L.cls = ∑ i, r i • (P.castLine a k i).cls :=
  (CourtAPI.cast P a k).shine

end OAI.NumberTheory.Langlands.LatticeModifications.Profile
