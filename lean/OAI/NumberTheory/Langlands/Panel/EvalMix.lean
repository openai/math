module

public import OAI.NumberTheory.Langlands.MixedCut
public import OAI.NumberTheory.Langlands.EvalDefs
public import OAI.NumberTheory.Langlands.Panel.PanelSplit
public import OAI.NumberTheory.Langlands.Score2.Thin
import OAI.NumberTheory.Langlands.EvalBasic
import OAI.NumberTheory.Langlands.MixOps
import OAI.NumberTheory.Langlands.Split.SplitLength
import OAI.NumberTheory.Langlands.Book.Book
import OAI.NumberTheory.Langlands.RelA.Rank
import OAI.NumberTheory.Langlands.RankHomGrid

/-!
# Mixed scores for panels

On any splitting, mix scores blockwise after applying J.
This file records the fundamental d² and pairing identities, mean zero,
variance and thinness estimates.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Panel

open MeasureTheory
open scoped Ac

variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D] [LengthComplete D]
variable {Ω ι : Type} (P : Panel Ω C D) {X : C}

section Assemble

variable (S : Split X ι)

private def iso (i : ι) : IsoA ((P.J.splitMap S).block i).obj (P.J (S.block i).obj) :=
  (Sb.incl_monic _).iso (P.exactJ.map_monic (S.block i).incl_monic) (by
    rw [Sb.range_incl, ← P.exactJ.sub_block]; rfl)

private def isoHom (i : ι) : RankHom (Sb (P.J (S.block i).obj))
    (Sb ((P.J.splitMap S).block i).obj) :=
  (P.iso S i).inv.asRel.exactHom (RelA.defect_isIso _ (P.iso S i).inv_isIso)

private theorem loc_book [BookAPI] (i : ι) (x : BookPoint Ω) :
    (P.J.splitMap S).loc i (P.book X x) =
      (P.isoHom S i).mapScore2 (P.book (S.block i).obj x) := by
  have h : (P.iso S i).hom ≫ₐ P.J.map (S.block i).incl = ((P.J.splitMap S).block i).incl := by
    simp [iso]
  ext t
  rw [Split.ge_loc, ge_book, ← h, Mor.seq_pull,
    P.pull_slice_monic (Sb.incl_monic _)]
  simp [isoHom, ge_book]
  constructor
  · exact fun hx => ⟨_, hx, by simp⟩
  · rintro ⟨y,hy,rfl⟩
    simpa

variable [Finite ι]
private abbrev Parts := ∀ i, Score2 (Sb (P.J (S.block i).obj))

private def assemble (f : P.Parts S) : Score2 (Sb (P.J X)) :=
  (P.J.splitMap S).joinScore fun i => (P.isoHom S i).mapScore2 (f i)

private theorem add (f g : P.Parts S) :
    coneAdd (P.assemble S f) (P.assemble S g) =
    P.assemble S (fun i => coneAdd (f i) (g i)) := by
  simp_rw [Score2.coneAdd_eq, assemble, ← Split.joinScore_add]
  congr; ext; simp

private theorem scale (a : ℝ) (f : P.Parts S) :
    dilate a (P.assemble S f) = P.assemble S (fun i => dilate a (f i)) := by
  simp_rw [Score2.dilate_eq, assemble, ← Split.joinScore_scale]
  congr; ext; simp

private theorem zero : P.assemble S (fun _ => 0) = 0 := by
  simpa using (P.scale S 0 (fun _ => 0)).symm

private theorem cap (a : ℝ) (f : P.Parts S) :
    (P.assemble S f).cap a = P.assemble S (fun i => (f i).cap a) := by
  apply Score2.ext
  funext t
  simp only [assemble, Score2.ge_cap, Split.ge_joinScore,
    RankHom.toScore_mapScore2, RankHom.ge_mapScore]
  split_ifs <;> simp
  exacts [(Split.join_top _).symm, (Split.join_bot _).symm]

end Assemble

section
variable (S : Split X ι) [Fintype ι] (f g : P.Parts S)

private theorem pair :
    pairing (P.assemble S f) (P.assemble S g) = ∑ i, pairing (f i) (g i) := by
  simp [Score2.pairing_eq, assemble, Split.pair_joinScore, isoHom]

private theorem dist_sq :
    dist (P.assemble S f) (P.assemble S g) ^ 2 = ∑ i, dist (f i) (g i) ^ 2 := by
  rw [assemble, assemble, Split.dist_sq_joinScore]
  simp [Score2.dist_eq, isoHom]

private theorem law :
    (P.assemble S f).law = ∑ i, (f i).law := by
  simp [assemble, Split.law_joinScore, isoHom]

end

variable [BookAPI]

section
variable [Finite ι] (S : Split X ι)

omit [BookAPI] in
private theorem mixedCut_iSup (x : ι → BookPoint Ω) (t) :
    P.mixedCut S x t = ⨆ i, P.J.sub (S.block i) ⊓ P.slice X (x i) t := by
  simp_rw [P.exactJ.sub_block, inf_comm _ (P.slice ..)]
  unfold mixedCut
  apply le_antisymm
  · exact (Split.mix_le_iff _ _).mpr (fun i => le_iSup (f := fun i => P.slice X (x i) t ⊓ _) i)
  · exact iSup_le fun i => Split.le_mix _ (fun i => P.slice X (x i) t) i

public theorem mixLaw_iSup (x : ι → BookPoint Ω) :
    ∀ t, (P.mix S x).ge t = ⨆ i, P.J.sub (S.block i) ⊓ P.slice X (x i) t := by
  let h (f : Score2 (Sb (P.J X))) := ∀ t, f.ge t =
    ⨆ i, P.J.sub (S.block i) ⊓ P.slice X (x i) t
  apply Classical.epsilon_spec (p := h)
  exact ⟨(P.J.splitMap S).mixScore (fun i => P.book X (x i)), fun t => by
    simp only [Split.ge_mixScore, P.ge_book]; exact P.mixedCut_iSup S x t⟩

public theorem mixLaw_cut (x : ι → BookPoint Ω) (t) :
    (P.mix S x).ge t = P.mixedCut S x t := by
  rw [mixLaw_iSup, mixedCut_iSup]

public theorem mixLaw_const (x : BookPoint Ω) :
    P.mix S (fun _ => x) = P.book X x := by
  ext
  rw [mixLaw_cut, mixedCut_const, ge_book]

public theorem mixLaw_map {κ : Type} [Finite κ] (f : ι → κ) (x : κ → BookPoint Ω) :
    P.mix (S.map f) x = P.mix S (x ∘ f) := by
  ext
  rw [mixLaw_cut, mixLaw_cut, mixedCut_map]

private theorem mix_eq (x : ι → BookPoint Ω) :
    P.mix S x = P.assemble S (fun i => P.book (S.block i).obj (x i)) := by
  calc
    _ = (P.J.splitMap S).mixScore (fun i => P.book X (x i)) := by
      ext
      rw [mixLaw_cut, Split.ge_mixScore]
      simp only [mixedCut, ge_book]
    _ = _ := by
      unfold assemble Split.mixScore
      simp only [P.loc_book]

public theorem mixLaw_zero {x : ι → BookPoint Ω}
    (h : ∀ i, P.book (S.block i).obj (x i) = 0) :
    P.mix S x = 0 := by
  simp only [mix_eq, h, zero]

public theorem mixLaw_dilate {x y : ι → BookPoint Ω} {t : ℝ}
    (h : ∀ i, dilate t (P.book (S.block i).obj (x i)) = P.book (S.block i).obj (y i)) :
    dilate t (P.mix S x) = P.mix S y := by
  simp only [mix_eq, scale, h]

public theorem mixLaw_add {x y z : ι → BookPoint Ω}
    (h : ∀ i, coneAdd (P.book (S.block i).obj (x i)) (P.book (S.block i).obj (y i))
      = P.book (S.block i).obj (z i)) :
    coneAdd (P.mix S x) (P.mix S y) = P.mix S z := by
  simp only [mix_eq, add, h]

end

section
variable [Fintype ι] (S : Split X ι)

public theorem mixLaw_pair (x y : ι → BookPoint Ω) :
    pairing (P.mix S x) (P.mix S y) =
      ∑ i, pairing (P.book (S.block i).obj (x i)) (P.book (S.block i).obj (y i)) := by
  rw [mix_eq, mix_eq, pair]

public theorem mixLaw_dist (x y : ι → BookPoint Ω) :
    dist (P.mix S x) (P.mix S y) ^ 2 =
      ∑ i, dist (P.book (S.block i).obj (x i)) (P.book (S.block i).obj (y i)) ^ 2 := by
  rw [mix_eq, mix_eq, dist_sq]

public theorem mixLaw_dist_add (x y z w : ι → BookPoint Ω) :
    dist (coneAdd (P.mix S x) (P.mix S y)) (coneAdd (P.mix S z) (P.mix S w)) ^ 2 =
      ∑ i, dist (coneAdd (P.book (S.block i).obj (x i)) (P.book (S.block i).obj (y i)))
        (coneAdd (P.book (S.block i).obj (z i)) (P.book (S.block i).obj (w i))) ^ 2 := by
  simp only [mix_eq, add, dist_sq]

public theorem mixLaw_dist_add_left (x y z : ι → BookPoint Ω) :
    dist (coneAdd (P.mix S x) (P.mix S y)) (P.mix S z) ^ 2 =
      ∑ i, dist (coneAdd (P.book (S.block i).obj (x i)) (P.book (S.block i).obj (y i)))
        (P.book (S.block i).obj (z i)) ^ 2 := by
  simp only [mix_eq, add, dist_sq]

private theorem book_mean (x : BookPoint Ω) : (P.book X x).mean = 0 := by
  obtain ⟨_,_,p,a,rfl⟩ := x.exists_page
  simp [Score.mean, P.law_book, integral_smul_measure, Page.gauss]

end

public theorem mixLaw_mean [Finite ι] (S : Split X ι) (x : ι → BookPoint Ω) :
    (P.mix S x).mean = 0 := by
  cases nonempty_fintype ι
  rw [mix_eq, Score.mean, law, integral_finsetSum_measure]
  · exact Finset.sum_eq_zero fun i _ => P.book_mean _
  · exact fun i _ => (P.book (S.block i).obj (x i)).l2.l1

variable {A : ℝ}

omit [BookAPI] in
private theorem block_bound [Finite ι] {S : Split X ι} (hA : 0 ≤ A)
    {f g : P.Parts S}
    (h : ∀ i, dist (f i) (g i) ≤ A * Real.sqrt (len C (S.block i).obj)) :
    dist (P.assemble S f) (P.assemble S g) ≤ A * Real.sqrt (len C X) := by
  cases nonempty_fintype ι
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [dist_sq, mul_pow, Real.sq_sqrt (Length.nonneg ..), S.len_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ dist_nonneg (h i) 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (Length.nonneg ..)]
  exact le_rfl

variable [Finite Ω] [Nonempty Ω]

private theorem norm_book (x : BookPoint Ω) :
    dist (P.book X x) 0 = P.amp x * Real.sqrt (len C X) := by
  have hx := P.amp_nonneg x
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [Book.dist_zero_sq, book_rate, mul_pow, Real.sq_sqrt (Length.nonneg ..), sq_amp]
  ring

omit [BookAPI] in
private theorem cap_book [SplitAPI] (x : BookPoint Ω) {K : ℝ}
    (hx : P.amp x ≤ A) (hK : 0 < K) :
    dist (P.book X x) ((P.book X x).cap K) ≤ (2*A^2/K) * Real.sqrt (len C X) := by
  obtain ⟨_,_,p,a,rfl⟩ := x.exists_page
  let f := P.book X (p.point a)
  have he : f.cap K = (f ⊔ Score2.constant (-K)) ⊓ Score2.constant K := by
    have h : f.toScore.clip (-K) K = (f.toScore ⊔ Score.constant (-K)) ⊓ Score.constant K :=
      Score.clip_eq_swap _ (by linarith)
    exact Score2.ext (congrArg Score.ge h)
  rw [he, mul_comm (2*A^2/K)]
  apply SplitAPI.clip _ _ _ _ (sq_nonneg _) _ hK
  simpa [sq_amp, Page.energy_point] using pow_le_pow_left₀ (P.amp_nonneg _) hx 2

variable [Finite ι] (S : Split X ι)

public theorem mixLaw_norm {x} (hx : P.Calm x A) :
    dist (P.mix S x) 0 ≤ A * Real.sqrt (len C X) := by
  rw [mix_eq, ← zero P S]
  exact block_bound P hx.1 fun i => by rw [norm_book]; gcongr; exact hx.2 i

omit [Finite Ω] [Nonempty Ω] in
public theorem mixLaw_add_bound (ha : 0 ≤ A)
    {x y z : ι → BookPoint Ω}
    (h : ∀ i, dist (coneAdd (P.book (S.block i).obj (x i))
        (P.book (S.block i).obj (y i))) (P.book (S.block i).obj (z i))
      ≤ A * Real.sqrt (len C (S.block i).obj)) :
    dist (coneAdd (P.mix S x) (P.mix S y)) (P.mix S z) ≤ A * Real.sqrt (len C X) := by
  simp only [mix_eq, add]
  exact block_bound P ha h

variable [SplitAPI]

public theorem mixLaw_thin {x} (hx : P.Calm x A) {b : ℝ} (hb : 2 ≤ b)
    (h : Real.sqrt (len C X) ≤ b) :
    (P.mix S x).Thin (b*A) := by
  constructor
  · rw [mul_comm]; exact (P.mixLaw_norm S hx).trans (mul_le_mul_of_nonneg_left h hx.1)
  intro t ht
  change dist _ ((P.mix S x).cap t) ≤ _
  rw [mix_eq, cap]
  calc
    _ ≤ (2*A^2/t)*Real.sqrt (len C X) :=
      block_bound P (by positivity) fun i => cap_book P _ (hx.2 i) ht
    _ ≤ (b*A^2/t)*b := by gcongr
    _ = _ := by ring

public theorem mixLaw_exists_thin (x : ι → BookPoint Ω) :
    ∃ A, (P.mix S x).Thin A := by
  obtain ⟨u,hu⟩ := (Set.finite_range (fun i => P.amp (x i))).bddAbove
  have h : P.Calm x (max 0 u) :=
    ⟨le_max_left .., fun i => (hu (Set.mem_range_self i)).trans (le_max_right ..)⟩
  exact ⟨_, P.mixLaw_thin S h (le_max_left ..) (le_max_right ..)⟩

end OAI.NumberTheory.Langlands.Panel
