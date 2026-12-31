module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Resonance.Stage
import OAI.NumberTheory.Langlands.GradeScore
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Resonance.Stage.Chords
import OAI.NumberTheory.Langlands.MixedCut
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace

/-!
# Audible signal after vertical grading
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Resonance.Stage

set_option autoImplicit false

open Real Meter RankMotion Registers

variable {k : ℕ} {Y : Type}
    {A D : Ac.{0}} [Abel A] [Measured A] [Abel D] [Measured D] [LengthComplete D]

variable {n d : ℕ} {P : Panel (Ω k Y) A D} {obj : A}

private lemma grade {V : BandID n d → Type} [∀ b, Fintype (V b)] [AddCommGroup Y]
    [Panel.BookAPI] (P : Panel (Ω k Y) A D) (c c' : Chart obj V)
    (t : Sigma V → Y → ZMod k) (s : Sigma V → Y)
    {h : ℕ} (g : Grading obj obj (Fin h)) (i : Fin n)
    (hb : ∀ j, g.Blockwise (c (i,j)) (c' (i,j))) :
    (P.exactJ.gradingMap g).rankMono.mapScore2 (row P c t s i) =
      row P c' t s i := by
  unfold row
  induction List.finRange (d+1) with
  | nil =>
    ext r : 2
    rw [route, route, unit, Grading.ge_mapScore2, P.ge_book, P.gr_slice]
  | cons j l ih =>
    rw [route, route, ← ih]
    ext r : 2
    rw [Grading.ge_mapScore2, turn_ge, turn_ge, Grading.ge_mapScore2, jaw, jaw,
      P.splitGate_grSub (hb j)]

variable {B ρ ε : ℝ} [NeZero k] [Finite Y]
    [Panel.SplitAPI] (H : Stage n d B ρ ε P obj)

include H

private lemma perturb (e f : Fin (d+1) → IsoA (P.J obj) (P.J obj))
    (h : ∀ j, (len D).rk ((e j).hom - (f j).hom) ≤ ε) :
    dist (route e (unit P obj) (List.finRange _))
      (route f (unit P obj) (List.finRange _)) ≤ 3 * ρ :=
  route_close e f _ _ _ h H.eps.le H.cutoff.le (cap_range _ H.cutoff.le) H.unit_cap
    (by simpa using H.rank)

variable [Panel.BookAPI] {V : BandID n d → Type} [∀ b, Fintype (V b)] [AddCommGroup Y]
    {c : Chart obj V} {t : Sigma V → Y → ZMod k} {s : Sigma V → Y}

lemma low {run} (vert : Vertical ε c run) (i : Fin n)
    (aud : ∀ r, run i r → Audible t ε s r) :
    diag (row P c t s) (unit P obj) (joint P obj) i ≤ 1/32 := by
  obtain ⟨h,g,c',L,_,S,f,block,align,rows,refines⟩ := vert i
  let G := P.exactJ.gradingMap g
  refine finish _ H.row_norm G.rankMono.mapScore2 ?_ ?_ _ _ _ ?_ ?_
  · intro x y
    rw [Score2.pairing_eq, Score2.pairing_eq]
    simpa only [G.rankMono_scale, one_mul, RankMono.toScore_mapScore2] using G.rankMono.pair_le x.l2 y.l2
  · intro x
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← pairing_self, ← pairing_self,
      Score2.pairing_eq, Score2.pairing_eq]
    simpa only [G.rankMono_scale, one_mul, RankMono.toScore_mapScore2] using G.rankMono.pair_self x
  · intro i' hi
    rw [grade P c c' t s g i' (fun j => block (i',j) hi.le), dist_comm]
    refine le_trans (H.perturb _ _ ?_) (by linarith [H.pos,H.tol])
    exact fun j => P.rk_splitGate_aligns (align (i',j) hi) _
  · rw [grade P c c' t s g i (fun j => block (i,j) le_rfl)]
    let a (j : Fin (d+1)) (l : L) :=
      amount (t (site (f l) j)) (s (site (f l) j))
    have fuse := H.chord S a (fun l => aud _ (rows l))
    calc
      _ ≤ 3 * ρ + ρ := by
        refine (dist_triangle ..).trans (add_le_add ?_ fuse)
        refine (Meter.dist_add ..).trans ?_
        rw [dist_self, add_zero, dist_comm]
        apply H.perturb
        exact fun j => P.rk_splitGate_refines (refines j)
          (fun v => move t s ⟨(i,j), v⟩)
      _ ≤ _ := by linarith [H.tol]

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Resonance.Stage
