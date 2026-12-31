module

public import OAI.NumberTheory.Langlands.VolPeak
public import OAI.NumberTheory.Langlands.AG.WP.Arrow.ArrowIso

/-!
# Comparison to WP-vector completion

`ResolutionAPI` asserts pushforward identity via the birational contraction
from WP-over-Dir to WP-vector. This gives the peak mass formula directly for
WP-vector as well.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.RA

open Limits
variable {C : Type 1} [Category.{1} C] [HasPullbacks C] [BM C] [Biv C]
    {X Y Z : C} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}

lemma integral_post (α : Op h) (hf : BProper f) (hg : BProper g)
    (e : g ≫ f = h) (a : RA Y) :
    integral (α.post g e) a = integral α (pull g a) := by
  induction a using induction with
  | of' => simp [α.integral_post hf hg]
  | add _ _ i j => simp [i,j]
  | smul _ _ i => simp [i]

end OAI.NumberTheory.Langlands.AG.RA

namespace OAI.NumberTheory.Langlands.LatticeModifications.DirSpace
open AG Vol

variable {k : Type} [Field k] {X : Space k} {ι : Type} (w : WP.Weights ι) (E : ι → QC X)

lemma proj_over (i : ι) : proj E i ≫ Grass.π (E i) 1 = π E :=
  Space.wide.proj_over ..

def twist (i : ι) :
    (QC.pull (π E)).obj (E i) ≅ (QC.pull (proj E i)).obj
      ((QC.pull (Grass.π (E i) 1)).obj (E i)) :=
  eqToIso (congrArg (fun f => (QC.pull f).obj (E i)) (proj_over E i).symm)

def q (i : ι) : (QC.pull (π E)).obj (E i) ⟶ flares E i :=
  (twist E i).hom ≫ (QC.pull (proj E i)).map (Grass.q (E i) 1)

lemma surjective_q (i : ι) : QC.Surjective (q E i) :=
  (QC.Surjective.of_isIso (twist E i).hom).comp
    ((Grass.surjective_q (E i) 1).pull (proj E i))

def resolution : WP.Arrow (π E) (flares E) E :=
  WP.Arrow.linear (surjective_q E)

variable [Fintype ι]

abbrev contract : peak w E ⟶ WP.space w E := (resolution E).map w

lemma contract_over : contract w E ≫ WP.π w E = peakProj w E := rfl

variable [ChowBM k] [Biv (Space k)] [Orientation k]

lemma contract_xi [ChernAPI k] (h : ℝ) :
    RA.pull (contract w E) (WP.xi w E h) = WP.xi w (flares E) h := by
  rw [WP.xi, map_smul, RA.pull_of, ← c1_pull, WP.xi]
  congr 2
  exact c1_iso ((resolution E).lineIso w)


variable (k) in
class ResolutionAPI : Prop where
  contract_bproper {X : Space k} {ι : Type} [Fintype ι]
      (w : WP.Weights ι) {E : ι → QC X} (h : ∀ i, (E i).IsBundle) :
    BProper (contract w E)
  contract_post {X : Space k} {ι : Type} [Fintype ι]
      (w : WP.Weights ι) {E : ι → QC X} {n : ι → ℕ}
      (h : ∀ i, (E i).HasRank (n i)) (hn : ∀ i, 0 < n i) :
    (flatOp (peakProj w E)).post (contract w E) (contract_over w E) = flatOp (WP.π w E)

export ResolutionAPI (contract_bproper contract_post)

variable {E} {n : ι → ℕ} [ChernAPI k] [ResolutionAPI k]

theorem cap_eq_peakMass [WP.WPFlatAPI k]
    (hE : ∀ i, (E i).HasRank (n i)) (hn : ∀ i, 0 < n i)
    (d : ℕ) (H : RA X) (h j : ℝ) :
    RA.integral (flatOp (WP.π w E)) (dp (d + ∑ i, n i)
      (RA.pull (WP.π w E) H + j • WP.xi w E h)) = peakMass w E n d H h j := by
  have hb := fun i => (hE i).isBundle
  rw [← contract_post w hE hn,
    RA.integral_post _ (WP.bproper w hb) (contract_bproper w hb),
    map_dp, map_add, map_smul, contract_xi, ← RA.pull_comp, contract_over]
  rfl

theorem vector_cap [WP.WPChowAPI k] [FlatBasic k] [ProjChowAPI k]
    (hE : ∀ i, (E i).HasRank (n i)) (hn : ∀ i, 0 < n i)
    {h : ℝ} (hh : 0 < h) (d : ℕ) (H : RA X) {j : ℝ} (hj : 0 ≤ j) :
    RA.integral (flatOp (WP.π w E)) (dp (d + ∑ i, n i)
      (RA.pull (WP.π w E) H + j • WP.xi w E h)) =
        seriesCap (∑ i, n i) d H (widthSeries n (w.speed h) (s E)) j := by
  rw [cap_eq_peakMass w hE hn, peakMass_eq w hE hn hh _ _ hj]

end OAI.NumberTheory.Langlands.LatticeModifications.DirSpace
