module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Spring.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Strand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Gauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound

section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt

open AG Space Wall Brackish _root_.CategoryTheory

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {d : ℕ}

open Brooke

variable {P : Layer S} [NeZero P.level]
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  [AngleLaw R] [FlatAPI R.k] [ChartDimAPI R.k] [Brooke.Sound R] [Brooke.Gauge R] [ECyAPI R.k]

noncomputable section
@[expose] public section

def spark (O : Layer S) : Op (origin S O.level) :=
  (tick R).base (origin_pb S O.level)

def cog (O P : Layer S) [NeZero O.level] [NeZero P.level]
    (h : Strand S P.level ⟶ Strand S O.level) : Op h :=
  (S.strand O.level).divide rfl (S.strand P.level)

end
end

-- We synchronize the two composites through the origin by strong orientation.
set_option linter.unusedSectionVars false

private lemma strong (O : Layer S) [NeZero O.level] :
    (S.strand O.level).Strong (-1 + (-S.overhead O.level - S.dim)) := by
  have meadow := (AngleLaw.meadow (R := R)).meadow Unit
  have flat := FlatAPI.strong (FlatBasic.smooth_iso R.lineMeadow.hom)
  have line : R.lineOp.Strong (-1) := by
    unfold Ground.lineOp Ground.chartOp
    simpa only [Fintype.card_unit,Nat.cast_one,Nat.cast_zero,neg_zero,add_zero] using
      meadow.thenAs flat (Subsingleton.elim _ (toPt _))
  exact line.thenAs ((S.atlas_strong _).base _) _

-- Cf. Brooke.Strand.strand_tick, at op level.
private lemma turn (O : Layer S) [NeZero O.level] :
    Wall.Sound (S.strand O.level) (S.atlasOp O.level) (spark O) := by
  have := (Bay.strand S O.level).good
  have := (Bay.line (R := R)).good
  have := (Bay.raw S O.level).good
  refine ⟨.of_good _, .of_good _, ?_⟩
  have r : Rect (toPt (S.atlas O.level)) (𝟙 _) := .id_vert _
  have h := boxOp_left (prod.isPullback ..) r (lineOp R) (S.atlasOp O.level)
    (.of_good _) (.of_good _) (tick R) (.of_good _) (origin_pb S O.level).w rfl
  refine h.symm.trans ?_
  erw [Brooke.Gauge.cancel,boxOp, show (S.atlasOp O.level).base r.flip = _ from Op.base_id _]
  exact Op.unit_thenAs _ (.of_good _)

variable (O P) (h : Strand S P.level ⟶ Strand S O.level)

public lemma cog_sound :
    Wall.Sound (S.strand O.level) (S.strand P.level) (cog O P h) :=
  .divide _ (strong O) (strong P)

public lemma cog_degree :
    (cog O P h).HasDegree (S.overhead O.level - S.overhead P.level) := by
  convert (cog_sound O P h).degree (strong O) (strong P) using 1
  omega

public lemma meshed (le : (O.level : ℕ∞) ≤ P.level)
    (e : origin S P.level ≫ h = S.forget le ≫ origin S O.level) :
    (cog O P h).thenAs (spark P) e =
      (spark O).thenAs (S.forgetOp le) rfl :=
  ((cog_sound O P h).trans (turn P) e).unique (strong O)
    ((turn O).trans (S.sound_forget _) rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt
