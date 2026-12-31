module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Mirror
public import OAI.NumberTheory.Langlands.LatticeModifications.TailInvariant
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Album

/-! Exact rectangle invariance under remarking an arch plaque representative. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration
open ArithmeticIntersections Arith EN FieldSetup Compression Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable [HaveTrajectory]

lemma match_of_inFilm {v : Venue l y} {Z} {X Y : v.Pose Z} (e : X.InFilm Y)
    (s : Schedule S.clock) (b : Badge) (hb : b.slot ∈ Z) (m : Micro) (k : m.Leaf)
    (o : Ordered p (y b.slot) (s.side b.col) (s.color b.col)) :
    Match (Y.songs s b hb m k) (X.songs s b hb m k) := by
  -- Same as Vox.vibe_inFilm in ../TailInvariant
  intro r
  refine ⟨(Y.site s b hb).sane_of_ordered o m k r,
    (X.site s b hb).sane_of_ordered o m k r, ?_⟩
  unfold Venue.Pose.songs Venue.Pose.site Scope.Quake.Site.songs
  rw [e.offset]
  exact (e.pair ⟨_,hb⟩).offset (s.side b.col) (X.offset b) _ _ _

variable {K : LabelKit} {R : RateAtlas K} [ShellAPI] [HaveSys]
  {B : Base} {P : PlaceTower} [LengthComplete B.R.G] (f : Festival B P R)
  (hf : ∀ e : (B.prime p).Eval, (f.choir e).Valid)
  {I : Type} {U : UFrame I} {r : Station I l y} {A : Badges}

include hf

lemma rectangle_inFilm (d : I → Badge → ℝ) (i : I)
    (st : (r.s i).Strict p (fun z => (y z).order) A)
    (hd : ∀ b ∈ A, 0 ≤ d i b)
    {X Y : r.poses A i} (e : X.InFilm Y) :
    rectangle f r A d i Y = rectangle f r A d i X := by
  apply batch_congr
  intro j hj
  have h := (Badges.mem_withZoom.mp hj).1
  unfold signal
  split
  · exact chip_eq f hf _ _ (fun _ => match_of_inFilm e _ _ _ _ _ (st _ h)) _ (hd _ h)
  · rfl

lemma rectangle_reframe (d : I → Badge → ℝ) (i : I)
    (st : (r.s i).Strict p (fun z => (y z).order) A)
    (hd : ∀ b ∈ A, 0 ≤ d i b)
    {X Y : r.poses A i} (h : PressureRoots.Reframe X Y) :
    rectangle f r A d i X = rectangle f r A d i Y := by
  symm
  apply rectangle_inFilm f hf d i st hd
  refine ⟨fun i => ⟨fun s => ?_⟩, h.offset⟩
  obtain ⟨j,w,eq⟩ := h.slot i
  exact ⟨(1,j,w), rfl, by rw [eq]; rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
