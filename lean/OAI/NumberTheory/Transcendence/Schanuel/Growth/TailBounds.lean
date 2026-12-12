module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.ScaledTails
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Contractions
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Recurrence

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth
open CAT
open scoped unitInterval

open Filter
open scoped Alphabet

variable {ι : Type*} {B : ScaledFamily ι} [∀ i, (B.arena i).Buffered] {X Y Q K : ι → Type}
    [StateSpace.Facts]
    [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
    [∀ i, AddCommGroup (Q i)] [∀ i, Alphabet (Q i)]
    [∀ i, AddCommGroup (K i)] [∀ i, Alphabet (K i)]
    {x y z w : LimitState B X}

def LimitState.UniformTail (x y : LimitState B X) : Prop :=
  x.rep.UniformTail y.rep

lemma StateFamily.Represents.finance_iff {a b : StateFamily B X} (ha : a.Represents x) (hb : b.Represents y) :
    UniformTail a b ↔ x.UniformTail y := by
  have h : a.UniformTail x.rep := finance_of_sq_zero (by rw [ha.sq_eq x.represents, LimitState.sq_self])
  have g : b.UniformTail y.rep := finance_of_sq_zero (by rw [hb.sq_eq y.represents, LimitState.sq_self])
  unfold LimitState.UniformTail
  exact ⟨fun f => h.symm.trans (f.trans g), fun f => h.trans (f.trans g.symm)⟩

namespace LimitState

@[refl, simp] lemma UniformTail.refl (x : LimitState B X) : UniformTail x x := StateFamily.UniformTail.refl _

@[symm] lemma UniformTail.symm (h : UniformTail x y) : UniformTail y x :=
  StateFamily.UniformTail.symm h

@[trans] lemma UniformTail.trans (h : UniformTail x y) (g : UniformTail y z) : UniformTail x z :=
  StateFamily.UniformTail.trans h g

lemma UniformTail.rep (h : UniformTail x y) : x.rep.UniformTail y.rep := h

lemma UniformTail.sq_finite (h : UniformTail x y) :
    ∃ C : ℝ, sq x y ≤ algebraMap ℝ _ C :=
  h.rep.sq_finite

lemma finance_of_sq_zero (h : sq x y = 0) : UniformTail x y :=
  StateFamily.finance_of_sq_zero h

lemma finance_of_approx (h : ∀ ε > (0 : ℝ), ∃ z w : LimitState B X,
    UniformTail z w ∧ sq z x ≤ algebraMap ℝ _ ε ∧ sq w y ≤ algebraMap ℝ _ ε) :
    UniformTail x y := by
  refine StateFamily.finance_of_approx fun ε hε => ?_
  obtain ⟨z,w,h'⟩ := h ε hε
  exact ⟨z.rep, w.rep, h'⟩

lemma finance_of_sqLim {a b : ℕ → LimitState B X} (ha : SqLim a x) (hb : SqLim b y)
    (h : ∀ n, UniformTail (a n) (b n)) : UniformTail x y := by
  refine finance_of_approx fun ε hε => ?_
  obtain ⟨n,hn⟩ := ((ha ε hε).and (hb ε hε)).exists
  exact ⟨_, _, h n, hn⟩

@[simp] lemma finance_pack_iff (x y : LimitState B X) (z w : LimitState B Y) :
    UniformTail (pack x z) (pack y w) ↔ UniformTail x y ∧ UniformTail z w :=
  ((x.represents.pack z.represents).finance_iff (y.represents.pack w.represents)).symm.trans
    (StateFamily.finance_pack_iff ..)

lemma UniformTail.pack (h : UniformTail x y) {z w : LimitState B Y} (g : UniformTail z w) :
    UniformTail (pack x z) (pack y w) :=
  (finance_pack_iff ..).mpr ⟨h,g⟩

@[simp] lemma finance_shift_iff (x y : LimitState B X) (s : ℝ) :
    UniformTail (shift x s) (shift y s) ↔ UniformTail x y :=
  ((x.represents.shift s).finance_iff (y.represents.shift s)).symm.trans
    (StateFamily.finance_shift_iff ..)

lemma UniformTail.shift (h : UniformTail x y) (s : ℝ) :
    UniformTail (shift x s) (shift y s) :=
  (finance_shift_iff ..).mpr h

lemma UniformTail.geo (h : UniformTail x z) (g : UniformTail y w) (t : I) :
    UniformTail (geo x y t) (geo z w t) :=
  ((x.represents.geo y.represents t).finance_iff (z.represents.geo w.represents t)).mp (h.rep.geo g.rep t)

lemma UniformTail.relabel (h : UniformTail x y) {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) :
    UniformTail (relabel e x) (relabel e y) :=
  (StateFamily.finance_of_sq_zero (x.represents.close_run he (LimitState.relabel e x).represents)).symm.trans
    ((h.rep.run e).trans
      (StateFamily.finance_of_sq_zero (y.represents.close_run he (LimitState.relabel e y).represents)))

lemma finance_relabel_iff {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) :
    UniformTail (relabel e x) (relabel e y) ↔ UniformTail x y := by
  refine ⟨fun h => ?_, fun h => h.relabel he⟩
  simpa only [relabel_symm_cancel he] using h.relabel he.symm

lemma UniformTail.gradeQuotient (h : UniformTail x y) {e : ∀ i, X i ≃ Q i × K i} (he : Tile e) :
    UniformTail (gradeQuotient e x) (gradeQuotient e y) :=
  ((x.represents.gradeQuotient he).finance_iff (y.represents.gradeQuotient he)).mp
    (h.rep.grade x.live_rep y.live_rep he).1

lemma UniformTail.gradeKernel (h : UniformTail x y) {e : ∀ i, X i ≃ Q i × K i} (he : Tile e) :
    UniformTail (gradeKernel e x) (gradeKernel e y) :=
  ((x.represents.gradeKernel he).finance_iff (y.represents.gradeKernel he)).mp
    (h.rep.grade x.live_rep y.live_rep he).2

variable {f : ∀ i, X i → Y i}

lemma UniformTail.graphQuotient (h : UniformTail x y) {z w : LimitState B Y} (g : UniformTail z w) (hf : B.QuasiAdditive f) :
    UniformTail (graphQuotient f x z) (graphQuotient f y w) := by
  rw [graphQuotient_def, graphQuotient_def]
  exact ((h.pack g).relabel hf.mix).gradeQuotient Tile.refl

lemma UniformTail.graphKernel (h : UniformTail x y) {z w : LimitState B Y} (g : UniformTail z w) (hf : B.QuasiAdditive f) :
    UniformTail (graphKernel f x z) (graphKernel f y w) := by
  rw [graphKernel_def, graphKernel_def]
  exact ((h.pack g).relabel hf.mix).gradeKernel Tile.refl

lemma UniformTail.forward (h : UniformTail x y) (hf : B.QuasiAdditive f) (u : ℝ) :
    UniformTail (forward f u x) (forward f u y) := by
  rw [forward_def, forward_def]
  exact h.graphQuotient (.refl _) hf

lemma UniformTail.back {z w : LimitState B Y} (g : UniformTail z w) (hf : B.QuasiAdditive f) (l : ℝ) :
    UniformTail (back f l z) (back f l w) := by
  rw [back_def, back_def]
  exact (UniformTail.refl _).graphKernel g hf

lemma UniformTail.inf (h : UniformTail x y) (g : UniformTail z w) :
    UniformTail (x ⊓ z) (y ⊓ w) := by
  rw [← gradeQuotient_diff, ← gradeQuotient_diff]
  exact (h.pack g).gradeQuotient Tile.diff

lemma UniformTail.sup (h : UniformTail x y) (g : UniformTail z w) :
    UniformTail (x ⊔ z) (y ⊔ w) := by
  rw [← gradeKernel_diff, ← gradeKernel_diff]
  exact (h.pack g).gradeKernel Tile.diff

lemma UniformTail.between_left (h : UniformTail x y) (hx : x ≤ z) (hy : z ≤ y) :
    UniformTail x z := by
  simpa only [inf_eq_left.mpr hx, inf_eq_right.mpr hy] using h.inf (.refl z)

lemma UniformTail.between_right (h : UniformTail x y) (hx : x ≤ z) (hy : z ≤ y) :
    UniformTail z y :=
  (h.between_left hx hy).symm.trans h

lemma finance_anchor_iff (b t : ℝ) :
    UniformTail (anchor B X b) (anchor B X t) ↔
      ∃ C : ℝ, sq (anchor B X b) (anchor B X t) ≤ algebraMap ℝ _ C := by
  rw [← (StateFamily.represents_anchor B X b).finance_iff (StateFamily.represents_anchor B X t),
    StateFamily.finance_anchor_iff,
    (StateFamily.represents_anchor B X b).sq_eq (StateFamily.represents_anchor B X t)]

/-- All moves on an alphabet of bounded macroscopic width are financed. -/
lemma finance_of_mass (h : ∃ C : ℝ, B.mass X ≤ algebraMap ℝ _ C) (x y : LimitState B X) :
    UniformTail x y := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨b,t,hx,hy⟩ := exists_band_pair x y
  have f : UniformTail (anchor B X b) (anchor B X t) := by
    rw [finance_anchor_iff, sq_anchor]
    refine ⟨(b-t)^2 * C, ?_⟩
    rw [map_mul, map_pow, map_sub]
    exact mul_le_mul_of_nonneg_left hC (sq_nonneg _)
  exact (f.between_left hx.lower hx.upper).symm.trans (f.between_left hy.lower hy.upper)

end LimitState
end OAI.NumberTheory.Transcendence.Schanuel.Growth
