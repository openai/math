module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom.HeatStep
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom.LoomGates

/-!
# Scratch-preserving thread fold

On each cone, add handle H then add negative auxiliary tag B'. Flat
rebracketings using antipodes (of H: limit-free negative tag T' or
negative auxiliary tag B') leave vertical and scratch terms in place
and turn thread into probe.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom
open PageMatrix

variable {C : Canvas} {X : Type} [MetricSpace X] [Zero X] (s : Loom C X)
  {A : Type} [Fintype A] [DecidableEq A]

/-- From warm to the result of the two additions. -/
structure Through (x y : X) : Prop where
  tag : ConeParallel s.handle (s.minus C.tag) x
  back : ConeParallel (s.minus C.auxTag) s.handle (coneAdd x s.handle)
  eq : coneAdd (coneAdd x s.handle) (s.minus C.auxTag) = y

/-- Can be carried along during both additions. -/
structure Scratch (z : X) : Prop where
  tag : ConeParallel s.handle (s.minus C.tag) z
  aux : ConeParallel s.handle (s.minus C.auxTag) z

variable [CAT0Cone X] {x y z V : X}

private lemma Level.trans {s : Loom C X} (l : s.Level V)
    {p : Matrix C.I A s.R} {f : Matrix A C.I s.R} (e : f * p = 1) :
    ConeTransverse (s.book.cpos p) (s.book.cneg f) V := by
  rw [s.book.cpos_split e, s.book.cneg_split e]
  have i := idem_of_split e
  exact ⟨s.book.opposite i, (l _ i).1, (l _ i).2⟩

lemma Level.axis {s : Loom C X} (l : s.Level V) :
    ConeTransverse (s.plus C.auxIn) (s.minus C.auxIn) V :=
  l.trans (prj_inc C.auxIn)

lemma Level.stencil {s : Loom C X} (l : s.Level V) (P : s.Stripe) :
    pairing V (s.stencil P) = 0 := by
  obtain ⟨_, e⟩ := s.stencil_split P
  exact (l.trans e).left

lemma Level.basic {s : Loom C X} (l : s.Level V) :
    pairing V s.basic = 0 :=
  (l.trans s.col_tag).left

lemma Level.scratch {s : Loom C X} (l : s.Level V) : s.Scratch V :=
  ⟨(l.trans s.handle_tag).parallel, (l.trans s.handle_aux).parallel⟩

lemma Through.of_fold (f : ConeFold s.handle (s.minus C.auxTag) x y)
    (t : ConeParallel s.handle (s.minus C.tag) x) :
    s.Through x y := ⟨t, f.parallel.symm, f.eq⟩

lemma Through.offset {s : Loom C X} (h : s.Through x y) (hz : s.Scratch z) :
    s.Through (coneAdd z x) (coneAdd z y) where
  tag := hz.tag.add h.tag
  back := (hz.tag.flat h.tag).assoc ▸ hz.aux.symm.add h.back
  eq := by rw [(hz.tag.flat h.tag).assoc, (hz.aux.symm.flat h.back).assoc, h.eq]

lemma Scratch.add {s : Loom C X} (hx : s.Scratch x) (hy : s.Scratch y) :
    s.Scratch (coneAdd x y) := ⟨hx.tag.add hy.tag, hx.aux.add hy.aux⟩

lemma Scratch.dilate {s : Loom C X} (hx : s.Scratch x) (a : ℝ) :
    s.Scratch (dilate a x) := ⟨hx.tag.smul a, hx.aux.smul a⟩

lemma plane
    {p : Matrix C.I C.Tags s.R} {f : Matrix C.Tags C.I s.R} (e : f * p = 1)
    {q : Matrix C.I A s.R} (hq : CSplit q) (d : f * q = 0) :
    ConeTransverse (s.book.cpos p) (s.book.cneg f) (s.book.cpos q) := by
  rw [s.book.cpos_split e, s.book.cneg_split e]
  exact s.book.cpos_transverse (idem_of_split e) hq.reg
    (by rw [Matrix.mul_assoc, d, Matrix.mul_zero])

lemma scratch_plus : s.Scratch (s.plus C.auxIn) :=
  ⟨(s.plane s.handle_tag ⟨_, prj_inc _⟩
      (Apart.prj_inc (by simp [Apart]))).parallel,
   (s.plane s.handle_aux ⟨_, prj_inc _⟩
      (Apart.prj_inc (by simp [Apart]))).parallel⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma scratch_ker (T : s.Stripeˣ) : s.Scratch (s.ker T) :=
  ⟨(s.plane s.handle_tag (s.ker_split T) (by
      simp (disch := simp [Apart]) [kerCol, ← Matrix.mul_assoc, Apart.prj_inc])).parallel,
   (s.plane s.handle_aux (s.ker_split T) (by
      simp (disch := simp [Apart]) [kerCol, ← Matrix.mul_assoc, Apart.prj_inc])).parallel⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma through_left {c : Matrix C.Tags A s.R} (l : s.Level V) (L : ℝ) (T : s.Stripeˣ)
    (hc : CSplit c) :
    s.Through
      (warm (dilate L V) (s.plus C.auxIn) (s.ker T) (s.thread c))
      (warm (dilate L V) (s.plus C.auxIn) (s.ker T) (s.probe c)) :=
  (Through.of_fold s (s.fold_probe hc)
    (s.plane s.handle_tag (s.thread_split hc) (by
      simp (disch := simp [Apart]) [← Matrix.mul_assoc, Apart.prj_inc])).parallel).offset
      ((l.scratch.dilate _).add (s.scratch_plus.add (s.scratch_ker T)))

lemma through_right (l : s.Level V) (L : ℝ) {r : ℝ} (r₀ : 0 ≤ r) (r₁ : r ≤ 1) :
    s.Through
      (warm (dilate L V) (s.plus C.auxIn) (dilate (1 - r) (s.plus C.auxIn))
        (dilate r (s.plus C.auxTag)))
      (warm (dilate L V) (s.plus C.auxIn) (dilate (1 - r) (s.plus C.auxIn)) (dilate r s.basic)) :=
  (Through.of_fold s (s.fold_basic.dilate_fold r₀ r₁)
    ((s.plane s.handle_tag ⟨_, prj_inc _⟩
      (Apart.prj_inc (by simp [Apart]))).parallel.smul _)).offset
      ((l.scratch.dilate _).add (s.scratch_plus.add (s.scratch_plus.dilate _)))

set_option backward.isDefEq.respectTransparency.types false in
lemma strip_right (l : s.Level V) (L : ℝ) {r : ℝ} (r₁ : r ≤ 1) :
    coneAdd (warm (dilate L V) (s.plus C.auxIn) (dilate (1 - r) (s.plus C.auxIn))
        (dilate r s.basic))
      (dilate (1 + (1 - r)) (s.minus C.auxIn)) =
      coneAdd (dilate L V) (dilate r s.basic) := by
  have p : ConeTransverse (s.plus C.auxIn) (s.minus C.auxIn) s.basic :=
    s.plane (prj_inc C.auxIn) s.col_split (by
      simp (disch := simp [Apart]) [col, Matrix.mul_add, ← Matrix.mul_assoc, Apart.prj_inc])
  have hv := (l.axis.parallel.smul L).smul_ends (1 + (1 - r))
  have hb := (p.parallel.smul r).smul_ends (1 + (1 - r))
  have e (x : X) : coneAdd x (dilate (1 - r) x) = dilate (1 + (1 - r)) x := by
    simpa using coneAdd_flow 0 x zero_le_one (sub_nonneg.mpr r₁)
  rw [warm, e, (hv.flat hb).swap_right.assoc, coneAdd_comm _ (dilate r s.basic),
    ← (hv.flat hb).assoc, (hv.add hb).cancel]

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom
