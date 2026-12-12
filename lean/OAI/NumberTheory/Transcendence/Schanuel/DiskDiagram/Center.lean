module

public import OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Calibration
import all OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Boundary
import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Disk
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Measuring a calibrated diagram at the center

We construct a boundary relation and a center relation for each calibration.
-/

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Proof

noncomputable section

open Filter Topology
open StateSpace Circuit CAT Growth

variable {ι J : Type} {R : DiagramScale ι J} {L : Lens ι}
  {c : Calibration R L} {X Y Q K : Wire R}

structure Test (c : Calibration R L) {X : Wire R} (d : X.Family ℂ) : Prop
    extends Spot L d where
  rel : Relevant c (sample L d)

variable [StateSpace.Facts] {d : X.Family ℂ}

/-! ## Test disk calculus -/

lemma Test.shift (hd : Test c d) (s : ℝ) : Test c (raiseBy d s) where
  hol j i := (hd.hol j i).map ((R.arena j i).wMap_shift s)
  bounded := by
    obtain ⟨_, _, h⟩ := hd.bounded
    exact ⟨_, _, fun j i z hz => (h j i z hz).shift s⟩
  center := by
    simp only [raiseBy, dist_shift_shift]
    exact hd.center
  rel := (relevant_raise s).mpr hd.rel

lemma Test.pos (hd : Test c d) :
    ∀ᶠ s in atTop, Spot.Pos (raiseBy d s) := by
  obtain ⟨l, _, h⟩ := hd.bounded
  filter_upwards [eventually_ge_atTop (-l)] with s hs
  exact ⟨_, fun j i z hz => ((h j i z hz).shift s).mono (by linarith) le_rfl⟩

lemma Test.dist {d' : X.Family ℂ} (hd : Test c d) (hd' : Test c d') (j j' : J) :
    R.eval (fun i => dist (d j i 0) (d' j i 0) ^ 2) =
      R.eval (fun i => dist (d j' i 0) (d' j' i 0) ^ 2) := by
  obtain ⟨s, p, p', h, h'⟩ :=
    (hd.pos.and (hd'.pos.and (Eventually.and hd.rel hd'.rel))).exists
  simpa only [raiseBy, StateSpace.dist_shift_shift] using
    c.test X _ _ (hd.shift s).toSpot (hd'.shift s).toSpot p p' h.paired h'.paired j j'

lemma test_anchor (c : Calibration R L) (X : Wire R) (t : ℝ) :
    Test c (X := X) (fun j i _ => (R.arena j i).anchor _ t) where
  hol _ _ := WHolo.const ..
  bounded := ⟨_, _, fun _ _ _ _ => caps_anchor _ le_rfl le_rfl⟩
  center := fun _ _ h => ⟨0, .of_forall fun _ _ _ _ => by simpa using h.le⟩
  rel := relevant_anchor ..

lemma Test.run (hd : Test c d) (Y : Wire R) (f : ∀ k, X k ≃+ Y k) :
    Test c (X := Y) (fun j i z => run (f (R.k i)).toEquiv (d j i z)) where
  hol j i := (hd.hol j i).map (PreservesInterpolation.wMap_run _)
  bounded := by
    obtain ⟨_, _, h⟩ := hd.bounded
    exact ⟨_, _, fun j i z hz => (h j i z hz).run _⟩
  center := by simpa only [dist_run] using hd.center
  rel := hd.rel.run Y f

lemma Test.pack {d' : Y.Family ℂ} (hd : Test c d) (hd' : Test c d') :
    Test c (X := X.prod Y) (fun j i z => d j i z ⊠ d' j i z) where
  hol j i := (hd.hol j i).map₂ (hd'.hol j i) PreservesInterpolation.wMap_pack
  bounded := by
    obtain ⟨_, _, h⟩ := hd.bounded
    obtain ⟨_, _, h'⟩ := hd'.bounded
    exact ⟨_, _, fun j i z hz =>
      ((h j i z hz).mono (min_le_left ..) (le_max_left ..)).pack
        ((h' j i z hz).mono (min_le_right ..) (le_max_right ..))⟩
  center j ε hε := by
    obtain ⟨C, h⟩ := hd.center j _ (half_pos hε)
    obtain ⟨C', h'⟩ := hd'.center j _ (half_pos hε)
    refine ⟨max C C', ?_⟩
    filter_upwards [h, h'] with i hi hi'
    intro z hz hn
    rw [sq_pack, mul_add]
    exact (add_le_add (hi _ hz (hn.trans (L.anti i (le_max_left ..))))
      (hi' _ hz (hn.trans (L.anti i (le_max_right ..))))).trans_eq (add_halves _)
  rel := hd.rel.pack hd'.rel

/-! ## Reading a length -/

section

variable {A : StateSpace} {U V : Type} [Alphabet U] [Alphabet V]

-- The grade component on axis 1.
def left (x : A (U × V)) : A U := gradeQuotient (Equiv.refl _) x

lemma read_lower (x : A (U × V)) (l t : ℝ) :
    2 * t * (l * width U - A.length (left x)) + t ^ 2 * width U ≤
      dist (A.anchor U (l + t) ⊠ A.anchor V l) x ^ 2 := by
  apply le_trans _ (pow_le_pow_left₀ dist_nonneg (dist_gradeQuotient (Equiv.refl _) _ x) 2)
  have e : gradeQuotient (Equiv.refl _) (A.anchor U (l + t) ⊠ A.anchor V l) =
      A.anchor U (l + t) := by
    convert gradeQuotient_pack (Equiv.refl _) (A.anchor U (l + t)) (A.anchor V l) using 2
    exact (run_id _).symm
  rw [e, ← A.shift_anchor, A.dist_shift_sq, A.length_anchor]
  unfold left
  linear_combination sq_nonneg
    (dist (A.anchor U l) (gradeQuotient (Equiv.refl _) x))

lemma read_upper (x : A (U × V)) (l : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    dist (A.anchor U (l + t) ⊠ A.anchor V l) x ^ 2 ≤
      dist x (A.anchor _ l) ^ 2 +
        2 * t * (l * width U - A.length (left x)) + t ^ 2 * width U := by
  rw [left, gradeQuotient_length, dist_comm, ← A.shift_anchor, A.anchor_prod,
    sub_neg_eq_add, add_comm (l * _), ← A.length_anchor]
  exact dist_shift_left _ _ _ ht

end

lemma Test.left_le {p : (Q.prod K).Family ℂ} (hp : Test c p) (j j' : J) :
    StateFamily.length (B := R.batch j) (fun i => left (p j i 0)) ≤
      StateFamily.length (B := R.batch j') (fun i => left (p j' i 0)) := by
  obtain ⟨l, u, h⟩ := hp.bounded
  -- Uniform bound for squared distance to the anchor at l.
  obtain ⟨C, hC⟩ := cold_bound (Q.prod K) (u + -l)
  apply trim_le_iff.mpr
  intro ε hε
  obtain ⟨t, ht, hs⟩ : ∃ t : ℝ, 0 < t ∧ C + 1 < 2 * t * ε := by
    obtain ⟨t, ht⟩ := exists_gt (max 0 ((C + 1) / ε))
    obtain ⟨ht, hs⟩ := max_lt_iff.mp ht
    exact ⟨t / 2, by positivity, by linarith [(div_lt_iff₀ hε).mp hs]⟩
  have hdist := (trim_le_iff.mp (Test.dist ((test_anchor c Q (l + t)).pack
    (test_anchor c K l)) hp j' j).le) 1 zero_lt_one
  filter_upwards [hC, hdist] with i hC hd
  have hshift := (h j i 0 (by simp)).shift (-l)
  rw [add_neg_cancel] at hshift
  have hbd := hC _ _ hshift
  -- Unshift this bound.
  have e : (R.arena j i).anchor ((Q.prod K).lab i) 0 =
      (R.arena j i).shift ((R.arena j i).anchor _ l) (-l) := by simp
  rw [e, dist_shift_shift] at hbd
  have hw := R.nonneg i
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * t by positivity)
  linear_combination
    hs + hbd + hd + R.weight i * read_upper (p j i 0) l ht.le +
    R.weight i * read_lower (p j' i 0) l t

lemma Test.gradeQuotient {x : X.States id} (hd : Test c d)
    (h : ∀ j, StateFamily.Represents (fun i => d j i 0) (x j)) (e : Chart X Q K) (j j' : J) :
    (LimitState.gradeQuotient e.atI (x j)).length = (LimitState.gradeQuotient e.atI (x j')).length := by
  have g := hd.run (Q.prod K) e
  have agree (m : J) : StateFamily.length (B := R.batch m)
      (fun i => left (Circuit.run (e (R.k i)).toEquiv (d m i 0))) =
      (LimitState.gradeQuotient e.atI (x m)).length := by
    rw [← ((h m).gradeQuotient e.tile).length_eq]
    congr 1
    funext i
    change left (Circuit.run _ (d m i 0)) = StateSpace.gradeQuotient _ _
    unfold left StateSpace.gradeQuotient
    congr 2
    exact run_id _
  rw [← agree, ← agree]
  exact le_antisymm (g.left_le ..) (g.left_le ..)

/-! ## Transitivity on graded objects -/

abbrev Chart.q (e : Chart X Q K) (x : X.States id) : Q.States id :=
  fun j => LimitState.gradeQuotient e.atI (x j)

abbrev Chart.k (e : Chart X Q K) (x : X.States id) : K.States id :=
  fun j => LimitState.gradeKernel e.atI (x j)

variable {U V : Wire R}

def Chart.thenQ (e : Chart X Q K) (f : Chart Q U V) :
    Chart X U (V.prod K) :=
  fun n => (e n).trans (((f n).prodCongr (.refl _)).trans .prodAssoc)

def Chart.thenK (e : Chart X Q K) (f : Chart K U V) :
    Chart X (Q.prod U) V :=
  fun n => (e n).trans (((AddEquiv.refl _).prodCongr (f n)).trans AddEquiv.prodAssoc.symm)

lemma thenQ (e : Chart X Q K) (f : Chart Q U V) (x : X.States id) :
    f.q (e.q x) = (e.thenQ f).q x := by
  funext j
  unfold Chart.q
  apply eq_of_forall_le_iff
  intro z
  rw [LimitState.le_gradeQuotient f.tile, LimitState.map_gradeQuotient e.tile, LimitState.le_gradeQuotient (e.thenQ f).tile]
  rfl

lemma thenK (e : Chart X Q K) (f : Chart K U V) (x : X.States id) :
    f.k (e.k x) = (e.thenK f).k x := by
  funext j
  unfold Chart.k
  apply eq_of_forall_ge_iff
  intro z
  rw [LimitState.gradeKernel_le f.tile, LimitState.map_gradeKernel e.tile, LimitState.gradeKernel_le (e.thenK f).tile]
  rfl

abbrev blank (R : DiagramScale ι J) : Wire R where
  carrier _ := Unit
  narrow := ⟨0, .of_forall (by simp [width])⟩

def fullQ (X : Wire R) : Chart X X (blank R) := fun _ =>
  { toEquiv := allQ _
    map_add' := fun _ _ => rfl }

def fullK (X : Wire R) : Chart X (blank R) X := fun _ =>
  { toEquiv := allK _
    map_add' := fun _ _ => rfl }

lemma fullQ_id (x : X.States id) : (fullQ X).q x = x := by
  funext j
  apply eq_of_forall_le_iff
  intro z
  rw [Chart.q, LimitState.le_gradeQuotient (fullQ X).tile]
  exact LimitState.map_id_iff

lemma fullK_id (x : X.States id) : (fullK X).k x = x := by
  funext j
  apply eq_of_forall_ge_iff
  intro z
  rw [Chart.k, LimitState.gradeKernel_le (fullK X).tile]
  exact LimitState.map_id_iff

/-! ## Center relation -/

def Seed (c : Calibration R L) (X : Wire R) (x : X.States id) : Prop :=
  ∃ d : X.Family ℂ, Test c d ∧ ∀ j, StateFamily.Represents (fun i => d j i 0) (x j)

inductive Rel (c : Calibration R L) : (X : Wire R) → X.States id → Prop
  | seed {X : Wire R} {x} : Seed c X x → Rel c X x
  | quotient {X Q K : Wire R} {x} (e : Chart X Q K) : Rel c X x → Rel c Q (e.q x)
  | kernel {X Q K : Wire R} {x} (e : Chart X Q K) : Rel c X x → Rel c K (e.k x)

variable {x : X.States id} {y : Y.States id}

lemma Rel.shift (hx : Rel c X x) (s : ℝ) :
    Rel c X (fun j => LimitState.shift (x j) s) := by
  induction hx with
  | seed h =>
    obtain ⟨d, hd, h⟩ := h
    exact .seed ⟨_, hd.shift s, fun j => (h j).shift s⟩
  | quotient e _ ih =>
    simp only [Chart.q, ← LimitState.gradeQuotient_shift e.tile]
    exact .quotient e ih
  | kernel e _ ih =>
    simp only [Chart.k, ← LimitState.gradeKernel_shift e.tile]
    exact .kernel e ih

abbrev pair (x : X.States id) (y : Y.States id) : (X.prod Y).States id :=
  fun j => LimitState.pack (x j) (y j)

def zip (e : Chart X Q K) (f : Chart Y U V) :
    Chart (X.prod Y) (Q.prod U) (K.prod V) :=
  fun i => ((e i).prodCongr (f i)).trans (AddEquiv.prodProdProdComm ..)

lemma Rel.zipQ (h : Rel c (X.prod Y) (pair x y))
    (e : Chart X Q K) (f : Chart Y U V) :
    Rel c (Q.prod U) (pair (e.q x) (f.q y)) := by
  convert h.quotient (zip e f) using 1
  exact funext fun j => (LimitState.gradeQuotient_zip e.tile f.tile (x j) (y j)).symm

lemma Rel.zipK (h : Rel c (X.prod Y) (pair x y))
    (e : Chart X Q K) (f : Chart Y U V) :
    Rel c (K.prod V) (pair (e.k x) (f.k y)) := by
  convert h.kernel (zip e f) using 1
  exact funext fun j => (LimitState.gradeKernel_zip e.tile f.tile (x j) (y j)).symm

lemma Rel.pack (hx : Rel c X x) (hy : Rel c Y y) :
    Rel c (X.prod Y) (pair x y) := by
  induction hx with
  | @seed X x h =>
    induction hy with
    | seed h' =>
      obtain ⟨d, hd, h⟩ := h
      obtain ⟨d', hd', h'⟩ := h'
      exact .seed ⟨_, hd.pack hd', fun j => (h j).pack (h' j)⟩
    | quotient f _ ih =>
      simpa only [fullQ_id] using ih.zipQ (fullQ X) f
    | kernel f _ ih =>
      simpa only [fullK_id] using ih.zipK (fullK X) f
  | quotient e _ ih =>
    simpa only [fullQ_id] using ih.zipQ e (fullQ Y)
  | kernel e _ ih =>
    simpa only [fullK_id] using ih.zipK e (fullK Y)

/-! ## Matched length -/

def IsoLen (x : X.States id) : Prop :=
  ∀ j j', (x j).length = (x j').length

lemma split_length (e : Chart X Q K) (hx : IsoLen x) :
    IsoLen (e.q x) ↔ IsoLen (e.k x) := by
  have h (j j' : J) :
      (e.q x j).length + (e.k x j).length = (e.q x j').length + (e.k x j').length :=
    (LimitState.length_grade e.tile (x j)).trans ((hx j j').trans (LimitState.length_grade e.tile (x j')).symm)
  constructor <;> intro g j j'
  · specialize h j j'
    rw [g j j'] at h
    exact add_left_cancel h
  · specialize h j j'
    rw [g j j'] at h
    exact add_right_cancel h

def Matched (x : X.States id) : Prop :=
  ∀ {Q K : Wire R} (e : Chart X Q K), IsoLen (e.q x)

lemma Matched.self (h : Matched x) : IsoLen x := by
  rw [← fullQ_id x]
  exact h (fullQ X)

lemma Matched.kernel (h : Matched x) (e : Chart X Q K) : IsoLen (e.k x) :=
  (split_length e h.self).mp (h e)

lemma Rel.matched (hx : Rel c X x) : Matched x := by
  induction hx with
  | seed h =>
    obtain ⟨d, hd, h⟩ := h
    intro Q K e
    exact hd.gradeQuotient h e
  | quotient e _ ih =>
    intro Q K f
    rw [thenQ]
    exact ih _
  | kernel e _ ih =>
    intro Q K f
    rw [split_length f (ih.kernel e), thenK]
    exact ih.kernel _

/-! ## Sample correspondence -/

def center (c : Calibration R L) : Center R where
  Related := Rel c
  anchor X t := .seed ⟨_, test_anchor c X t, fun _ => StateFamily.represents_anchor ..⟩
  shift := Rel.shift
  pack hx hy := hx.pack hy
  gradeQuotient hx _ _ e := .quotient e hx
  gradeKernel hx _ _ e := .kernel e hx
  length_eq h := Matched.self h.matched

def sampleRelation (c : Calibration R L) : SampleRelation R L where
  boundary := boundary c
  center := center c
  specialize ha d hd hs _ hb := by
    obtain ⟨_, hx, ha⟩ := ha
    obtain ⟨_, _, h⟩ := hd.bounded
    exact Rel.seed ⟨d, ⟨hd, hx.change (fun j i p => h j i _ (L.mem i p)) ha hs⟩, hb⟩

end

end OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Proof

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram

open Proof

public theorem SampleCorrespondence.of_estimates : SampleCorrespondence where
  provides _ _ c :=
    ⟨sampleRelation c, fun _ x _ hpos hpair hs => ⟨x, Active.relevant ⟨hpos, hpair⟩, hs⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram
