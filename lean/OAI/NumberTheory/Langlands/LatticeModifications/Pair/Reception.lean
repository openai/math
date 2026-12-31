module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectPipe
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.BatchDeal
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Register
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts
import OAI.NumberTheory.Langlands.Length.SbDist

/-!
# Receipt by rectangles

A way to verify the reception input in station detection.
Typically the geometry produces a **fixed list of rectangle tests**,
which can be used simultaneously on all labels. The left kernels
are sensed by station sensors; the right kernels may depend on the
mask cell. We check enough reception on each pair of atomic labels
before batching; all we lose is a factor depending on the number of
labels / batch sizes. This lemma uses only the degree (mass on the
whole aperture), so an estimate with the errors summed over the mask
cells suffices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open CategoryTheory.Langlands

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S]
  {I J : Type} [Finite I] [Finite J]
  {X Y : S}
  {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}

def joint (U : I → Sb X) (V : I → Sb Y) : Sb (X ⊗ₒ Y) :=
  meet fun i => rectKer (U i) (V i)

namespace reception

variable [TensorExact S]

lemma rect_test' (U : Sb X) (V : Sb Y) :
    rectKer U V = (U.proj ▷ₐ Y).pull ((tLeft _).sub V) := by
  rw [rect_test, cyl_ker, lcyl_ker, ← Mor.ker_seq, ← Mor.ker_seq, wl_seq_wr, wr_seq_wl]

lemma rect_pulls_left {Z : J → S} (f : ∀ j, Mor X (Z j)) (U : ∀ j, Sb (Z j)) (V : Sb Y) :
    rectKer (meet fun j => (f j).pull (U j)) V =
      meet (fun j => (f j ▷ₐ Y).pull (rectKer (U j) V)) := by
  simp only [rect_test, sub_meet (tRight_exact V.quot), pull_meet]
  apply congrArg meet
  funext j
  rw [right_pull, ← Mor.seq_pull, ← Mor.seq_pull, wl_seq_wr, wr_seq_wl]

lemma rect_pulls_right {Z : J → S} (U : Sb X) (g : ∀ j, Mor Y (Z j)) (V : ∀ j, Sb (Z j)) :
    rectKer U (meet fun j => (g j).pull (V j)) =
      meet (fun j => (X ◁ₐ g j).pull (rectKer U (V j))) := by
  simp only [rect_test', sub_meet (tLeft_exact U.quot), pull_meet]
  apply congrArg meet
  funext j
  rw [left_pull, ← Mor.seq_pull, ← Mor.seq_pull, wr_seq_wl, wl_seq_wr]

omit [Tensor S] [TensorExact S] in
lemma meet_comm (U : I → J → Sb X) :
    meet (fun i => meet (U i)) = meet (fun j => meet (fun i => U i j)) := by
  apply eq_of_forall_le_iff
  intro z
  simp only [le_meet]
  exact forall_comm

lemma joint_left {Z : J → S} (f : ∀ j, Mor X (Z j))
    (U : ∀ j, I → Sb (Z j)) (V : I → Sb Y) :
    joint (fun i => meet fun j => (f j).pull (U j i)) V =
      meet (fun j => (f j ▷ₐ Y).pull (joint (U j) V)) := by
  simp only [joint, rect_pulls_left, pull_meet]
  rw [meet_comm]

lemma joint_right {Z : J → S} (U : I → Sb X) (g : ∀ j, Mor Y (Z j))
    (V : ∀ j, I → Sb (Z j)) :
    joint U (fun i => meet fun j => (g j).pull (V j i)) =
      meet (fun j => (X ◁ₐ g j).pull (joint U (V j))) := by
  simp only [joint, rect_pulls_right, pull_meet]
  rw [meet_comm]

end reception

variable [Measured S] {x y : Hall S}

/-- Sensor readings on a single observation. -/
def Atom.Sees {h : House S} (a : Atom h) (u : Sensor h.toBase) (U : Sb a.wire) : Prop :=
  a.Pos u.tgt ∧ (a.output u.arrow).ker = h.real.sub ((tRUnit _).hom.pull U)

def Batch.bundle (b : Batch x) : (∀ i, Sb (x.wire (b.term i))) → Sb b.atom.wire :=
  match b with
  | .unit _ => fun U => U ()
  | @Batch.sum _ _ _ _ _ _ _ _ => fun U => meet fun i => (bipro.proj _ i).pull (U i)

lemma Atom.sees_sum {h : House S} (ex : h.real.Exact)
    {a : J → Atom h} {u : Sensor h.toBase} {U : ∀ j, Sb (a j).wire}
    (hu : ∀ j, (a j).Sees u (U j)) :
    (Atom.sum a).Sees u (meet fun j => (bipro.proj _ j).pull (U j)) := by
  refine ⟨Atom.Pos.sum (fun j => (hu j).1), ?_⟩
  rw [pull_meet, sub_meet ex]
  refine (biproKer (biproData fun j => (a j).view u.tgt) _).trans ?_
  apply congrArg meet
  funext j
  let p := bipro.proj (fun j => (a j).wire) j
  have eq : (Atom.sum a).output u.arrow ≫ₐ bipro.proj _ j =
      h.real.map (p ▷ₐ tUnit S) ≫ₐ (a j).output u.arrow := by
    change ((Atom.weigh a _).hom ≫ₐ bipro.map _) ≫ₐ _ = _
    rw [Mor.seq_assoc, bipro.map_proj, ← Mor.seq_assoc, Atom.weigh_proj, Mor.seq_assoc]
    rfl
  change ((Atom.sum a).output u.arrow ≫ₐ bipro.proj _ j).ker =
    h.real.sub ((tRUnit (bipro _)).hom.pull (p.pull (U j)))
  rw [eq, Mor.ker_seq, (hu j).2, ← ex.sub_pull, ← Mor.seq_pull, ← Mor.seq_pull, tRUnit_nat]

lemma Batch.sees (ex : x.real.Exact)
    {b : Batch x} {u : Sensor x.toBase} {U : ∀ i, Sb (x.wire (b.term i))}
    (hu : ∀ i, (x.atom (b.term i)).Sees u (U i)) :
    b.atom.Sees u (b.bundle U) := by
  cases b with
  | unit => exact hu ()
  | sum => exact Atom.sees_sum ex hu

namespace Deal

open Pair.reception

variable {d : Deal x y M} {p : Finpartition Ω}

/-- All tests safe; total escaped degree budgeted (no nonnegativity
assumed here). We measure on cells, with partner per cell. -/
structure Heard (d : Deal x y M) (i : x.ix) (j : y.ix) (p : Finpartition Ω)
    (U : I → Sb (x.wire i)) (V : p.parts → I → Sb (y.wire j)) (e : ℝ) : Prop where
  le (c : p.parts) : d.ker i j c ≤ joint U (V c)
  loss : d.mass i j Ω - ∑ c : p.parts, len S (joint U (V c)).quot ≤ e

lemma Heard.weaken {i j} {U : I → Sb (x.wire i)} {V} {e e'}
    (h : d.Heard i j p U V e) (le : e ≤ e') : d.Heard i j p U V e' :=
  ⟨h.le, h.loss.trans le⟩

variable [TensorExact S]

private lemma loss_sum {C : Type} [Fintype C] {f r : J → ℝ} {g : J → C → ℝ} (l : C → ℝ)
    (hl : ∀ c, l c = ∑ᶠ j, g j c) (h : ∀ j, f j - ∑ c, g j c ≤ r j) :
    (∑ᶠ j, f j) - ∑ c, l c ≤ ∑ᶠ j, r j := by
  let := Fintype.ofFinite J
  simp only [hl, finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm (f := fun c j => g j c), ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun j _ => h j

lemma heardL {a : Batch x} {k}
    {U : ∀ i, I → Sb (x.wire (a.term i))} {V} {r : a.Ix → ℝ}
    (h : ∀ i, d.Heard (a.term i) k p (U i) V (r i)) :
    d.batchL.Heard a k p (fun t => a.bundle (fun i => U i t)) V (∑ᶠ i, r i) := by
  cases a with
  | unit i =>
    obtain ⟨le,loss⟩ := h ()
    let : Unique (Batch.unit (x := x) i).Ix := inferInstanceAs (Unique Unit)
    rw [finsum_unique]
    exact ⟨le,loss⟩
  | sum f =>
    let X := fun i => x.wire (f i)
    let u t := meet fun i => (bipro.proj X i).pull (U i t)
    refine ⟨fun c => ?_, ?_⟩
    · change _ ≤ joint u (V c)
      rw [joint_left]
      exact meet_mono fun i => Mor.pull_mono _ ((h i).le c)
    · refine loss_sum _ ?_ (fun i => (h i).loss)
      intro c
      change len S (joint u (V c)).quot = _
      rw [joint_left]
      exact biproCodim ((tRight (y.wire k)).mapBipro (biproData X)) _

lemma heardR {b : Batch y} {k} {U : I → Sb (x.wire k)}
    {V : ∀ j, p.parts → I → Sb (y.wire (b.term j))} {r : b.Ix → ℝ}
    (h : ∀ j, d.Heard k (b.term j) p U (V j) (r j)) :
    d.batchR.Heard k b p U (fun c t => b.bundle (fun j => V j c t)) (∑ᶠ j, r j) := by
  cases b with
  | unit j =>
    obtain ⟨le,loss⟩ := h ()
    let : Unique (Batch.unit (x := y) j).Ix := inferInstanceAs (Unique Unit)
    rw [finsum_unique]
    exact ⟨le,loss⟩
  | sum f =>
    let Y := fun j => y.wire (f j)
    let v c t := meet fun j => (bipro.proj Y j).pull (V j c t)
    refine ⟨fun c => ?_, ?_⟩
    · change _ ≤ joint U (v c)
      rw [joint_right]
      exact meet_mono fun j => Mor.pull_mono _ ((h j).le c)
    · refine loss_sum _ ?_ (fun j => (h j).loss)
      intro c
      change len S (joint U (v c)).quot = _
      rw [joint_right]
      exact biproCodim ((tLeft (x.wire k)).mapBipro (biproData Y)) _

variable {i : x.ix} {j : y.ix} {U : I → Sb (x.wire i)} {e ε : ℝ}

def partner (j : y.ix) (p : Finpartition Ω) (V : p.parts → I → Sb (y.wire j)) (s : I) :
    Sb (y.wire j ⊗ₒ reg S p.parts) :=
  meet fun c => (regProj _ c).pull (V c s)

lemma Heard.distance {V} (h : d.Heard i j p U V e) :
    (len S).sbDist (d.mask i j p) (joint U (partner j p V)) + d.deficit i j p ≤ e := by
  let A := d.mask i j p
  let B := joint U (partner j p V)
  have eq : B = meet fun c => (x.wire i ◁ₐ regProj _ c).pull (joint U (V c)) :=
    joint_right _ _ _
  have le : A ≤ B := eq.symm ▸ meet_mono fun c => Mor.pull_mono _ (h.le c)
  have mass : len S B.quot = ∑ c, len S (joint U (V c)).quot := by
    rw [eq]
    exact (biproCodim ((tLeft (x.wire i)).mapBipro (regData (y.wire j) _)) _).trans
      (finsum_eq_sum_of_fintype _)
  rw [deficit, ← mask_codim]
  change (len S).sbDist A B + (_ - len S A.quot) ≤ _
  rw [Length.sbDist_of_le _ le]
  linarith [h.loss, (len S).sb_add_quot A, (len S).sb_add_quot B]

lemma reception {g : Booth x} {h : Booth y} {bank : Bank S}
    [Finite g.Label] [Finite h.Label]
    {u : I → Sensor x.toBase}
    (U : ∀ i : g.Label, I → Sb (g.station.wire i))
    (V : ∀ j : h.Label, p.parts → I → Sb (h.station.wire j))
    (law : d.Law bank g h)
    (sees : ∀ i s, (x.atom (g.idx i)).Sees (u s) (U i s))
    {r : g.Label → h.Label → ℝ}
    (heard : ∀ i j, d.Heard (g.idx i) (h.idx j) p (U i) (V j) (r i j))
    (budget : (∑ᶠ i, ∑ᶠ j, r i j) ≤ ε) :
    d.error g h p ≤ ε ∧ d.Receives g h u p ε := by
  let := Fintype.ofFinite g.Label
  let := Fintype.ofFinite h.Label
  let part j := partner (h.idx j) p (V j)
  let E i j := (len S).sbDist (d.mask (g.idx i) (h.idx j) p) (joint (U i) (part j))
  have nn i j : 0 ≤ E i j := (len S).sbDist_nonneg ..
  have nn' i : 0 ≤ ∑ j, E i j := Finset.sum_nonneg fun j _ => nn i j
  have sum : (∑ i, ∑ j, E i j) + d.error g h p ≤ ε := by
    apply le_trans _ budget
    simp only [error, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (heard i j).distance
  have le : 0 ≤ d.error g h p := by
    obtain ⟨π,hπ,rfl⟩ := law.refine Ω p
    exact (law.session hπ).nonneg 0
  refine ⟨le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => nn' i)) sum, ?_⟩
  refine ⟨fun s i => U i s, part h.shape.box, fun s =>
    ⟨fun i => (sees i s).1, fun i => (sees i s).2⟩, fun i => ?_⟩
  exact (Finset.single_le_sum (fun j _ => nn i j) (Finset.mem_univ h.shape.box)).trans
    ((Finset.single_le_sum (fun i _ => nn' i) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_right le).trans sum))

end Deal

/-- Total number of atoms, counted across all labels. -/
def Booth.slots (g : Booth x.batch) : ℝ := ∑ᶠ i : g.Label, (Nat.card (g.idx i).Ix : ℝ)

namespace Deal

variable {d : Deal x y M} {g : Booth x.batch} {h : Booth y.batch}
  {u : I → Sensor x.toBase} {p : Finpartition Ω} {e ε : ℝ}

/-- Aperture heard on individual atomic observations with budget e
per pair of atomic labels, before batching. -/
def Surveyed (d : Deal x y M) (g : Booth x.batch) (h : Booth y.batch)
    (u : I → Sensor x.toBase) (p : Finpartition Ω) (e : ℝ) : Prop :=
  ∃ (U : ∀ i, ∀ k : (g.idx i).Ix, I → Sb (x.wire ((g.idx i).term k)))
    (V : ∀ j, ∀ l : (h.idx j).Ix, p.parts → I → Sb (y.wire ((h.idx j).term l))),
    (∀ i k s, (x.atom ((g.idx i).term k)).Sees (u s) (U i k s)) ∧
    ∀ i j k l, d.Heard _ _ p (U i k) (V j l) e

private lemma count (J : Type) [Finite J] (r : ℝ) :
    (∑ᶠ _ : J, r) = Nat.card J * r := by
  let := Fintype.ofFinite J
  simp [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

theorem Surveyed.reception [TensorExact S] {bank : Bank S}
    (survey : d.Surveyed g h u p e) (law : d.batch.Law bank g h)
    (left : g.Good) (right : h.Good) (budget : g.slots * (h.slots * e) ≤ ε) :
    d.batch.error g h p ≤ ε ∧ d.batch.Receives g h u p ε := by
  obtain ⟨U,V,sees,heard⟩ := survey
  have : Finite g.Label := left.projects.ok.finite
  have : Finite h.Label := right.projects.ok.finite
  refine Deal.reception (fun i s => (g.idx i).bundle (fun k => U i k s))
    (fun j c s => (h.idx j).bundle (fun l => V j l c s))
    law (fun i s => Batch.sees (x := x) (b := g.idx i) left.scale.exact (fun k => sees i k s))
    (fun i j => heardL (fun k => heardR (fun l => heard i j k l))) ?_
  simp only [count, ← mul_finsum, ← finsum_mul]
  rw [mul_left_comm]
  exact budget

end Deal
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
