module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourAxle
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Block
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Pitch

/-!
# Cold step contraction as scalar turning

Choose High pickup coordinates at the single active factor in the
active shelf lane. The corresponding contraction diagonal unfolds
as the modification diagonal times a scalar correction in that factor.
Move the latter to the left of the lane gauges.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr Matrix _root_.OAI.NumberTheory.Langlands.Witt
variable {p : Nat.Primes} {n : ℕ} {E L ι : Type} [Fintype ι] [DecidableEq ι]
  {s : Shelf ι n E L} {X : Sheet p}

namespace Cold

variable (s : Shelf ι n E L) (l : L) (d : Step n E) (t : StringTag p)

abbrev Face := d.BlockIdx d.factor true

def key : Face d ↪ ι :=
  (Function.Embedding.subtype _).trans (s.strip l d.factor)

def pick : Finset ι := Finset.univ.map (key s l d)

def index : Face d ≃ pick s l d :=
  Equiv.ofBijective (fun i => ⟨key s l d i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
   ⟨fun _ _ h => (key ..).injective (congrArg Subtype.val h),
    by
     rintro ⟨_, hi⟩
     obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hi
     exact ⟨i, rfl⟩⟩

omit [Fintype ι] [DecidableEq ι] in
lemma index_strip (i) : ((index s l d i) : ι) = s.strip l d.factor i := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma strip_pick (m e i) : s.strip m e i ∈ pick s l d ↔
    m = l ∧ e = d.factor ∧ d.High d.factor i := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp h
    have h' : (m, e, i) = (l, d.factor, j.val) := s.col.injective hj.symm
    cases h'; exact ⟨rfl, rfl, j.2⟩
  · rintro ⟨rfl, rfl, h⟩
    exact Finset.mem_map.mpr ⟨⟨_, h⟩, Finset.mem_univ _, rfl⟩

open Classical in
def scalar (m : L) (e : E) : (FrameC p)ˣ :=
  if m = l ∧ e = d.factor ∧ d.down = false then t.z else 1

def correction : L → Plinth p n E := fun m e =>
  Units.map (Matrix.scalar _).toMonoidHom (scalar l d t m e)

lemma commute (g : L → Plinth p n E) : correction l d t * g = g * correction l d t := by
  funext m e
  exact Units.ext (Matrix.scalar_commute _ (Commute.all _) _)

open Classical in
def path : L → Plinth p n E := fun m =>
  if m = l then d.diag t.z else 1

omit [Fintype ι] in
lemma diag (m e) :
    ((correction l d t * path l d t) m e).val =
      Matrix.diagonal fun i =>
        (if s.strip m e i ∈ pick s l d then t.z else 1).val := by
  classical
  change Matrix.diagonal (fun _ => (scalar l d t m e).val) *
    Gauge.matrix (path l d t m) e = _
  by_cases hm : m = l
  · subst m
    rw [path, ite_eq_left rfl, d.matrix_diag, diagonal_mul_diagonal]
    congr 1
    funext i
    cases h : d.down <;> by_cases he : e = d.factor <;> by_cases hi : i.val < d.rank <;>
      simp [strip_pick, scalar, he, h, hi, Step.High]
  · simp [scalar, hm, path, strip_pick]

lemma folded :
    Cell.diagFr (fun i => if i ∈ pick s l d then t.z else 1)
    = s.fill (correction l d t * path l d t) := by
  apply Units.ext
  change Matrix.diagonal (fun i => (if i ∈ pick s l d then t.z else 1).val) = _
  ext i j
  induction i, j using s.entry_induction with
  | diag m e i j =>
    rw [s.fill_diag, diag s, diagonal_apply, diagonal_apply]
    simp only [(s.strip m e).injective.eq_iff]
  | other m e i j h =>
    rw [s.fill_other _ h, diagonal_apply, ite_eq_right (fun a => h ⟨_, a⟩)]
  | row i j hi =>
    have h : i ∉ pick s l d := by
      intro h
      obtain ⟨k, -, hk⟩ := Finset.mem_map.mp h
      exact hi ⟨_, hk⟩
    rw [s.fill_row _ hi, diagonal_apply, ite_eq_right h, Units.val_one]

def turn : Fr p ι := s.fill (correction l d t)

variable (u w : Lat p n E)

def panel : Plinth p n E :=
  Classical.epsilon fun a => Coset.mk _ a = u ∧ Coset.mk _ (a * d.diag t.z) = w

lemma panel_spec (h : d.Modifies t.z u w) :
    Coset.mk _ (panel d t u w) = u ∧ Coset.mk _ (panel d t u w * d.diag t.z) = w :=
  Classical.epsilon_spec h

variable (v : Places p n E L) (f : Fr p ι)

open Classical in
def basis : L → Plinth p n E :=
  Function.update (representative ∘ v) l (panel d t u w)

def lens : Lens p ι where
  tag := t
  frame := f * s.fill (basis l d t u w v)
  pick := pick s l d

set_option backward.isDefEq.respectTransparency.types false in
open Classical in
lemma frame_decks (h : d.Modifies t.z u w) (hv : v l = u) :
    deck (lens s l d t u w v f).frame = deck (aloft s f v) ∧
    deck (lens s l d t u w v f).cell.lower =
      deck (aloft s (f * turn s l d t) (Function.update v l w)) := by
  obtain ⟨hs, he⟩ := panel_spec _ _ _ _ h
  constructor
  · refine (aloft_deck _ _ fun i => ?_).symm
    by_cases hi : i = l <;> simp [basis, hi, hs, hv, mk_representative]
  · let g := basis l d t u w v
    rw [aloft_deck (g := g * path l d t)]
    · simp only [lens, Lens.cell, Cell.lower, turn]
      rw [folded, mul_assoc, mul_assoc, ← map_mul, ← map_mul, ← mul_assoc, ← commute, mul_assoc]
    · intro i
      by_cases hi : i = l <;> simp [g, path, basis, hi, he, mk_representative]

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Step Step.Edge

def kernel : d.Edge t.mer →* GL (pick s l d) (Untilt t.primitive) :=
  (MonoidHom.comp (reindexAlgEquiv (Untilt t.primitive) _ (index s l d)).toMonoidHom
    (notes d t d.factor true)).toHomUnits

omit [Fintype ι] in
lemma fee {g : d.Edge t.mer} {b} (h : g.Thin b) :
    Smith.Fee (kernel s l d t g) b := by
  constructor
  · intro i j
    exact h.le _ _ ((index s l d).symm i) ((index s l d).symm j)
  · rw [← map_inv]
    intro i j
    exact h.inv_le _ _ ((index s l d).symm i) ((index s l d).symm j)

omit [Fintype ι] in
lemma price (g : d.Edge t.mer) :
    Smith.price (kernel s l d t g) = g.pitch d.factor true := by
  change -Real.log ‖(reindex (index s l d) (index s l d) (notes d t _ _ g)).det‖ = _
  rw [det_reindex_self]
  rfl

def hinge (m : Mer p n E) : d.Edge t.mer :=
  Classical.epsilon fun g => Changes g (Gauge.map MF.of (panel d t u w)) m

def ear (x : Post p n E) : Sensor p ι where
  lens := lens s l x.step x.tag x.src x.dst v f
  mat := kernel s l x.step x.tag (hinge x.step x.tag x.src x.dst x.mer)

abbrev edge (x : Post p n E) := hinge x.step x.tag x.src x.dst x.mer
abbrev slab (x : Post p n E) := panel x.step x.tag x.src x.dst

variable {b : ℝ} {x : Post p n E}

lemma changes (h : x.Good b) :
    Changes (edge x) (Gauge.map MF.of (slab x)) x.mer := by
  have spec := renders_of x.step x.tag (panel x.step x.tag x.src x.dst)
  obtain ⟨a, b'⟩ := panel_spec _ _ _ _ h.modifies
  rw [a, b'] at spec
  exact Classical.epsilon_spec (spec.changes h.renders)

lemma clean (h : x.Good b) : (edge x).src.Clean b := by
  simpa using (changes h).clean (Gauge.clean_mf_of _) h.clean

lemma ear_fee (h : x.Good b) : (ear s l v f x).Fee b :=
  fee _ _ _ _ (thin_of_pole (clean h).pole)

lemma ear_price (h : x.Good b) : (ear s l v f x).price = -x.volt := by
  have a := (changes h).adapts (Gauge.clean_mf_of _).pole
  refine (price s l _ _ (edge x)).trans ?_
  rw [Post.volt, a.voltage, eq_neg_iff_add_eq_zero]
  exact pitch_sum_zero (clean h).balanced _

def size := Fintype.card (Face d)

lemma card (x : Post p n E) : (ear s l v f x).cell.pick.card = size x.step := by
  change (pick s l x.step).card = _
  simp [pick, size]

open Classical in
lemma thread (h : x.Good b) (hv : v l = x.src) :
    (ear s l v f x).Thread (aloft s f v)
      (aloft s (f * turn s l x.step x.tag) (Function.update v l x.dst)) := by
  obtain ⟨a, c⟩ := frame_decks s l _ _ _ _ v f h.modifies hv
  unfold Sensor.Thread
  rw [Sensor.deck_frame, Sensor.deck_lower]
  exact ⟨a.symm, c⟩

lemma near {y : Post p n E} (h : x.Good b) (k : y.Good b)
    {r} (j : Post.Link r x y) : Sensor.Near r (ear s l v f x) (ear s l v f y) := by
  obtain ⟨d, t, u, w, a⟩ := x
  obtain ⟨d', t', u', w', a'⟩ := y
  obtain ⟨h₁, h₂, h₃, h₄, pair⟩ := j
  cases h₁; cases h₂; cases h₃; cases h₄
  have Q := changes k
  have P := ((changes h).symm.trans Q).twin_iff.mp pair
  have H := fee s l _ _ P
  rw [map_mul, map_inv] at H
  exact Sensor.Near.mk H

end Cold

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
