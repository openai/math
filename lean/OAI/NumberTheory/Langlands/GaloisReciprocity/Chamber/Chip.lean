module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.BathOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.PortInside

/-!
# Chip ports and axes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

abbrev Bead (R : Type) [CommRing R] [Finite R] : Alphabet := Lab.ofFinite R
abbrev Tray (R : Type) [CommRing R] [Finite R] (ι : Type) [Finite ι] : Alphabet :=
  Lab.fpi (fun _ : ι => Bead R)

variable {R : Type} [CommRing R] [Finite R] (g : DigitPack R)
  {ι κ : Type} [Finite ι]
  {B C : Alphabet}

namespace DigitPack

/-- Reading across chips. -/
def badge (p : Port B (Tray R ι)) : Port (Coil B g.D) (g.Mark ι) :=
  (g.strips ι).spool p

/-- Chip i of a marker tuple. -/
def chip (x : g.Mark ι) (i : Fin g.D) : Tray R ι := fun j => g.enc (x j) i

@[simp] lemma chip_apply (x : g.Mark ι) (i j) : g.chip x i j = g.enc (x j) i := rfl

lemma chip_inj : Function.Injective (g.chip (ι:=ι)) := (g.strips ι).enc.toEquiv.injective

lemma badge_get (p : Port B (Tray R ι)) (x) (i) :
    (g.badge p).get x i = p.get (g.chip x i) := rfl

lemma badge_put (p : Port B (Tray R ι)) (x y i) :
    g.chip ((g.badge p).put x y) i = p.put (g.chip x i) (y i) :=
  (g.strips ι).enc_spool_put p x y i

lemma badge_trans (q : Port C B) (p : Port B (Tray R ι)) :
    g.badge (q.trans p) = (Port.pi (fun _ => q)).trans (g.badge p) :=
  (g.strips ι).spool_trans q p

lemma badge_apart {p : Port B (Tray R ι)} {q : Port C (Tray R ι)} (h : p.Apart q) :
    (g.badge p).Apart (g.badge q) := (g.strips ι).apart h

lemma badge_off {p : Port B (Tray R ι)} {q : Port C (Tray R ι)} (h : p.Off q) :
    (g.badge p).Off (g.badge q) := (g.strips ι).off h

def axes (s : Set ι) : Port (g.Mark s) (g.Mark ι) :=
  Port.slots (fun _ => g.Solo) s

lemma badge_slots (s : Set ι) :
    g.badge (Port.slots (fun _ => Bead R) s) =
      (g.strips s).enc.symm.port.trans (g.axes s) := by
  apply Port.ext
  intro x y
  rw [Port.put_trans, Port.put_port, axes]
  apply g.chip_inj
  funext i
  rw [badge_put]
  funext j
  by_cases hj : j ∈ s
  · rw [Port.put_slots_in _ hj, chip_apply, Port.put_slots_in _ hj]
    exact congrFun (congrFun ((g.strips s).enc.apply_symm_apply y).symm i) ⟨j,hj⟩
  rw [Port.put_slots_out _ hj, chip_apply, chip_apply, Port.put_slots_out _ hj]

lemma badge_inside {p : Port B (Tray R ι)} {s} (h : p.Inside s) :
    Port.Inside (a:=fun _ => g.Solo) (g.badge p) s := by
  obtain ⟨p,rfl⟩ := h
  rw [badge_trans, badge_slots, ← Port.trans_assoc]
  exact ⟨_, rfl⟩

variable [DecidableEq ι]

omit [Finite R] in
lemma coord_eq (j : ι) : g.coord j = Port.coord (fun _ => g.Solo) j :=
  Port.ext (fun x y => (Port.put_coord (fun _ => g.Solo) j x y).symm)

lemma badge_coord (j : ι) :
    g.badge (Port.coord (fun _ => Bead R) j) = g.strip.enc.symm.port.trans (g.coord j) := by
  apply Port.ext
  intro x y
  rw [Port.put_trans, Port.put_port, g.coord_eq]
  apply g.chip_inj
  funext i
  rw [badge_put]
  funext k
  by_cases h : k = j
  · subst k
    rw [Port.put_coord_self, chip_apply, Port.put_coord_self]
    exact congrFun (g.strip.enc.apply_symm_apply y).symm i
  rw [Port.put_coord_of_ne _ h, chip_apply, chip_apply, Port.put_coord_of_ne _ h]

end DigitPack

namespace Thermal
variable {S : Static} (T : Thermal S)

lemma tag_axes (s : Set ι) (t) :
    T.tag (g.badge (Port.slots (fun _ => Bead R) s)) t =
      T.tag (g.axes s) t := by
  rw [g.badge_slots, tag_pre]

lemma safe_badge (p : Port B (Tray R ι)) (t) :
    (T.tag (g.badge p) t).pair (T.bath g ι) +
    (T.tag (g.badge p) (-t)).pair (T.bath g ι) = 0 :=
  T.safe_lag_spool (g.strips ι) p t

lemma walk_badge (p : Port B (Tray R ι)) :
    T.Walk (T.bath g ι + T.tag (g.badge p) 1)
      (fun i x y => (g.strips ι).Agree i x y ∧ p.get (g.chip x i) = p.get (g.chip y i)) :=
  T.walk_lag_spool (g.strips ι) p

variable [DecidableEq ι]

lemma tag_coord (j : ι) (t) :
    T.tag (g.badge (Port.coord (fun _ => Bead R) j)) t =
      T.tag (g.coord j) t := by rw [g.badge_coord, tag_pre]

lemma safe_coord (j : ι) (t) :
    (T.tag (g.coord j) t).pair (T.bath g ι) +
    (T.tag (g.coord j) (-t)).pair (T.bath g ι) = 0 := by
  rw [← tag_coord, ← tag_coord _ _ j (-t)]
  exact T.safe_badge ..

lemma walk_coord (j : ι) :
    T.Walk (T.bath g ι + T.tag (g.coord j) 1)
      (fun i x y => (g.strips ι).Agree i x y ∧ g.enc (x j) i = g.enc (y j) i) := by
  rw [← tag_coord]
  exact T.walk_badge _ _

end Thermal

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
