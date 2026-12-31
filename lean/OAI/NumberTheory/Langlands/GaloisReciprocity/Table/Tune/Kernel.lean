module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Audience

/-!
# Reserve projections preserve reading kernels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] [Nontrivial R] {Q : Quest t R}
  (a : Tune Q)

def slice (x : a.scene.F) : a.hall.F :=
  ⟨a.hall.full ⊓ x, show _ ≤ a.hall.full from inf_le_left⟩

/-- Null projection test. The projection need not preserve full, but projected
atoms still fall into their respective detector beds, independently there
inside a new horizontal cut in the floor. -/
lemma kernel {e} (f : a.scene.Flat e) (k : ∀ v, e.Splits (a.bed v)) :
    a.crowd.Splits (a.slice e.no) := by
  have h : a.scene.Horiz (e.proj a.hall.full) := f.proj a.hall.horiz
  have l : e.proj a.hall.full ≤ a.floor :=
    (e.proj_mono a.full_floor).trans (Event.splits_pile k).proj_le
  have m (v) : e.proj (a.crowd.atom v).val ≤ a.bed v :=
    (e.proj_mono (a.crowd_bed v)).trans (k v).proj_le
  apply Label.splits_atoms
  intro v
  let g := a.crowd.ev {v}
  let x := g.proj (a.slice e.no)
  refine Event.splits_iff.mpr (show x.val ≤ (a.slice e.no).val from
    le_inf x.property (Event.proj_dead.mp ?_))
  refine le_bot_iff.mp ((a.overlap_disj h l false v) (e.proj_mono x.property) (le_inf ?_ ?_))
  · have u : x.val ≤ (a.crowd.atom v).val := inf_le_right
    exact ((e.proj_mono u).trans (m v)).trans (a.bed_pos ..)

  · have u : x.val ≤ e.no ⊔ (a.crowd.cell ({v} : Set Q.Row)ᶜ).val :=
      inf_le_left.trans (sup_le_sup inf_le_right le_rfl)
    refine (e.proj_mono u).trans ?_
    rw [Event.proj_sup,Event.proj_dead.mpr le_rfl,bot_sup_eq,Event.proj_le,Label.cell_val_le]
    intro w n
    exact Event.proj_le.mp ((m w).trans (a.bed_neg _ n))

lemma slice_split {e} (f : a.scene.Flat e) (k : ∀ v, e.Splits (a.bed v))
    {x} (s : a.crowd.Splits x) {y : a.hall.F} (z : y.val = x.val ⊓ e.yes) :
    a.crowd.Splits y := by
  have r : y = x ⊓ a.slice e.yes :=
    Subtype.ext (z.trans (show _ = x.val ⊓ (a.hall.full ⊓ e.yes) by
      rw [← inf_assoc, inf_eq_left.mpr (show x.val ≤ a.hall.full from x.property)]))
  rw [r]
  exact s.inf (a.kernel f.flip (fun _ => (k _).compl))

lemma full_peg : a.hall.full ≤ a.peg none := by
  change (⊤ : a.hall.F).val ≤ _
  rw [← a.crowd.cell_univ, Label.cell_val_le]
  exact fun _ _ => (a.crowd_note ..).trans (a.note_peg ..)

/-- High event (units q). -/
def tankHi (s) := a.ask (a.secret none) (a.temp s)

def tankLo (s) := a.ask (-a.secret none) (a.temp (-(s+a.e*a.n)))

section
omit [Nontrivial R]

lemma high_bed (s v) : (a.tankHi s).Splits (a.bed v) :=
  (Event.splits_knot fun _ => (a.soloH none).note (by simp) v).inf
    (a.ask_comm (fun i => (a.sharp i _).H)).1

lemma low_bed (s v) : (a.tankLo s).Splits (a.bed v) :=
  (Event.splits_knot fun _ => (a.soloH none).neg.note (by simp) v).inf
    (a.ask_comm (fun i => (a.sharp i _).H.flip_left)).1

lemma low_peg (s) : (a.tankLo s).Splits (a.peg none) :=
  a.peg_splits fun i A _ => ((a.sharp i _).sound.H_comm A).flip_left

lemma tank_cut {x} (n : x ≠ ⊥) :
    ∃ s, (a.tankLo s).proj (x ⊓ (a.tankHi s).yes) ≠ ⊥ := by
  refine a.cut_window (v:=Q.r*a.n) (P:=a.secret none) (fun i => ?_) n
    (mul_pos a.ep (by exact_mod_cast a.np))
  rw [temp,mul_assoc]
  exact (a.sharp i _).sound.H_bell

def line (v : Q.Row) : a.Sub := R ∙ (nib .z + wav (a.row v))

def lit (v) := a.see fun i =>
  (a.C i none).hot (a.unit i none) (a.line v) (a.heat none (2*a.e) i)

lemma lit_flat (v) : a.scene.Horiz (a.lit v) :=
  a.see_flat (fun i => (a.sharp i none).play.X _ (.inl ⟨_,rfl⟩))

end

lemma listen_tank (s v) :
    (a.tankLo s).proj (a.note none v ⊓ (a.tankHi s).yes) ≤ a.lit v := by
  refine a.zoom.monotone fun i => ?_
  let q := a.unit i none
  let C := a.C i none
  change ((a.trial i none v ⊓ C.H.pos.ge (a.temp s i))
    ⊔ C.H.pos.gt (-a.temp (-(s+a.e*a.n)) i)) ⊓
      C.H.neg.ge (a.temp (-(s+a.e*a.n)) i) ≤ _
  rw [show a.temp (-(s+a.e*a.n)) i = -(a.temp s i + a.e*q) by
    unfold q temp; rw [unit]; ring, neg_neg]
  have w := (a.sharp i none).sound.window (d:=a.e*q) (a.row v) (a.temp s i) (a.e*q)
  rw [show a.e*q+a.e*q = 2*a.e*q by ring] at w
  exact (inf_le_inf (sup_le_sup (inf_le_inf inf_le_right le_rfl) le_rfl) le_rfl).trans w

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
