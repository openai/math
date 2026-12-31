module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Endgame

/-!
# Exclude block or reserve expense
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] {Q : Quest t R}
  (a : Tune Q)

/-- Reserve expense test. -/
def steep (A) := (a.tax none A (spanLen A-Q.jump/4)).yes

variable {A : a.Sub} {x : a.scene.F}

/-- Reserve expense is impossible for horizontal subbands. -/
lemma no_steep [Nontrivial R] (h : A ≤ block (active a.c.l)) (w : Q.r+2+Q.jump ≤ spanLen A)
    (f : a.scene.Horiz x) (le : x ≤ a.floor) (cap : x ≤ a.steep A) : x = ⊥ := by
  by_contra ne
  obtain ⟨y,c,s,n⟩ := a.erase f le cap ne
    (fun p _ => ((a.soloX _ _).neg.comm (a.soloX _ _) (by simp)).1)
  let b : a.Bill := ⟨fun p => Option.elim p A (fun _ => ⊥), fun _ => bot_le, h,
    fun p => Option.elim p (spanLen A-Q.jump/4) (fun _ => 0)⟩
  apply n
  apply c.endgame (b:=b)
  · intro p
    cases p with
    | none => exact s
    | some p => exact le_top.trans_eq (a.tax_zero _).symm
  · simpa [b,Bill.U,Bill.W,due] using a.gain_reserve w

open Classical

variable {a}

lemma due_block {f : a.Player → ℝ} (s : Finset a.Main) (t : ℝ)
    (n : f none = 0) (h : ∀ p, f (some p) = if p ∈ s then t else 0) :
    a.due f = s.card*t := by
  let := Fintype.ofFinite a.Main
  simp only [due,n,h,mul_zero,add_zero,finsum_eq_sum_of_fintype,
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
    nsmul_eq_mul]

variable (a)

/-- One block expense. -/
structure Hazard where
  A : a.Sub
  sub : A ≤ a.work
  cost : Q.jump ≤ spanLen A
  s : Finset a.Main
  many : s.card = a.L

namespace Hazard

variable {a} (h : a.Hazard)

def slack := spanLen h.A - 6*a.e

def test (p : a.Main) := a.tax (some p) h.A h.slack

lemma net : Event.Net (fun p : h.s => h.test p) :=
  Event.Net.of_pair fun _ _ ne =>
    (a.soloX _ _).comm (a.soloX _ _) (fun t => ne (Subtype.ext (Option.some.inj t)))

def event := h.net.whole

lemma le_iff : x ≤ h.event.yes ↔ ∀ p ∈ h.s, x ≤ (h.test p).yes :=
  le_knot.trans Subtype.forall

lemma flat : a.scene.Flat h.event :=
  Series.flat_whole _ (fun _ => a.flatX ..)

lemma low (p z) : (a.lowGrade p z).Comm h.event :=
  (h.net.comm (fun _ => (a.low_X p h.sub ..).symm)).symm

lemma proj (c : a.Clear x) : a.Clear (h.event.proj x) :=
  c.proj h.flat (h.net.splits fun _ => a.X_guard _ h.sub)
    (fun _ _ => h.net.splits fun _ => (a.X_clean _ h.sub ..).1)

lemma comm (g : a.Hazard) (d : Disjoint h.s g.s) : h.event.Comm g.event := by
  refine h.net.comm fun p => (g.net.comm fun q => ?_).symm
  refine (a.soloX _ _).comm (a.soloX _ _) (fun t => Finset.disjoint_left.mp d p.property ?_)
  rw [← Option.some.inj t]
  exact q.property

lemma impossible [Nontrivial R] (c : a.Clear x) (k : x ≤ h.event.yes) : x = ⊥ := by
  let b : a.Bill :=
    { area := fun p => p.elim ⊥ (fun q => if q ∈ h.s then h.A else ⊥)
      tip := fun p => p.elim 0 (fun q => if q ∈ h.s then h.slack else 0)
      here := by intro p; rw [Option.elim_some]; split; exact h.sub; exact bot_le
      there := bot_le }
  apply c.endgame (b:=b)
  · rintro (_|p)
    · exact le_top.trans_eq (a.tax_zero _).symm
    · dsimp [b]
      split
      next m => exact h.le_iff.mp k p m
      rw [a.tax_zero]
      exact le_top
  · rw [Bill.U,Bill.W,due_block h.s h.slack rfl (fun _ => rfl),
      due_block h.s (spanLen h.A) (by simp [b]), h.many]
    · exact a.gain_main h.cost
    · intro p; dsimp [b]; split <;> simp

end Hazard

variable [Nontrivial R]

/-- Union of block hazards misses every horizontal band in the floor. -/
lemma dry (f : a.scene.Horiz x) (le : x ≤ a.floor)
    {I : Type} [Finite I] (h : I → a.Hazard) (d : Pairwise (fun i j => Disjoint (h i).s (h j).s)) :
    Disjoint x (pile (fun i => (h i).event.yes)) := by
  rw [disjoint_iff]
  by_contra ne
  obtain ⟨y,c,k,n⟩ := a.erase
    (f.inf (Series.horiz_pile fun i => (h i).flat.1))
    (inf_le_left.trans le) inf_le_right ne (fun p z => Event.splits_pile fun i => ((h i).low p z).1)
  have net : Event.Net (fun i => (h i).event) :=
    Event.Net.of_pair fun i _ e => (h i).comm _ (d e)
  obtain ⟨i,m⟩ := net.pick k n
  exact m ((h i).impossible ((h i).proj c) inf_le_right)

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
