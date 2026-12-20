module
public import OAI.NumberTheory.RankCircuits.Flags.Envelope
public import OAI.NumberTheory.RankCircuits.Flags.MeanValue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena

open NSA Dynamo

set_option synthInstance.maxSize 4096

variable {g : Scale} {A B : Arena g} {V : A.Obj} {W : B.Obj}

/-- Paired tariffs. Any ticket, whether free or paid, gets you between
arenas with no loss of geometry relative to other ticket holders. -/
structure Track (V : A.Obj) (W : B.Obj) where
  Ticket : V.Pt → W.Pt → g.R → Prop
  nonneg {x y c} : Ticket x y c → 0 ≤ c
  zero : Ticket 0 0 0
  shift {x y c} : Ticket x y c → ∀ a, Ticket (x.shift a) (y.shift a) c
  add {x y c x' y' d} : Ticket x y c → Ticket x' y' d →
    ∃ b, Ticket (x + x') (y + y') b ∧ b ≤ c+d
  scale {x y c} : Ticket x y c → ∀ {a : g.R}, 0 < a → Ticket (a • x) (a • y) (a*c)
  sort {x y c x' y' d} : Ticket x y c → Ticket x' y' d →
    ∃ b e, Ticket (x ⊓ x') (y ⊓ y') b ∧ Ticket (x ⊔ x') (y ⊔ y') e ∧ b+e ≤ c+d
  owe_zero {x y c x' y' d} : Ticket x y c → Ticket x' y' d →
    x.owe x' 0 = y.owe y' 0

namespace Track

variable (t : Track V W)

abbrev Link (x y) := t.Ticket x y 0

theorem const (a) : t.Link (V.const a) (W.const a) := by
  simpa using t.shift t.zero a

def symm : Track W V where
  Ticket y x := t.Ticket x y
  nonneg := t.nonneg
  zero := t.zero
  shift := t.shift
  add := t.add
  scale := t.scale
  sort := t.sort
  owe_zero h k := (t.owe_zero h k).symm

@[simp] theorem symm_symm : t.symm.symm = t := rfl
theorem ticket_symm {x y c} : t.symm.Ticket y x c ↔ t.Ticket x y c := Iff.rfl

variable {t} {x x' : V.Pt} {y y' : W.Pt} {c c' : g.R}

namespace Ticket
variable (h : t.Ticket x y c) (k : t.Ticket x' y' c')
include h

theorem flip : t.symm.Ticket y x c := h
theorem nonneg : 0 ≤ c := t.nonneg h
theorem shift (a) : t.Ticket (x.shift a) (y.shift a) c := t.shift h a

theorem scale {a : g.R} (p : 0 ≤ a) : t.Ticket (a • x) (a • y) (a*c) := by
  rcases p.eq_or_lt with rfl|p
  · simpa using t.zero
  · exact t.scale h p

include k

theorem seg {a : g.R} (p : 0 ≤ a) (q : a ≤ 1) :
    ∃ b, t.Ticket (x.seg x' a) (y.seg y' a) b ∧ b ≤ (1-a)*c+a*c' := by
  rw [x.seg_eq x' p q,y.seg_eq y' p q]
  exact t.add (h.scale (sub_nonneg.mpr q)) (k.scale p)

theorem owe (a) : x.owe x' a = y.owe y' a := by
  simpa [Pt.owe_shift] using t.owe_zero (h.shift a) k

theorem tail (a) : x.tail x' a = y.tail y' a := by
  apply le_antisymm <;> apply Pt.tail_le_of_owe_le <;> intro a _ <;> rw [h.owe k]

theorem d : x.d x' = y.d y' := by
  apply le_antisymm <;> apply Pt.d_le_of_owe_le <;> intro a _
  all_goals simp only [h.owe k,k.owe h,le_rfl]

theorem d₁ : x.d₁ x' = y.d₁ y' := by
  unfold Pt.d₁; rw [h.owe k,k.owe h]

theorem le_iff : x ≤ x' ↔ y ≤ y' := by
  simpa using (show x.owe x' 0 = 0 ↔ y.owe y' 0 = 0 by rw [h.owe k])

theorem eq_iff : x = x' ↔ y = y' := by rw [← Pt.d_eq_zero, h.d k, Pt.d_eq_zero]

omit k

theorem unique (k : t.Ticket x y' c') : y = y' := (h.eq_iff k).mp rfl

theorem box_iff (a) : x.box a ↔ y.box a :=
  and_congr ((t.const _).le_iff h) (h.le_iff (t.const _))

theorem norm : x.norm = y.norm := h.d t.zero

include k in
theorem pair : x.pair x' = y.pair y' := by
  cash [h.d k,h.norm,k.norm,x.d_sq x',y.d_sq y']

theorem tr : x.tr = y.tr := by simpa using h.pair (t.const 1)

end Ticket

theorem mass (t : Track V W) : V.mass = W.mass := by simpa using (t.const 1).tr

namespace Link
variable (h : t.Link x y) (k : t.Link x' y')
include h

theorem symm : t.symm.Link y x := h
theorem shift (a) : t.Link (x.shift a) (y.shift a) := t.shift h a

theorem smul (a : g.R) : t.Link (a • x) (a • y) := by
  rcases lt_or_ge 0 a with p|p
  · simpa using t.scale h p
  · rw [show a • x = 0 by flat x; cash, show a • y = 0 by flat y; cash]
    exact t.zero

include k

theorem add : t.Link (x + x') (y + y') := by
  obtain ⟨b,l,m⟩ := t.add h k
  rwa [show b = 0 by cash [l.nonneg]] at l

theorem seg (a : g.R) : t.Link (x.seg x' a) (y.seg y' a) := by
  unfold Pt.seg; exact (h.smul _).add (k.smul _)

private theorem lattice :
    t.Link (x ⊓ x') (y ⊓ y') ∧ t.Link (x ⊔ x') (y ⊔ y') := by
  obtain ⟨b,e,l,r,m⟩ := t.sort h k
  have : b = 0 ∧ e = 0 := by constructor <;> cash [l.nonneg,r.nonneg]
  rcases this with ⟨rfl,rfl⟩
  exact ⟨l,r⟩

theorem inf : t.Link (x ⊓ x') (y ⊓ y') := (lattice h k).1
theorem sup : t.Link (x ⊔ x') (y ⊔ y') := (lattice h k).2

omit k in
theorem clip (a) : t.Link (x.clip a) (y.clip a) :=
  (h.sup (t.const _)).inf (t.const _)

end Link
end Track
end OAI.NumberTheory.RankCircuits.Arena
