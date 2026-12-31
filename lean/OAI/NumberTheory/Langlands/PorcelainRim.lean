module

public import OAI.NumberTheory.Langlands.AFSq

/-!
# Subquotient matching and clearance

Small tools to transport packets of claims (upper/lower cuts) and
compare their reader arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z X' Y' : C}

namespace Sq

variable (q : Sq X Y) (r : Sq X' Y')

/-- Side of a window, indexed as in `PIT` receipts: false=hi, true=lo. -/
def rim : Bool → Sb X
  | false => q.hi
  | true => q.lo

theorem rim_false : q.rim false = q.hi := rfl

theorem rim_true : q.rim true = q.lo := rfl

theorem rim_seq (p : Sq Y Z) (b) :
    (q.seq p).rim b = q.pull (p.rim b) := by
  cases b
  · exact seq_hi _ _
  · exact seq_lo _ _

/-- Windows match over an isomorphism of ambient objects. -/
def MatchesOver (e : IsoA X X') : Prop :=
  ∀ b, e.hom.push (q.rim b) = r.rim b

variable {q r} {e : IsoA X X'}

namespace MatchesOver

variable (h : q.MatchesOver r e)

def iso : IsoA Y Y' := q.iso r e (h true) (h false)

theorem square : q.Square r e.hom h.iso.hom :=
  square_iso ..

theorem symm (h : q.MatchesOver r e) : r.MatchesOver q e.symm := by
  intro b
  change e.inv.push _ = _
  rw [← h b, ← Mor.seq_push, e.hom_inv, Mor.aid_push]

theorem square_inv : r.Square q e.inv h.iso.inv := by
  have k : h.iso.hom ≫ₐ h.symm.iso.hom = aid _ := by
    apply (h.square.seq h.symm.square).unique
    change q.Square q (e.hom ≫ₐ e.inv) (aid _)
    rw [e.hom_inv]
    exact q.square_aid
  have eq : h.iso.inv = h.symm.iso.hom := by
    calc
      _ = h.iso.inv ≫ₐ h.iso.hom ≫ₐ h.symm.iso.hom := by rw [k, Mor.seq_aid]
      _ = _ := by rw [← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]
  rw [eq]
  exact h.symm.square

end MatchesOver

namespace Square

variable {f f' : Mor X X'} {g g' : Mor Y Y'}

/-- Criterion for a reader arrow to vanish. -/
theorem clear_low (h : q.Square r f g) :
    g = 0 ↔ f.push q.hi ≤ r.lo := by
  have l := h.push_le_iff (U := ⊤) (U' := ⊥)
  rw [Sq.pull_top, Sq.pull_bot, Mor.push_top, ← Mor.ker_aid,
    Mor.range_le_ker_iff, Mor.seq_aid] at l
  exact l

/-- Comparing two arrows on ambient objects modulo target low. -/
theorem diff_clear_low (h : q.Square r f g) (k : q.Square r f' g') :
    g = g' ↔ (f - f').push q.hi ≤ r.lo := by
  simpa only [← sub_eq_add_neg, sub_eq_zero] using (h.add k.neg).clear_low

end Square
end Sq

theorem AF.Exact.rim {D : Ac} [Abel D] {F : AF C D}
    (h : F.Exact) (q : Sq X Y) (b) :
    (h.sq q).rim b = F.sub (q.rim b) := by
  cases b
  · exact h.sq_hi q
  · exact h.sq_lo q

namespace Sq

/-- Ratio-matching hinge over a not-necessarily-isomorphic ambient
operator. -/
structure Hinge (q : Sq X Y) (r : Sq X' Y') (f : Mor X X') : Prop where
  at_lo : f.pull r.lo ⊓ q.hi = q.lo
  at_hi : f.push q.hi ⊔ r.lo = r.hi

variable {q : Sq X Y} {r : Sq X' Y'} {f : Mor X X'}

theorem Hinge.carries (h : q.Hinge r f) : q.Carries r f where
  lo := by
    rw [Mor.push_le_iff, ← h.at_lo]
    exact inf_le_left
  hi := by rw [← h.at_hi]; exact le_sup_left

def Hinge.iso (h : q.Hinge r f) : IsoA Y Y' :=
  let s := h.carries.square
  ((s.monic_iff.mpr h.at_lo).isIso (s.epic_iff.mpr h.at_hi)).iso

theorem Hinge.square (h : q.Hinge r f) : q.Square r f h.iso.hom :=
  h.carries.square

theorem Square.hinge_of_iso {e : IsoA Y Y'} (s : q.Square r f e.hom) :
    q.Hinge r f where
  at_lo := s.monic_iff.mp e.hom_monic
  at_hi := s.epic_iff.mp e.hom_epic

theorem MatchesOver.hinge {e : IsoA X X'} (h : q.MatchesOver r e) :
    q.Hinge r e.hom :=
  h.square.hinge_of_iso
