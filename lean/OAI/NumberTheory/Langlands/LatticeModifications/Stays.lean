module

public import OAI.NumberTheory.Langlands.LatticeModifications.SlotSplit
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyGrade
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Slot-bounded packets

`Pkt.Stays p A`: each of the graded generators used by packet `p`
has multi-degree supported on slots in `A`. No goodness/cleanliness
required. In particular we can tensor freely with a hat (purely
auxiliary, grade 0). Even wildly dirty packets, still well separated
in slots, admit the same *exact* slot splitting isomorphisms on
evaluation, given the vanishing hypotheses and exact separation
hypotheses on a token book. The splitting proof also applies to
*differences* of degrees, key for currying.

`Graded.SoloSlot` is the derived splitting property of the full algebra.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply PIT Filter
open scoped Ac

variable {A B : Finset ℕ}

namespace PIT.Grade

def Stays (g : Grade) (A : Finset ℕ) : Prop := ∀ t : Token, t.slot ∉ A → g t = 0

variable {g h : Grade}

lemma stays_zero : Stays 0 A := fun _ _ => rfl
lemma Stays.add (a : g.Stays A) (b : h.Stays A) : Stays (g + h) A :=
  fun t n => by rw [Pi.add_apply, a t n, b t n, add_zero]
lemma Stays.sub (a : g.Stays A) (b : h.Stays A) : Stays (g - h) A :=
  fun t n => by rw [Pi.sub_apply, a t n, b t n, sub_self]
lemma Stays.mono (a : g.Stays A) (s : A ⊆ B) : g.Stays B :=
  fun t n => a t (fun j => n (s j))

lemma stays_deg {T : Tokens} : Stays (deg T) A ↔ T.slots ⊆ A := by
  constructor
  · intro h s j
    obtain ⟨t, ht, rfl⟩ := Tokens.mem_slots.mp j
    by_contra n
    simpa only [deg, ite_eq_left ht, one_ne_zero] using h t n
  · intro s t n
    exact ite_eq_right (fun j => n (s (Tokens.slot_mem j)))

lemma Stays.of_sum (a : g.Stays A) (b : h.Stays B) (d : Disjoint A B)
    {W : Tokens} (e : IsDeg W (g + h)) : IsDeg W g := by
  obtain ⟨T, t, k⟩ := e
  refine ⟨Tokens.onSlots T A, (Finset.filter_subset _ _).trans t, ?_⟩
  ext i
  by_cases j : i.slot ∈ A
  · have h := congrFun k i
    rw [Pi.add_apply, b i (Finset.disjoint_left.mp d j), add_zero] at h
    rw [← h]
    simp [deg, Tokens.mem_onSlots, j]
  · rw [a i j]
    simp [deg, Tokens.mem_onSlots, j]

end PIT.Grade

variable {N : Ac.{0}}

namespace Graded
variable [Tensor N]

def SoloSlot (R : Graded N Grade) : Prop :=
  ∀ {A B : Finset ℕ}, Disjoint A B → ∀ {g h k : Grade}, g.Stays A → h.Stays B →
    ∀ e : g + h = k, (R.mul e).IsIso

lemma soloSlot {R : Graded N Grade} {W : Tokens} (ok : R.On W)
    (split : R.book.SlotSplit W) : R.SoloSlot := by
  intro A B d g h k a b e
  by_cases n : IsDeg W g ∧ IsDeg W h
  · rcases n with ⟨⟨X,x,rfl⟩,⟨Y,y,rfl⟩⟩
    have s : Disjoint (Tokens.slots X) (Tokens.slots Y) := d.mono (Grade.stays_deg.mp a) (Grade.stays_deg.mp b)
    have c : CatWords X Y (X ∪ Y) := ⟨Tokens.disjoint_of_slots s, rfl⟩
    have ek : k = deg (X ∪ Y) := e.symm.trans c.add
    cases ek.symm
    simpa only [book, dite_eq_left c.add] using split c (Finset.union_subset x y) s
  · have z : IsZeroA (R.v g ⊗ₒ R.v h) := by
      rcases not_and_or.mp n with n | n
      · exact (tRight _).map_isZero (ok _ n)
      · exact (tLeft _).map_isZero (ok _ n)
    have t : IsZeroA (R.v k) := by
      apply ok
      rw [← e]
      exact fun u => n ⟨a.of_sum b d u, b.of_sum a d.symm ((add_comm g h) ▸ u)⟩
    rw [z.eq_from (R.mul e)]
    exact (z.iso t).hom_isIso

end Graded

namespace Pkt

def Stays (p : Pkt N Grade) (A : Finset ℕ) : Prop :=
  ∀ j : p.idx, (p.term j).g.Stays A

variable {p q : Pkt N Grade}

lemma Stays.mono (a : p.Stays A) (s : A ⊆ B) : p.Stays B :=
  fun j => (a j).mono s

lemma stays_atom {g : Grade} (a : g.Stays A) (X : N) : (atom g X).Stays A :=
  fun _ => a

lemma stays_zero_grade (X : N) : (atom (G := Grade) 0 X).Stays A :=
  stays_atom Grade.stays_zero X

lemma stays_unit [Tensor N] : (unit N Grade).Stays A :=
  stays_zero_grade _

lemma Stays.mul [Tensor N] (a : p.Stays A) (b : q.Stays A) : (p.mul q).Stays A :=
  fun j => (a j.1).add (b j.2)

end Pkt

namespace PIT
variable {I : Type} {N : I → Ac.{0}} {U : UFrame I} {p q : Batch N}
  {K : I → Kit} {F : Face}

namespace Batch

def Stays (U : UFrame I) (p : Batch N) (A : Finset ℕ) : Prop :=
  ∀ᶠ i in U.f, (p i).Stays A

lemma Stays.mono (a : p.Stays U A) (s : A ⊆ B) : p.Stays U B :=
  Eventually.mono a fun _ h => h.mono s

lemma stays_pure (X : ∀ i, N i) : (pure X).Stays U A :=
  Eventually.of_forall fun _ => Pkt.stays_zero_grade _

lemma stays_word {w : I → Tokens} (h : Allowed U K F w) (X : ∀ i, N i) :
    (word w X).Stays U F.slots :=
  h.fits.mono fun _ t => Pkt.stays_atom (Grade.stays_deg.mpr t.slots) _

lemma Clean.stays (a : p.Clean U) (h : Allowed U K F p.use) : p.Stays U F.slots := by
  filter_upwards [a, h.fits] with i hi t j
  rw [← hi j]
  exact Grade.stays_deg.mpr ((Tokens.slots_mono (p.subset_use i j)).trans t.slots)

variable [∀ i, Tensor (N i)]

lemma stays_unit : (unit N).Stays U A :=
  Eventually.of_forall fun _ => Pkt.stays_unit

lemma Stays.mul (a : p.Stays U A) (b : q.Stays U A) : (p.mul q).Stays U A :=
  (Eventually.and a b).mono fun _ h => h.1.mul h.2

end Batch

lemma Clear.stays {D : Type} {p : Sheet N D} {s : Station I} (a : Clear s p) :
    p.box.Stays s.U s.F.slots :=
  a.clean.stays a.allowed

def Machine.SoloSlot (M : Machine I) (U : UFrame I) : Prop :=
  ∀ᶠ i in U.f, (M.R i).SoloSlot

end PIT

end OAI.NumberTheory.Langlands.LatticeModifications
