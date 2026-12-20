module
public import OAI.NumberTheory.ShaFiniteness.Jets.Turn
public import OAI.NumberTheory.ShaFiniteness.Jets.Sides
import OAI.NumberTheory.ShaFiniteness.FS.RankOp

/-!
## Lifting auxiliary matrices from finite comparisons

Both for paths (at ordinary terms) and for endpoints (at the
distinguished term), the low rank survives passage to the full
spectator. We take the auxiliary pole-moving patch at a sufficiently
large *standard* dyadic length, which divides the station jet length.
So the estimates in `Sides` suffice, even though not uniform in that
auxiliary length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets
open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

/-- Auxiliary dyadic length. -/
def patchLength (u : Param) := upDy ((tiny u)⁻¹)

lemma patchLength_dvd {n k : ℕˢ} {x : ℝ} (h : Sized n k x) (u : Param) :
    std (patchLength u) ∣ k := by
  apply (PowTwo.std (upDySpec _).2.1).dvd h.dyadic
  have e : std ((patchLength u : ℕ):ℝ) ≤ (k : ℝˢ) := by trop [h.large]
  standardize with e
  exact_mod_cast e

lemma patchLength_le {u : Param} {a b : ℕ} (h : a * patchLength u ≤ b) :
    (a : ℝ) / b ≤ tiny u := by
  have h₀ : 0 < tiny u := by money only
  have hp : (tiny u)⁻¹ ≤ patchLength u := (upDySpec _).2.2.1
  rcases b.eq_zero_or_pos with rfl|hb
  · simpa using h₀.le
  have h' : (a:ℝ) * patchLength u ≤ b := by exact_mod_cast h
  money only [h',hb,hp]

namespace Workshop
variable {E : Geo} {u : Param} {M : Type} {D : ActData E u} {s : ℝ}
    (W : Workshop D s) (l : Layout u M) (S : Switch D.arena M) (i : u.Index)

section
variable {A : Obj.{0}} [HIdx A] {p : HP D.S A} {B : HMatrix A A D.K}

@[internal] def short (u : Param) {K : Type} [Field K] (B : HMatrix A A K) : Prop :=
  ★ᵢ[A](B.rank * patchLength u ≤ Fintype.card A)

lemma turn_low (h : short u B) (r : (mount D.script p B).Rat D.n) :
    Low D.n (tiny u) (W.turn l S i (mount D.script p B)) := by
  refine ⟨_,_,_,(W.bend_inv_good l S i).rat,r,(W.bend_good l S i).rat,mount_pure,?_,rfl⟩
  rw [mount_apply,Op.rank_inflate]
  refine ((Op.rank_hasSt _).le (HasSt.of_std _)).mpr (.of_le ?_)
  have e : (Op.ofMatrix B : Op A D.K Gate).matrix = B := Op.matrix_ofMatrix B
  standardize with h e
  rw [e,Nat.card_eq_fintype_card]
  exact patchLength_le h

lemma mount_plain {a : ℝˢ} (h : HTag B a) (hu : ★ᵢ[A](IsUnit B)) (ha : a ≼ (D.n:ℝˢ)) :
    Plain D.n p (mount D.script p B) := by
  refine ⟨mount_on,mount_pure,h.rat ha p,?_⟩
  apply IsUnit.map
  rw [isUnit_iff_exists]
  standardize with hu
  exact isUnit_iff_exists.mp hu

end

lemma both_on (B) : OnPort W.port (mount D.script (W.both i) B) := by
  obtain ⟨p,hp⟩ := W.both_inside i
  rw [hp]
  exact OnPort.larger mount_on

lemma both_ne {B} {x y g} (h : (mount D.script (W.both i) B).coeff x y g ≠ 0) :
    B (ipair (W.station i x) (W.probe x)) (ipair (W.station i y) (W.probe y)) ≠ 0 := by
  rw [mount_coeff h,both_apply,both_apply] at h
  exact h

abbrev LeafOp (D : ActData E u) (s : ℝ) (i : u.Index) :=
  HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K

@[internal] def sided {i} (B : LeafOp D s i) : Prop :=
  ★(∀ x y, B x y ≠ 0 → edge x y)

lemma sided_turn {B : LeafOp D s i} (hb : sided B) :
    W.turn l S i (mount D.script (W.both i) B) = mount D.script (W.both i) B := by
  refine W.turn_fixed l S i mount_pure (fun _ _ _ h => ?_)
  have k := W.both_ne i h
  standardize with hb k
  exact (hb _ _ k).1

lemma sided_tri {B : LeafOp D s i} (hb : sided B) :
    Tri W (mount D.script (W.both i) B) := by
  intro x y g h
  have k := W.both_ne i h
  standardize with hb k
  exact (hb _ _ k).2

end Workshop
end OAI.NumberTheory.ShaFiniteness.Jets
