module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Red
public import OAI.NumberTheory.Langlands.After
import OAI.NumberTheory.Langlands.LatticeModifications.ReverseIff

/-! # Modifying lattices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {p : ℕ} [Fact p.Prime] {n r : ℕ} {E : Type}
variable {R S : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
  [CommRing S] [ZeroCast S p] [PerfectRing S p]

namespace Lat

/-- Modify downward according to a quotient of the reduction. -/
def modify (L : Lat p n R) (q : QuotientPoint R L.Red r) : Lat p n R :=
  L.after (isModification_modify q (leg_p p R))

variable {L M : Lat p n R} (q : QuotientPoint R L.Red r)

lemma modify_sub : (L.modify q).sub = _root_.OAI.NumberTheory.Langlands.LatticeModifications.modify q := rfl

lemma mem_modify (x : L.sub) :
    x.val ∈ (L.modify q).sub ↔ L.red x ∈ q.kernel :=
  _root_.OAI.NumberTheory.Langlands.LatticeModifications.mem_modify q x

lemma down_modify : Down r L (L.modify q) :=
  isModification_modify q (leg_p p R)

lemma point_modify : (down_modify q).point = q :=
  _root_.OAI.NumberTheory.Langlands.LatticeModifications.point_modify q (leg_p p R)

lemma modify_point (h : Down r L M) : L.modify h.point = M :=
  sub_injective (h.modify_point (leg_p p R))

lemma Move.act_modify {f : R →+* S} (u : Move p n f)
    {L' : Lat p n S} (hl : u.act L = L') :
    u.act (L.modify q) = L'.modify (q.map (u.isBC_redMap hl)) := by
  subst L'
  have h := u.down (down_modify q)
  have e := u.point_down (down_modify q) h rfl rfl
  rw [point_modify] at e
  rw [← e, modify_point]

lemma down_zero : Down 0 L M ↔ L = M :=
  (isModification_zero (leg_p ..)).trans sub_injective.eq_iff

lemma down_reverse (h : r ≤ n) :
    Down (n-r) M (shrinkBy 1 L) ↔ Down r L M := by
  unfold Down
  rw [← shift_sub, Inverts.shift_one]
  exact isModification_reverse_iff (leg_p ..) (inverts_p ..) L.rank M.rank h

lemma down_full : Down n L M ↔ M = shrinkBy 1 L := by
  rw [← down_reverse le_rfl, Nat.sub_self, down_zero]

end Lat

namespace Step

/-- Quotient rank parameter at the source. -/
def grRank (s : Step n E) := if s.down then s.rank else n - s.rank

lemma grRank_le (s : Step n E) : s.grRank ≤ n :=
  by unfold grRank; split; exact s.rank_le; exact Nat.sub_le ..

lemma dim_gr (s : Step n E) : s.grRank * (n - s.grRank) = s.dim := by
  unfold grRank
  split
  · rfl
  · rw [Nat.sub_sub_self s.rank_le, mul_comm]; rfl

/-- Exponent used to turn the step into a downward modification. -/
def grShift (s : Step n E) : ℤ := if s.down then 0 else 1

end Step

namespace Lats

variable {s : Step n E} {x y : Lats p n E R}

lemma edge_iff :
    Edge s x y ↔ Lat.Down s.grRank (x s.factor) (shrinkBy s.grShift (y s.factor)) ∧
      ∀ i ≠ s.factor, x i = y i := by
  unfold Step.grRank Step.grShift
  cases hs : s.down
  · simp [Lat.down_reverse s.rank_le]
    exact ⟨fun h ↦ ⟨h.up hs,h.inactive⟩, fun h ↦ ⟨by rw [hs]; exact h.1, h.2⟩⟩
  · simp
    exact ⟨fun h ↦ ⟨h.down hs,h.inactive⟩, fun h ↦ ⟨by rw [hs]; exact h.1, h.2⟩⟩

open scoped Classical in
/-- Step modification. -/
def modify (x : Lats p n E R) (s : Step n E)
    (q : QuotientPoint R (x s.factor).Red s.grRank) : Lats p n E R :=
  Function.update x s.factor (shrinkBy (-s.grShift) ((x s.factor).modify q))

variable (q : QuotientPoint R (x s.factor).Red s.grRank)

lemma modify_factor :
    shrinkBy s.grShift (modify x s q s.factor) = (x s.factor).modify q := by
  simp [modify, ← shrinkBy_add]

lemma modify_other {i} (hi : i ≠ s.factor) : modify x s q i = x i := by
  simp [modify, hi]

lemma edge_modify : Edge s x (modify x s q) := by
  rw [edge_iff, modify_factor]
  exact ⟨Lat.down_modify q, fun _ hi ↦ (modify_other q hi).symm⟩

/-- Parameter of a step. -/
def Edge.point (h : Edge s x y) : QuotientPoint R (x s.factor).Red s.grRank :=
  (edge_iff.mp h).1.point

lemma modify_point (h : Edge s x y) : modify x s h.point = y := by
  funext i
  by_cases hi : i = s.factor
  · subst i
    have e : shrinkBy s.grShift (modify x s h.point s.factor) =
        shrinkBy s.grShift (y s.factor) :=
      (modify_factor _).trans (Lat.modify_point (edge_iff.mp h).1)
    simpa only [← shrinkBy_add, neg_add_cancel, shrinkBy_zero]
      using congrArg (shrinkBy (-s.grShift)) e
  · rw [modify_other _ hi, h.inactive i hi]

lemma point_modify : (edge_modify q).point = q := by
  apply QuotientPoint.ext
  change stepKernel WittVector.constantCoeff (x s.factor).sub
    (shrinkBy s.grShift (modify x s q s.factor)).sub = _
  rw [modify_factor]
  exact stepKernel_modify q (leg_p p R)

variable {f : R →+* S} (u : E → Lat.Move p n f)

omit [ZeroCast R p] [PerfectRing R p] in
lemma Edge.move (h : Edge s x y) :
    Edge s (fun i ↦ (u i).act (x i)) (fun i ↦ (u i).act (y i)) :=
  h.map _ (fun _ i _ _ h ↦ (u i).down h)

lemma Edge.point_move (h : Edge s x y) {x' y' : Lats p n E S} (h' : Edge s x' y')
    (hx : ∀ i, (u i).act (x i) = x' i) (hy : ∀ i, (u i).act (y i) = y' i) :
    h'.point = h.point.map ((u s.factor).isBC_redMap (hx s.factor)) :=
  (u s.factor).point_down (edge_iff.mp h).1 (edge_iff.mp h').1 (hx s.factor)
    (by rw [Lat.Move.act_shrink, hy])

lemma move_modify {x' : Lats p n E S} (hx : ∀ i, (u i).act (x i) = x' i) :
    (fun i ↦ (u i).act (modify x s q i)) =
      modify x' s (q.map ((u s.factor).isBC_redMap (hx s.factor))) := by
  obtain rfl : x' = _ := (funext hx).symm
  have h := (edge_modify q).move u
  have e := (edge_modify q).point_move u h hx (fun _ ↦ rfl)
  rw [point_modify] at e
  rw [← e, modify_point]

end Lats
end OAI.NumberTheory.Langlands.LatticeModifications
