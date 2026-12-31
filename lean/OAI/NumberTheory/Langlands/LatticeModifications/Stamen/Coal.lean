module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Kiln
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Strand
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Joined
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Plain singletons at a kiln -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Iris Sponge Sweep Cuisine Supply Filter Spin Bench
open scoped Ac Topology

variable {I C : Type} {M : Machine I} {s : Station I} {l q : Lamps M}
  {m : I → Marker} {x y : Qty} {a b : ℝ} {X Y : Batch M.N}

lemma Strand.coal {A : I → Tokens} (z : Strand s x A m) {E : Battery M}
    (h : Tendsto (fun i => s.unit m i * (M.bench i).rank (E i)) s.U.f (𝓝 a)) :
    Coal M s m x a (post A E) :=
  ⟨⟨_,z.toAmber,⟨fun _ => ⟨(),fun _ => rfl,rfl⟩⟩⟩,⟨_,z.swell E h⟩⟩

lemma coal (M : Machine I) (stock : WellStocked s.U s.K s.F) (hx : s.F.White x)
    (h : Final s m) (ha : 0 ≤ a) :
    ∃ X, Coal M s m x a X := by
  obtain ⟨_,z⟩ := strand stock hx h
  obtain ⟨_,e⟩ := spool M s m ha
  exact ⟨_,z.coal e⟩

lemma Coal.mass (h : Coal M s m x a X) {A} (f : Labels M A X) :
    Tendsto (fun i => s.unit m i * (M.bench i).rank (f i).aux) s.U.f (𝓝 a) := by
  obtain ⟨_,x⟩ := h.swell
  refine x.mass.congr fun i => ?_
  rw [mul_comm]
  congr 1
  unfold PIT.weight
  rw [Fintype.sum_eq_single (f i).j (fun j ne => (ne ((f i).only j)).elim)]

lemma swell_nonneg {u} (x : Swell M s x X u m a) : 0 ≤ a :=
  ge_of_tendsto x.mass (.of_forall fun i => mul_nonneg (weight_nonneg ..) ((s.s i).unit_pos _).le)

variable [Serre.Available.{0}] {S T : Finset ℕ} {L R : Qty → ℝ} (D : Kiln s S T q L R)

include D

lemma Kiln.join (mark : ∀ᶠ i in s.U.f, (m i).For s.F ∧ s.Gate (m i)) {u v}
    (l : Swell M (s.onSlots S) x X u (Slots.markers m S) a)
    (r : Swell M (s.onSlots T) y Y v (Slots.markers m T) b) :
    Swell M s (x+y) (X.mul Y) (u+v) m (a*b) :=
  join_swell D.bisects D.pad D.ne D.ne' (mark.mono fun _ h => h.1.1) l r

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
