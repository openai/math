module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SeaBulk
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dyed
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Tonnage estimates

Costs summed over cargo. An ordinary plate comparison in a loaded
sea state gives aggregate zero defect (or a bound at a stated tolerance).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter Topology

variable {I : Type} {M : Machine I} {s : Station I} {d : Tonnage I}

local infixl:65 " ⋒ " => moreCargo

namespace Tonnage.Zero

variable {f g : I → ℝ}

theorem eps (h : d.Zero s f) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in s.U.f, f i ≤ ε * d.val i :=
  (h.eventually (ge_mem_nhds e)).mono fun i h => (div_le_iff₀ (d.pos i)).mp h

theorem of_eps (nf : ∀ i, 0 ≤ f i)
    (h : ∀ ε > 0, ∀ᶠ i in s.U.f, f i ≤ ε * d.val i) : d.Zero s f :=
  tendsto_order.mpr
    ⟨fun _ l => .of_forall fun _ => l.trans_le (div_nonneg (nf _) (d.pos _).le),
      fun _ l => (h _ (half_pos l)).mono fun i e =>
        lt_of_le_of_lt ((div_le_iff₀ (d.pos i)).mpr e) (half_lt_self l)⟩

theorem add (a : d.Zero s f) (b : d.Zero s g) : d.Zero s (fun i => f i + g i) := by
  simpa only [Zero, add_div, add_zero] using Tendsto.add a b

theorem sum {J : Type} [Fintype J] {f : J → I → ℝ} (h : ∀ j, d.Zero s (f j)) :
    d.Zero s (fun i => ∑ j, f j i) := by
  simpa [Zero, div_eq_mul_inv, Finset.sum_mul] using (tendsto_finsetSum Finset.univ (fun j _ => h j))

theorem down (h : d.Zero s f) (nn : ∀ i, 0 ≤ g i)
    (e : ∀ᶠ i in s.U.f, g i ≤ f i) : d.Zero s g :=
  squeeze_zero' (.of_forall fun _ => div_nonneg (nn _) (d.pos _).le)
    (e.mono fun _ l => div_le_div_of_nonneg_right l (d.pos _).le) h

end Tonnage.Zero

namespace RigSkiff

variable {a : RigSkiff M} {C Z : I → Tokens} {x w : Qty}

/-- Sum with ballast weights. -/
def total (a : RigSkiff M) (i : I) (f : Tokens → ℝ) :=
  ∑ j, f (a.cargo i j) * (M.bench i).rank (a.ballast i j)

theorem total_bound {f : I → Tokens → ℝ} {δ : ℝ}
    (h : ∀ (W : I → Tokens) k, Picks s.U (fun i j => (a.cargo i j, a.mark i j))
      (fun i => (W i,k i)) → ∀ᶠ i in s.U.f, f i (W i) ≤ δ * s.unit k i) :
    ∀ᶠ i in s.U.f, a.total i (f i) ≤ δ * a.mass i s := by
  have t := Picks.transfer (U := s.U) (fun i j => (a.cargo i j,a.mark i j))
    (fun i g => f i g.1 ≤ δ * (s.s i).unit g.2) (fun g => h (fun i => (g i).1) _)
  filter_upwards [t] with i t
  rw [mass, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_comm ((M.bench i).rank _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (t _) ((M.bench i).rank_nonneg _)

theorem Out.room (h : a.Out s d C x) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in s.U.f, a.mass i s ≤ K * d.val i := by
  obtain ⟨K,t⟩ := h.bound
  exact ⟨max 1 K, zero_lt_one.trans_le (le_max_left ..), t.mono fun i k =>
    k.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (d.pos _).le)⟩

theorem Out.pay (h : a.Out s d C x) {e : I → ℝ}
    (f : I → Tokens → ℝ) (nn : ∀ i, 0 ≤ e i)
    (k : ∀ (W : I → Tokens) m, Picks s.U (fun i j => (a.cargo i j, a.mark i j))
        (fun i => (W i,m i)) →
      Tendsto (fun i => f i (W i) / s.unit m i) s.U.f (𝓝 0))
    (eq : ∀ i, e i = a.total i (f i)) :
    d.Zero s e := by
  obtain ⟨K,z,r⟩ := h.room
  refine .of_eps nn fun ε t => ?_
  have m := total_bound (f := f) (δ := ε/K) fun W m p =>
    ((k W m p).eventually (ge_mem_nhds (div_pos t z))).mono fun _ k =>
      (div_le_iff₀ ((s.s _).unit_pos _)).mp k
  filter_upwards [m,r] with i m r
  rw [eq]
  apply (m.trans (mul_le_mul_of_nonneg_left r (div_pos t z).le)).trans
  rw [← mul_assoc, div_mul_cancel₀ _ z.ne']

variable (h : a.Out s d C x) (n : SeaNow s C w Z)
    (k : s.Adjusted) (b : RoleSpare s.U C)
    {p : Lamps M} (l : ∀ i, (p i).Full)
    {P Q : Plate p}

include h n k b

theorem Out.manifest {W : I → Tokens} {m : I → Marker}
    (g : Picks s.U (fun i j => (a.cargo i j, a.mark i j)) (fun i => (W i,m i))) :
    OrdMark s (x+w) (W ⋒ Z) m ∧ ∀ᶠ i in s.U.f, (W ⋒ Z) i ⊆ (C ⋒ Z) i :=
  let r := h.roll W m g
  ⟨n.load k r.1 r.2 b, r.2.mono fun _ g => Finset.union_subset_union g le_rfl⟩

include l

theorem Out.charge (e : OrdLE s (x+w) P Q) :
    d.Zero s fun i => (p i).gap (a.value i P (Z i)) (a.value i Q (Z i)) :=
  h.pay (fun i A => (p i).gap (P i (A ∪ Z i)) (Q i (A ∪ Z i)))
    (fun _ => Lamp.gap_nonneg ..)
    (fun _ _ g => e _ _ (h.manifest n k b g).1) (fun i => Chest.gap _ (l i) ..)

theorem Out.charge_bound {δ} (e : OrdLEUpTo s (x+w) P Q δ) :
    ∀ᶠ i in s.U.f, (p i).gap (a.value i P (Z i)) (a.value i Q (Z i)) ≤ δ * a.mass i s := by
  have m := total_bound (δ := δ)
    (f := fun i A => (p i).gap (P i (A ∪ Z i)) (Q i (A ∪ Z i)))
    (fun _ _ g => (e _ _ (h.manifest n k b g).1).mono fun _ z =>
      (div_le_iff₀ ((s.s _).unit_pos _)).mp z)
  exact m.mono fun i q => (Chest.gap _ (l i) ..).le.trans q

end RigSkiff

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
