module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RunOne
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dyed
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tonnage
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Signed manifests

A skiff can carry signed cargo, not only plain. A marked manifest
and valid receipts furnish a tackle: first run on the roots of cargo,
then run the receipts from those roots.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M} {x : Qty}
variable {a : RigSkiff M} {d : Tonnage I} {C : I → Tokens}

theorem Picks.attach {U : UFrame I} {J X Y : I → Type} [∀ i, Nonempty (Y i)]
    {f : ∀ i, J i → X i} {x : ∀ i, X i} (e : Picks U f x) (g : ∀ i, J i → Y i) :
    ∃ y : ∀ i, Y i, ∀ᶠ i in U.f, ∃ j, f i j = x i ∧ g i j = y i := by
  classical
  refine ⟨fun i => if h : ∃ j, f i j = x i then g i h.choose else Classical.ofNonempty, ?_⟩
  filter_upwards [e] with i h
  rw [dite_eq_left h]
  exact ⟨h.choose, h.choose_spec, rfl⟩

namespace RigSkiff

structure Manifest (a : RigSkiff M) (s : Station I) (d : Tonnage I) (C : I → Tokens)
    (x : Qty) : Prop where
  bound : ∃ K, ∀ᶠ i in s.U.f, a.mass i s ≤ K * d.val i
  roll (W m) : Picks s.U (fun i j => (a.cargo i j, a.mark i j))
    (fun i => (W i,m i)) → Mark s x W m
  spare : RoleSpare s.U C
  stowed : ∀ᶠ i in s.U.f, a.Stowed i (C i)

end RigSkiff

theorem Slip.Valid.add {i : I} {r : Slip M i} {A}
    (h : r.Valid A) : deg r.root + deg r.rest = deg A := by
  rw [h.rest, ← deg_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset h.principal.subset]

namespace Running

def Valid (r : Running a) (s : Station I) :=
  ∀ᶠ i in s.U.f, ∀ j, (r.slip i j).Valid (a.cargo i j)

namespace Valid

variable {r : Running a} (v : r.Valid s) (h : a.Manifest s d C x)
include v h

theorem natural : r.spar.Natural s C := by
  filter_upwards [v,h.stowed] with i e u
  exact r.square i _ (fun j => (e j).principal.subset.trans (u j)) u fun j => (e j).add

theorem out (k : s.Adjusted) : r.start.Out s d C x where
  bound := h.bound
  roll W m g := by
    obtain ⟨A,e⟩ := g.attach a.cargo
    have t : Mark s x A m := by
      apply h.roll
      filter_upwards [e] with i ⟨j,u,w⟩
      have snd := congrArg Prod.snd u
      exact ⟨j,Prod.ext w snd⟩
    have st : ∀ᶠ i in s.U.f, A i ⊆ C i := by
      filter_upwards [e,h.stowed] with i ⟨j,_,w⟩ z
      exact w ▸ z j
    have b : ∀ᶠ i in s.U.f, Principal (A i) (W i) := by
      filter_upwards [e,v] with i ⟨j,u,w⟩ ok
      rw [← w, ← (Prod.mk.inj u).1]
      exact (ok j).principal
    exact ⟨(t.principal k (h.spare.mono st) b).1,
      (b.and st).mono fun _ e => e.1.subset.trans e.2⟩

variable (k : Aboard s p)
include k

theorem item_bound {w Z} (n : SeaNow s C w Z) {δ : ℝ} (t : 0 < δ) :
    ∀ᶠ i in s.U.f, ∀ j,
      (p i).damage (r.cost i (Z i) j) ≤ δ * (s.s i).unit (a.mark i j) := by
  let (i : I) : Nonempty (Slip M i) := ⟨⟨∅,∅,0⟩⟩
  refine Picks.transfer (fun i j => ((a.cargo i j,a.mark i j),r.slip i j))
    (fun i u => (p i).damage
      (put M i (u.2.root ∪ Z i) _ (u.1.1 ∪ Z i) u.2.fee) ≤ δ * (s.s i).unit u.1.2) ?_
  intro y e
  let W i := (y i).1.1
  have valid : Auth s W (fun i => (y i).2) := by
    filter_upwards [e,v] with i ⟨j,u⟩ ok
    dsimp only [W]
    rw [← u]
    exact ok j
  have mark : Mark s x W (fun i => (y i).1.2) := by
    apply h.roll
    filter_upwards [e] with i ⟨j,u⟩
    exact ⟨j,congrArg Prod.fst u⟩
  have st : ∀ᶠ i in s.U.f, W i ⊆ C i := by
    filter_upwards [e,h.stowed] with i ⟨j,u⟩ z
    dsimp only [W]
    rw [← u]
    exact z j
  have g := valid.extended k.toFoundation mark (h.spare.mono st) st n
  exact (g.eventually (ge_mem_nhds t)).mono fun i d =>
    (div_le_iff₀ ((s.s i).unit_pos _)).mp d

theorem clear : r.spar.Clear s p d C := by
  intro w Z n
  obtain ⟨K,z,e⟩ := (v.out h k.toAdjusted).room
  refine .of_eps (fun i => (p i).damage_nonneg _) fun ε t => ?_
  have l := div_pos t z
  filter_upwards [e,v.item_bound h k n l] with i e b
  rw [r.damage i (k.full i)]
  calc
    _ ≤ ε / K * a.mass i s := by
      rw [RigSkiff.mass,Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_comm ((M.bench i).rank _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (b _) ((M.bench i).rank_nonneg _)
    _ ≤ ε / K * (K * d.val i) := mul_le_mul_of_nonneg_left e l.le
    _ = _ := by rw [← mul_assoc,div_mul_cancel₀ _ z.ne']

theorem good : r.tackle.Good s p d C x :=
  ⟨v.out h k.toAdjusted,v.natural h,v.clear h k,h.spare⟩

end Valid
end Running

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
