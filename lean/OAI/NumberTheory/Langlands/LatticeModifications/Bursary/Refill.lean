module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Loan
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-! # Annual advances before all markers -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bursary

open Supply PIT Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M}

/-- One table of advances, indexed annually by inventory and deficiency. -/
@[expose] def Refill (s : Station I) (table : I → Tokens → Qty → Tokens) :=
  ∀ {A d}, RoleSpare s.U A → Tendsto d s.U.f (𝓝 0) →
    Advance s A d (fun i => table i (A i) (d i))

private def raise (n : ℕ) (x : ℚ) : ℚ :=
  (⌊x / mesh n⌋ + 1 : ℤ) * mesh n

private theorem raise_lt (n : ℕ) (x : ℚ) : x < raise n x := by
  unfold raise
  rw [← div_lt_iff₀ (mesh_pos n)]
  push_cast
  exact Int.lt_floor_add_one _

private theorem raise_le (n : ℕ) (x : ℚ) : raise n x ≤ x + mesh n := by
  unfold raise
  push_cast
  rw [add_mul,one_mul]
  exact add_le_add ((le_div_iff₀ (mesh_pos n)).mp (Int.floor_le _)) le_rfl

private theorem mesh_zero : Tendsto mesh atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b e => .of_forall fun n => e.trans (mesh_pos n),
    fun b e => (Aligned.eventually_aligned (b/2)).mono fun _ a =>
      (a.mesh_le (half_pos e)).trans_lt (half_lt_self e)⟩

private def ask (F : Face) (n : ℕ) (d : Qty) : Qty :=
  fun c => if c ∈ F then raise n (max 0 (d c)) else 0

private theorem ask_nn (F : Face) (n : ℕ) (d : Qty) : 0 ≤ ask F n d := by
  intro c
  by_cases k : c ∈ F
  · rw [Pi.zero_apply, ask, ite_eq_left k]
    exact (le_max_left ..).trans (raise_lt _ _).le
  · rw [Pi.zero_apply, ask, ite_eq_right k]

variable {s : Station I} {l : I → Lane}

private theorem ask_ok (g : Supply.Growing s.U l) {d : I → Qty} (t : Tendsto d s.U.f (𝓝 0)) :
    let y := fun i => ask s.F (l i).n (d i)
    Wallet s.U s.F l y ∧ Approaches s.U s.F y 0 := by
  intro y
  have a : ∀ᶠ i in s.U.f, s.F.supports (y i) := .of_forall fun i c k => ite_eq_right k
  have v : Tendsto y s.U.f (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    change Tendsto _ _ (𝓝 (0 : ℚ))
    have tc : Tendsto (fun i => max 0 (d i c) + mesh (l i).n) s.U.f (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := 0)).max
        (tendsto_pi_nhds.mp t c)).add (mesh_zero.comp g)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tc
      (fun i => ask_nn _ _ _ _) (fun i => ?_)
    by_cases k : c ∈ s.F
    · simpa [y,ask,k] using raise_le (l i).n (max 0 (d i c))
    · simpa [y,ask,k] using
        (add_nonneg (le_max_left 0 (d i c)) (mesh_pos (l i).n).le)
  refine ⟨Wallet.of_tendsto g a ?_ v, ⟨fun _ _ => rfl,a,.of_forall fun i => ask_nn _ _ _,v⟩⟩
  refine .of_forall fun i c => ?_
  by_cases k : c ∈ s.F
  · simp only [y,ask,ite_eq_left k]
    exact ⟨_,rfl⟩
  · simpa [y,ask,k] using Aligned.zero (l i).n

open Classical in
private def room (l : Lane) (A : Tokens) : ℕ :=
  if h : ∃ j, Disjoint A (l.cell 0 j) then Nat.find h else 0

private theorem room_ok (o : Opening s.U s.K s.F l) {A} (a : RoleSpare s.U A) :
    let j := fun i => room (l i) (A i)
    Drawer s.U s.K s.F l (fun _ => Set.univ) (fun _ => 0) j ∧
    ∀ᶠ i in s.U.f, Disjoint (A i) ((l i).cell 0 (j i)) := by
  intro j
  obtain ⟨k,d,e⟩ := o.fresh ManyRoles.univ a
  have h : ∀ᶠ i in s.U.f, j i ≤ k i ∧ Disjoint (A i) ((l i).cell 0 (j i)) := by
    filter_upwards [e] with i g
    have f : ∃ n, Disjoint (A i) ((l i).cell 0 n) := ⟨_,g⟩
    rw [show j i = Nat.find f by simp [j,room,f]]
    exact ⟨Nat.find_min' f g,Nat.find_spec f⟩
  exact ⟨⟨d.lane,d.batch,d.role.mono (h.mono fun _ => And.left),.of_forall fun _ => trivial⟩,
    h.mono fun _ => And.right⟩

def draw (F : Face) (l : Lane) (A : Tokens) (d : Qty) : Tokens :=
  l.bar 0 (room l A) 0 (ask F l.n d)

theorem refill (o : Opening s.U s.K s.F l) :
    Refill s (fun i => draw s.F (l i)) := by
  unfold draw
  intro A d a t
  obtain ⟨w,u⟩ := ask_ok (s := s) o.1 t
  obtain ⟨dr,f⟩ := room_ok (s := s) o a
  obtain ⟨h,k⟩ := dr.bar (Wallet.const o.1 (x := 0) (fun _ _ => rfl)) w
    (.of_forall fun _ => le_rfl) u.le
  refine ⟨⟨h.toAllowed,h.spare.roleSpare,u.congr ?_⟩,
    .of_forall fun _ => ⟨Lane.bar_steps.plain,Lane.bar_steps⟩,
    (f.and k).mono fun _ ⟨e,g⟩ => e.mono_right g.1, ?_, ?_⟩
  · filter_upwards [k] with i p using (p.2.trans (sub_zero _)).symm
  · filter_upwards [o.2,k,dr.role.le] with i p q g using
      p.before g q.1 Lane.bar_steps.unmarked
  · filter_upwards [k] with i p c g
    rw [p.2,sub_zero,ask,ite_eq_left g]
    exact raise_lt ..

theorem exists_refill (b : s.Adjusted) : ∃ table, Refill s table := by
  obtain ⟨_,o⟩ := b.stock.has_opening
  exact ⟨_,refill o⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Bursary
