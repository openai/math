module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.OneMark
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer

/-! More PM recipes, with exact weight control. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type} {M : Machine I} {s : Station I} {x : Qty} {c : ℝ}
  {y : I → Qty} {m : I → Marker}
  {a b : Batch M.N} {r : Region M}


def snip (l : I → Lane) (y : I → Qty) (i : I) : Qty :=
  fun j => ⌊y i j / mesh (l i).n⌋ * mesh (l i).n

variable {l : I → Lane} {Y : I → Tokens}

theorem snip_le (l : I → Lane) (y : I → Qty) : snip l y ≤ y :=
  fun _ _ => (le_div_iff₀ (mesh_pos _)).mp (Int.floor_le _)

theorem Near.ramp_snip (h : Near s y x) (g : Supply.Growing s.U l) :
    Ramp s x (snip l y) y := by
  obtain ⟨z,w,v⟩ := h.ramp g
  have e : ∀ᶠ i in s.U.f, z i ≤ snip l y i := by
    filter_upwards [v.le,w.grid] with i a b j
    obtain ⟨k,r⟩ := b j
    have q := a j
    rw [r] at q ⊢
    exact mul_le_mul_of_nonneg_right
      (Int.cast_le.mpr (Int.le_floor.mpr ((le_div_iff₀ (mesh_pos _)).mpr q))) (mesh_pos _).le
  refine ⟨⟨h.supports, h.current.mono (fun _ t j p => by simp [snip,t j p]),
    (v.near.le.and e).mono (fun _ k => k.1.trans k.2), fun j ε k =>
      (h.upper j ε k).mono (fun i u => (snip_le l y i j).trans u)⟩,
    .of_forall (snip_le l y),?_⟩
  exact tendsto_pi_nhds.mpr fun j =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pi_nhds.mp v.abuts j)
      (.of_forall fun i => sub_nonneg.mpr (snip_le l y i j))
      (e.mono fun _ k => sub_le_sub_left (k j) _)

theorem growing_of_has {U : UFrame I} {K : I → Kit} {F : Face}
    (f : Inflating U K) (k : F.Nonempty)
    (h : ∀ᶠ i in U.f, (K i).Has F (l i))
    (p : ∀ᶠ i in U.f, 0 < (l i).n) :
    Supply.Growing U l := by
  refine tendsto_atTop.mpr fun n => ?_
  obtain ⟨_,d⟩ : F.slots.Nonempty := k.image _
  filter_upwards [f n,h,p] with i q v r
  exact q _ (v.1 (Lane.cell_subset (Nat.zero_le _) (Nat.zero_le _)
    (Lane.marker_subset v.2 0 0 r (Marker.token_mem d))))

namespace Tow

theorem bearing (h : Opening s.U s.K s.F l) (sp : RoleSpare s.U Y)
    {u} (k : Wallet s.U s.F l u) :
    ∃ Z, Extra s Y Z ∧ ∀ᶠ i in s.U.f, (Z i).width = u i := by
  have m : ManyRoles s.U (fun _ => Set.univ) :=
    ⟨0,.of_forall fun _ n => ⟨n, trivial, le_rfl, by simp⟩⟩
  obtain ⟨_,d,f⟩ := h.fresh m sp
  obtain ⟨v,w⟩ := d.ammo k
  refine ⟨_,⟨v.toAllowed,v.spare,v.regular,?_,?_⟩,w.mono fun _ q => q.2.2⟩
  · exact (f.and w).mono fun _ g => g.1.symm.mono_left g.2.1
  · filter_upwards [h.2,d.role.le,w] with i h le w using h.before le w.1 w.2.1

theorem fill (h : Opening s.U s.K s.F l) (u) (k : Wallet s.U s.F l u)
    (S) (sp : RoleSpare s.U S) : ∃ E, Cache s u S E := by
  obtain ⟨A,a,wa⟩ := bearing h sp k
  have neg : Wallet s.U s.F l (fun i => -u i) :=
    ⟨k.current.mono (fun _ q => q.neg),k.grid.mono (fun _ q c => (q c).neg),
      by simpa using k.bound⟩
  obtain ⟨B,b,wb⟩ := bearing h (sp.union a.spare.roleSpare) neg
  refine ⟨_,⟨a.allowed.union b.allowed,a.spare.union b.spare,
    (a.regular.and b.regular).mono fun _ q => q.1.union q.2,?_,?_⟩,?_⟩
  · filter_upwards [a.fresh,b.fresh] with i x y
    using Finset.disjoint_union_left.mpr ⟨x,y.mono_right Finset.subset_union_left⟩
  · filter_upwards [a.before,b.before] with i x y m p using (x m p).union_left (y m p)
  · filter_upwards [wa,wb,b.fresh] with i x y d using
      ⟨_,_,rfl,d.symm.mono_left Finset.subset_union_right,x,y⟩

theorem replenishes (g : s.Adjusted) : Replenishes s := by
  obtain ⟨l,h⟩ := g.stock.has_opening
  exact ⟨l,h.1,fill h⟩

theorem pin (g : Supply.Growing s.U l)
    (f : ∀ u, Wallet s.U s.F l u → ∀ S, RoleSpare s.U S → ∃ E, Cache s u S E)
    (wealth : ∀ᶠ i in s.U.f, Spigot.Supply (M.bench i).rank)
    (hr : BankZone s.U r)
    (p : Moment s a x y m c) (q : Moment s b x y m c)
    (e : weight M a =ᶠ[s.U.f] weight M b) :
    Track s.U r (fun d w => Moment s d x w m c ∧ Ramp s x w y ∧ (w = y ∨ w = snip l y) ∧
      weight M d =ᶠ[s.U.f] weight M a ∧
      (ClearWake s a → ClearWake s b → ClearWake s d)) a y b y := by
  have n := p.near.ramp_snip g
  obtain ⟨E,t⟩ := f _ (n.near.wallet g (.of_forall fun _ _ => ⟨_,rfl⟩)) _ (p.spare.union q.spare)
  let P d w := Moment s d x w m c ∧ Ramp s x w y ∧ (w = y ∨ w = snip l y) ∧
      weight M d =ᶠ[s.U.f] weight M a ∧
      (ClearWake s a → ClearWake s b → ClearWake s d)
  have ok f (h : Moment s f x y m c) (eq : weight M f =ᶠ[s.U.f] weight M a)
      (r : ClearWake s a ∧ ClearWake s b → ClearWake s f) :
      Stable s.U s.K m (snip l y) E P f y := by
    intro d w k ride wt sub
    have g := h.towStable (Y := fun _ => ∅) (Eventually.of_forall fun _ => by simp)
      (t.toExtra.mono (.of_forall fun _ => by simp)) n (.refl ..) r
      d w k ride wt sub
    refine ⟨g.1,?_,k,wt.trans eq,fun i j => g.2.2.2 ⟨i,j⟩⟩
    rcases k with rfl|rfl
    · exact ⟨h.near,.of_forall fun _ => le_rfl,.refl ..⟩
    · exact n
  exact (t.bridge (.of_forall fun _ => Finset.Subset.refl _)
    (p.allowed.union q.allowed) m).tow wealth hr p.rides q.rides n.le n.le
      (ok _ p .rfl And.left) (ok _ q e.symm And.right)

theorem pinned (o : Opening s.U s.K s.F l)
    (wealth : ∀ᶠ i in s.U.f, Spigot.Supply (M.bench i).rank)
    (hr : BankZone s.U r)
    (p : Moment s a x y m c) (q : Moment s b x y m c)
    (e : weight M a =ᶠ[s.U.f] weight M b) :
    Track s.U r (fun d w => Moment s d x w m c ∧ Ramp s x w y ∧ (w = y ∨ w = snip l y) ∧
      weight M d =ᶠ[s.U.f] weight M a ∧
      (ClearWake s a → ClearWake s b → ClearWake s d)) a y b y := by
  exact pin o.1 (fill o) wealth hr p q e

theorem Replenishes.pinned (k : Replenishes s)
    (wealth : ∀ᶠ i in s.U.f, Spigot.Supply (M.bench i).rank)
    (hr : BankZone s.U r)
    (p : Moment s a x y m c) (q : Moment s b x y m c)
    (e : weight M a =ᶠ[s.U.f] weight M b) :
    Track s.U r (fun d w => Moment s d x w m c ∧ Ramp s x w y ∧
      weight M d =ᶠ[s.U.f] weight M a ∧
      (ClearWake s a → ClearWake s b → ClearWake s d)) a y b y := by
  obtain ⟨_,g,f⟩ := k
  exact (pin g f wealth hr p q e).mono fun _ _ h => ⟨h.1,h.2.1,h.2.2.2⟩

end Tow
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
