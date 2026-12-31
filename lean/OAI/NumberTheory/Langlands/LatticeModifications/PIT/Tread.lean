module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Freight
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Width comparisons on a coarse mesh

Select common bridge current widths below both endpoint years, with
infinitesimal gaps. Important with padding (endpoint years may tend
to a nonrational vector) and multiple growth scales (an early lane
may not support the exact same-width bridge).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Topology

variable {I : Type} {U : UFrame I} {x : Qty} {s : Station I}
  {y z u : I → Qty}

/-- Infinitesimally apart. -/
def Abuts (U : UFrame I) (y z : I → Qty) :=
  Tendsto (fun i => z i - y i) U.f (𝓝 0)

namespace Abuts

theorem refl (U : UFrame I) (y) : Abuts U y y := by
  simp [Abuts]

theorem symm (h : Abuts U y z) : Abuts U z y := by
  simpa [Abuts] using Tendsto.neg h

theorem trans (h : Abuts U y z) (k : Abuts U z u) : Abuts U y u := by
  simpa [Abuts] using Tendsto.add k h

theorem wr (h : Abuts U y z) (u) : Abuts U (y+u) (z+u) := by
  simpa [Abuts]

end Abuts

structure Ramp (s : Station I) (x : Qty) (y z : I → Qty) : Prop where
  near : Near s y x
  le : ∀ᶠ i in s.U.f, y i ≤ z i
  abuts : Abuts s.U y z

theorem Near.ramp_inf (a : Near s y x) (b : Near s z x) (e : Abuts s.U y z) :
    Ramp s x (y ⊓ z) y :=
  ⟨⟨a.supports,(a.current.and b.current).mono (fun _ k c p => by
        simp [k.1 _ p,k.2 _ p]),
      (a.le.and b.le).mono (fun _ k => le_inf k.1 k.2),
      fun c ε p => (a.upper c ε p).mono fun _ q => (min_le_left ..).trans q⟩,
    Eventually.of_forall (fun _ => inf_le_left),
    tendsto_pi_nhds.mpr fun c => by
      simpa [sub_inf] using Tendsto.max (tendsto_const_nhds (x := (0 : ℚ)))
        (tendsto_pi_nhds.mp e.symm c)⟩

theorem Ramp.trans (a : Ramp s x y z) (b : Ramp s x z u) : Ramp s x y u :=
  ⟨a.near,(a.le.and b.le).mono fun _ k => k.1.trans k.2,a.abuts.trans b.abuts⟩

variable {l : I → Lane}

theorem Near.wallet (h : Near s y x) (g : Supply.Growing s.U l)
    (grid : ∀ᶠ i in s.U.f, ∀ c, Aligned (l i).n (y i c)) : Wallet s.U s.F l y := by
  refine ⟨h.current,grid,?_⟩
  obtain ⟨R,p⟩ := h.bounded
  have wx := Wallet.const g h.supports
  obtain ⟨N,q⟩ := exists_nat_ge R
  filter_upwards [p,h.le,wx.bound,g.eventually (eventually_ge_atTop N)] with i t k b n c
  exact abs_le.mpr ⟨(abs_le.mp (b c)).1.trans (k c),(t c).trans (q.trans (Nat.cast_le.mpr n))⟩

theorem Near.ramp (h : Near s y x) (g : Supply.Growing s.U l) :
    ∃ v, Wallet s.U s.F l v ∧ Ramp s x v y := by
  let m i := mesh (l i).n
  have mp i : 0 < m i := mesh_pos _
  let k i c := ⌊(y i c - x c) / m i⌋
  let v : I → Qty := fun i c => x c + k i c * m i
  have le i : v i ≤ y i := fun _ => add_le_of_le_sub_left
    ((le_div_iff₀ (mp i)).mp (Int.floor_le _))
  have near : Near s v x := by
    refine ⟨h.supports,?_,?_,fun c ε p => (h.upper c ε p).mono (fun i => le_trans (le i c))⟩
    · exact h.current.mono fun _ t c p => by simp [v,k,h.supports c p,t c p]
    · exact h.le.mono fun i q c => le_add_of_nonneg_right (mul_nonneg
        (Int.cast_nonneg (Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr (q c)) (mp i).le)))
        (mp i).le)
  refine ⟨v,near.wallet g ((Wallet.const g h.supports).grid.mono fun _ t c =>
    (t c).add ⟨_,rfl⟩),near,Eventually.of_forall le,?_⟩
  refine tendsto_pi_nhds.mpr fun c => tendsto_order.mpr ⟨fun b e =>
    Eventually.of_forall (fun i => e.trans_le (sub_nonneg.mpr (le i c))),?_⟩
  intro b e
  filter_upwards [g.eventually (Aligned.eventually_aligned b)] with i t
  refine lt_of_lt_of_le ?_ (t.mesh_le e)
  change y i c - (x c + k i c * m i) < m i
  rw [← sub_sub, sub_lt_iff_lt_add', ← add_one_mul, ← div_lt_iff₀ (mp i)]
  exact Int.lt_floor_add_one _

theorem Near.common_ramp (a : Near s y x) (b : Near s z x) (e : Abuts s.U y z)
    (g : Supply.Growing s.U l) :
    ∃ v, Wallet s.U s.F l v ∧ Ramp s x v y ∧ Ramp s x v z := by
  have p := a.ramp_inf b e
  have q := b.ramp_inf a e.symm
  rw [inf_comm] at q
  obtain ⟨v,w,r⟩ := p.near.ramp g
  exact ⟨v,w,r.trans p,r.trans q⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
