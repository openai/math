module

public import OAI.NumberTheory.ShaFiniteness.Ops.Site
public import OAI.NumberTheory.ShaFiniteness.Flags.Chamber

/-!
# Terms live on finite blocks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ops
open OAI.NumberTheory.HeckeWeil.AR Filter Topology Set

lemma PriceLaw.cont {V X : Type*} [Fintype V] [Flags X] {w : V → ℝ} {meter : Meter X}
    {p : (V → X) → X} (hp : PriceLaw w meter p) : Continuous p := by
  refine continuous_iff_continuousAt.mpr (fun x => tendsto_iff_dist_tendsto_zero.mpr ?_)
  refine squeeze_zero (fun y => dist_nonneg) (fun y => hp.lip y x) ?_
  have hc : Continuous (fun y : V → X => ∑ v, w v * dist (y v) (x v)) := by fun_prop
  simpa using hc.tendsto x

variable {A D : Set ℕ}

/-- Bits visited by a chamber tuple. -/
def addresses {V : Type*} [Fintype V] (c : V → Chamber) : Finset ℕ :=
  Finset.univ.biUnion fun v => (c v).bits

lemma addresses_subset {V : Type*} [Fintype V] (c : V → Chamber) :
    ↑(addresses c) ⊆ A ↔ ∀ v, (c v).On A := by
  simp [addresses, Chamber.on_iff]

lemma on_addresses {V : Type*} [Fintype V] (c : V → Chamber) :
    ∀ v, (c v).On (addresses c) :=
  (addresses_subset c).mp (Subset.refl _)

lemma chamber_finite {V : Type*} [Fintype V] {c : V → Chamber} (hc : ∀ v, (c v).On A) :
    ∃ A' : Set ℕ, A'.Finite ∧ A' ⊆ A ∧ ∀ v, (c v).On A' :=
  ⟨_, Finset.finite_toSet _, (addresses_subset c).mpr hc, on_addresses c⟩

namespace Site

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
variable (s : Site w B)

lemma price_continuous : Continuous s.price := s.law.cont

lemma len_atom (c : V → Chamber) : len (s.atom c) = 0 := by
  simp [atom, s.law.trace]

lemma act_atom {c d : V → Chamber} {g : Gate}
    (h : ∀ v, s.meter.act g (s.meter.eval (c v)) = s.meter.eval (d v)) :
    s.meter.act g (s.atom c) = s.atom d := by
  rw [atom, ← s.law.act]
  exact congrArg s.price (funext h)

namespace Term
variable {s} {x : s.X}

lemma fixed (hx : s.Term A x) {g : Gate} (hg : g.On D) (h : Disjoint D A) :
    s.meter.act g x = x := by
  unfold Meter.act
  induction hx with
  | zero => exact gateAct_zero _ _
  | atom _ hc => exact s.act_atom (fun v => s.meter.act_eval_disjoint hg (hc v) h)
  | shift _ _ ih => rw [gateAct_shift, ih]
  | dil _ _ ih => rw [gateAct_dil, ih]
  | sup _ _ ih ik => rw [gateAct_sup, ih, ik]
  | inf _ _ ih ik => rw [gateAct_inf, ih, ik]

lemma mono (hx : s.Term A x) (h : A ⊆ D) : s.Term D x := by
  induction hx with
  | zero => exact zero
  | atom c hc => exact atom c (fun v => (hc v).mono h)
  | shift _ _ ih => exact ih.shift _
  | dil _ _ ih => exact ih.dil _
  | sup _ _ ih ik => exact ih.sup ik
  | inf _ _ ih ik => exact ih.inf ik

lemma finite (hx : s.Term A x) : ∃ C : Set ℕ, C.Finite ∧ C ⊆ A ∧ s.Term C x := by
  induction hx with
  | zero => exact ⟨_, finite_empty, empty_subset _, zero⟩
  | atom c hc =>
    obtain ⟨C, cf, ca, on⟩ := chamber_finite hc
    exact ⟨C, cf, ca, atom c on⟩
  | shift _ _ ih =>
    obtain ⟨C, cf, ca, h⟩ := ih
    exact ⟨C, cf, ca, h.shift _⟩
  | dil _ _ ih =>
    obtain ⟨C, cf, ca, h⟩ := ih
    exact ⟨C, cf, ca, h.dil _⟩
  | sup _ _ ih ik =>
    obtain ⟨C, cf, ca, h⟩ := ih
    obtain ⟨D, df, da, k⟩ := ik
    exact ⟨_, cf.union df, union_subset ca da,
      (h.mono subset_union_left).sup (k.mono subset_union_right)⟩
  | inf _ _ ih ik =>
    obtain ⟨C, cf, ca, h⟩ := ih
    obtain ⟨D, df, da, k⟩ := ik
    exact ⟨_, cf.union df, union_subset ca da,
      (h.mono subset_union_left).inf (k.mono subset_union_right)⟩

end Term
end Site
end OAI.NumberTheory.ShaFiniteness.Ops
