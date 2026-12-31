module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Setmenu
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Loan
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Capsid
import OAI.NumberTheory.Langlands.LatticeModifications.SplitFacts

/-! Lift a pie lease rig into a sealed torch for Capsid. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open _root_.Filter _root_.Topology Wall FieldSetup
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} {s : Study l I}
    {t : Deck s} {R : Record t}

namespace Spread
variable {r : Treaty R} (q : Spread r)

variable {D : Dress} {m : Micro}

abbrev Bot (D : Dress) (m : Micro) := Engine.Rig S.clock (stock D m) (Fin q.banks)

abbrev torch (w : q.Bot D m) : Torch S D m :=
  ⟨⟨_,w.hire,w.g⟩,w.level⟩

abbrev Lease (hd : s.Wears D) (z : r.plate) (w : q.Bot D m) :=
  Garland.Lease l R.chart t.iter R.K q.weather q.v (tag hd m)
    (q.checks z).rack (q.checks z).dose w

namespace Valid
variable {q} (v : q.Valid)
include v

lemma hire (hd : s.Wears D) (width : D.W = q.b.W) :
    ∀ᶠ m in comap Micro.M atTop,
      ∀ z, ∃ w : q.Bot D m, q.Lease hd z w := by
  filter_upwards [v.grant, D.take.few] with m grant few
  intro z
  apply grant
  apply Record.Check.request hd _ v.ready (v.checks z) (v.enough z) v.fit (few Badge.chip)
  · rw [Fintype.card_fin,v.cash]; exact v.coins.few
  · rw [width,v.cash]; exact v.coins.toPence.cash (v.checks z).pos.le (v.dose z).2

lemma banks : Nonempty (Fin q.banks) := ⟨⟨0,v.coins.banks⟩⟩

variable {hd : s.Wears D} {z : r.plate} {w : q.Bot D m}
    (ok : q.Lease hd z w)
include ok


set_option backward.isDefEq.respectTransparency.types false in
lemma cheap (i : w.g.Color) :
    (q.torch w).Cheap q.v.s i := by
  have kp : 0 ≤ R.K := zero_le_one.trans v.ready.bound
  constructor
  · apply le_trans _ (ok.tint.mass i)
    rw [Fintype.card_fin]
    exact v.coins.mass.trans
      (div_le_div_of_nonneg_right (v.dose z).1 (by positivity))
  · intro j
    refine (Real.exp_le_exp.mpr (ok.tint.color j ?_).1).trans v.coins.recut
    exact ne_of_eq_of_ne j.2 (by simp)

lemma mass_nonneg (i) : 0 ≤ w.mass i :=
  (pow_nonneg (zero_le_one.trans v.coins.large_x) 5).trans (cheap v ok i).1

private lemma tip (i) : w.mass i * q.v.s ^ (-0.05:ℝ) ≤ w.tipMass i := by
  apply le_of_mul_le_mul_left _ (show 0 < (2*t.b+1:ℝ) by positivity)
  rw [mul_left_comm]
  exact (mul_le_of_le_one_right (mass_nonneg v ok i) v.coins.tip).trans
    (ok.tint.fraction i)

set_option backward.isDefEq.respectTransparency.types false in
lemma sealed (B tune) : (q.torch w).Sealed q.v.s B tune := by
  refine ⟨ok.layout.fits .., ?_⟩
  have := v.banks
  obtain ⟨dock,same⟩ := ok.tint.single
  have sum (i) (j : w.g.Part (some i)) : w.R.summand j.val.1 = dock.summand :=
    congrArg Engine.Dock.summand (same j (ne_of_eq_of_ne j.2 (by simp)))
  by_cases tie : dock.summand = none
  · right
    refine ⟨Function.Embedding.refl _, fun i => ⟨cheap v ok i,
      Finset.univ.filter (fun j => w.level j = 0),?_,?_⟩⟩
    · rw [Finset.sum_filter]
      exact tip v ok i
    · exact fun j h => ⟨(Finset.mem_filter.mp h).2, (sum i j).trans tie⟩
  · left
    obtain ⟨i⟩ := v.banks
    exact ⟨i, cheap v ok i, fun j => ne_of_eq_of_ne (sum i j) tie⟩

end Valid
end Spread
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
