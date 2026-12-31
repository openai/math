module

public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.TFun.Coeff
public import OAI.NumberTheory.Langlands.Stock.Pull
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Packed
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.Stock.RoteConsole

/-!
# Ranks with external coefficients on enlarged battery stocks (Paper IV)

Let `N → M → L` be tensor functors in the coefficient enlargement setting.
Knowing that the enlarged passive coefficients `L` have external realization over
`N`, we show how to get the corresponding finite-test credential (`Active.Rote`)
for amplified sound stocks on `L` restricted back along `M → L`. This covers the enlarged
active coefficients (all battery entries) in a year; see
MS `pairing` lines 308 and 341.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime

open Law
open scoped Ac

private theorem rank_sum {C : Ac} [Abel C] [Measured C] {x y x' y' : C} {n : ℕ}
    {f : Fin n → Mor x y} {g : Fin n → Mor x' y'}
    (s : IsoA x' x) (t : IsoA y' y)
    (h : ∀ i, s.hom ≫ₐ f i = g i ≫ₐ t.hom) :
    (len _).rk (∑ i, f i) = (len _).rk (∑ i, g i) := by
  rw [← (len _).rk_epic_seq s.hom_epic, ← (len _).rk_seq_monic (∑ i, g i) t.hom_monic]
  congr 1
  change Mor.preHom _ _ = Mor.postHom _ _
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => h i)

variable {N M L : Ac.{0}} [Tensor N] [Tensor M] [Tensor L]
  {S : Store.{0}}

section

variable (W : Stock L S) (j : TFun N M) (F : TFun M L)

/-- Reading a finite tuple on wires from M gives the same trial ranks with
coefficients from N, whether using restricted stock on M or original stock on L.
The comparison is via the tensor preservation isomorphisms. -/
theorem rk_trial_pull {x y : M} {n}
    (g : Fin n → W.arr (F x) (F y)) (q : Fmt N (Fin n)) :
    (len _).rk ((W.pull F).A.trial (x := x) (y := y) j g q) =
      (len _).rk (W.A.trial (x := F x) (y := F y) (j.seq F) g q) := by
  let e₁ := W.F.iso (F.mul x (j q.src))
  let e₂ := W.F.iso (F.mul y (j q.tgt))
  refine rank_sum e₁ e₂ fun i => ?_
  change W.F.map (F.mul _ _).hom ≫ₐ _ ≫ₐ W.F.map (F.map (y ◁ₐ j.map (q.arr i))) =
    (_ ≫ₐ W.F.map (F y ◁ₐ F.map (j.map (q.arr i)))) ≫ₐ W.F.map (F.mul _ _).hom
  rw [← raₐ% W.pull_wr, Mor.seq_assoc]
  rw [← W.F.map_seq, ← W.F.map_seq, F.mul_nat_left]
  rfl

private theorem rank_conj {x y : L} (i : IsoA (W.F x) (W.F y)) {n}
    (g : Fin n → W.arr x x) (j : TFun N L) (q : Fmt N (Fin n)) :
    (len _).rk (W.A.trial (x := y) (y := y) j
      (fun k => i.inv ≫ₐ g k ≫ₐ i.hom) q) =
      (len _).rk (W.A.trial (x := x) (y := x) j g q) := by
  let e₁ := W.A.wrIso i (j q.src)
  let e₂ := W.A.wrIso i (j q.tgt)
  refine rank_sum e₁ e₂ fun k => ?_
  change W.A.wr i.hom _ ≫ₐ _ ≫ₐ _ = (_ ≫ₐ _) ≫ₐ W.A.wr i.hom _
  rw [← raₐ% W.A.wr_seq, IsoA.hom_inv_seq, W.A.wr_seq, Mor.seq_assoc, Mor.seq_assoc,
    W.A.wr_natural]

end

variable [Abel N] [Measured N]

section

variable (W : Stock L S) (j : TFun N M) (F : TFun M L)

/-- Change wires. No assumptions on the enlargement needed. -/
theorem pull_rote_of_rote (h : W.A.Rote (j.seq F)) : (W.pull F).A.Rote j := by
  intro x n g
  simp_rw [rk_trial_pull]
  exact h n g

/-- Conversely, if all active coefficients are isomorphic into the restricted
system (here by soundness), then their finite tests are detected too. -/
theorem pull_rote_iff [(W.pull F).Sound] :
    (W.pull F).A.Rote j ↔ W.A.Rote (j.seq F) := by
  refine ⟨?_, pull_rote_of_rote W j F⟩
  intro h x n g
  obtain ⟨y, ⟨i⟩⟩ := (W.pull F).essSurj (W.F x)
  change IsoA (W.F (F y)) (W.F x) at i
  have t := h n (x := y) (fun k => i.hom ≫ₐ g k ≫ₐ i.inv)
  simp_rw [rk_trial_pull] at t
  simp_rw [← (len W.C).iso i, ← rank_conj W i.symm g]
  exact t

end

variable [TensorMeasured N] [Abel L] [Measured L] [TensorMeasured L] [PortCriterion]

/-- Amplification supplies the test credential on active entries out of passive externality. -/
theorem rote_pull {B : ChartBook S} {K : PackOn B L}
    (V : Expand.Amplified K) [V.w.Sound]
    (j : TFun N M) (F : TFun M L) (h : (j.seq F).External) :
    (V.w.pull F).A.Rote j :=
  pull_rote_of_rote _ _ _ (V.w.rote _ V.full _ h)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime
