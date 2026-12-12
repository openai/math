module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.TGeneric
public import OAI.NumberTheory.Transcendence.Deep.Et.CellCont
public import OAI.NumberTheory.Transcendence.Deep.Et.FiniteCell
import OAI.NumberTheory.Transcendence.Shared.PadicMod
import Mathlib.Topology.Algebra.Module.Compact

/-!
# Galois continuity for generic cohomology

Follows the mechanism of MumfordTate.Realization.ModTrans. Use continuity of
étale cohomology to get finite-coefficient continuity, then strictness
to pass to p-adic continuity.
-/

public section

open Function AlgebraicGeometry CategoryTheory Filter Topology

namespace OAI.NumberTheory.Transcendence

open Deep

namespace Deep.ATower

variable {p : ℕ} [Fact p.Prime] {A : ATower p}

/-- Criterion for continuity of `l (f x)` for any linear map on the limit. -/
lemma Strict.continuous [Finite (A 1)] (h : A.Strict)
    {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℤ_[p] M]
    (l : A.Lim →ₗ[ℤ_[p]] M) {T : Type*} [TopologicalSpace T]
    (f : T → A.Lim)
    (hf : ∀ n, IsLocallyConstant (fun x => f x n)) :
    Continuous (fun x => l (f x)) := by
  have := h.finite
  have hc : IsCompact (l.range : Set M) :=
    Submodule.isCompact_of_fg (Module.Finite.iff_fg.mp inferInstance)
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_nhds.mpr fun U hU hU0 => ?_
  let g : ℤ_[p] × M → M := fun y => y.1 • y.2 + l (f x)
  obtain ⟨u, v, ou, -, hu, hv, huv⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℤ_[p]))) hc
      (hU.preimage (show Continuous g by dsimp [g]; fun_prop))
      (by rintro ⟨_, y⟩ ⟨rfl : _ = _, _⟩; simpa [g])
  have hp : ‖(p : ℤ_[p])‖ < 1 := by
    change ‖((p : ℤ_[p]) : ℚ_[p])‖ < 1
    rw [PadicInt.coe_natCast]
    exact Padic.norm_p_lt_one
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).eventually
    (ou.mem_nhds (hu rfl))).exists
  filter_upwards [(hf n {f x n}).mem_nhds (x := x) rfl] with y hy
  obtain ⟨z, hz⟩ := h n (f y - f x) (sub_eq_zero.mpr hy)
  have e : g ((p : ℤ_[p]) ^ n, l z) = l (f y) := by
    dsimp [g]
    rw [← map_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hz, map_sub, sub_add_cancel]
  change l (f y) ∈ U
  rw [← e]
  exact huv (a := ((p : ℤ_[p]) ^ n, l z)) ⟨hn, hv ⟨_, rfl⟩⟩

lemma smul_of_mod_eq (A : ATower p) {n : ℕ} {a b : ℤ_[p]}
    (h : PadicInt.toZModPow n a = PadicInt.toZModPow n b) (x : A n) :
    a • x = b • x := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  rw [← sub_eq_zero, ← sub_smul, hc, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact A.kill ..

end Deep.ATower

namespace Modularity.LLC
open Arith Arith.Local
open scoped CScalar
open _root_.OAI.NumberTheory.Transcendence.Modularity.LLC.Fiber

variable [EtCellContinuous.{0}]
variable (X : Scheme.{0}) [IsSFT (toZ X)]

open Cell.Along in
lemma Fiber.eventually_galQ (R : Type) [Ring R] (i : ℤ)
    (x : Et.cohom R (Fiber X qbar) i) :
    ∀ᶠ g : GQ in 𝓝 1, Et.pullH R (galQ X g) i x = x := by
  let X' : SFT (Sp ℤ) := ⟨X, toZ X⟩
  have : IsSFT (snd X qbar) := ⟨⟩
  let Y : SFT (Sp qbar) := ⟨Fiber X qbar, snd X qbar⟩
  let c : SFT.Cart (toZ (Sp qbar)) Y X' := ⟨_, isPullback X qbar⟩
  obtain ⟨y, rfl⟩ := (Cell.singleEX (SFT.forget _) R i Y).surjective x
  obtain ⟨t, ht⟩ := (isCart_singleCart c).finite_act_pullHet y
  have : ∀ᶠ g : GQ in 𝓝 1, ∀ a : t, g a = a := eventually_all.mpr fun a =>
    continuous_krull_iff.mp (continuous_id' (X := GQ)) a
      (Algebra.IsAlgebraic.isAlgebraic _) 1
  filter_upwards [this] with g hg
  let d := c.act (Sp.map g.toRingHom) (Subsingleton.elim ..)
  have he : galQ X g = d.hom := by
    apply hom_ext
    · exact ((map_fst ..).trans (Category.comp_id _)).trans (c.act_hom ..).symm
    · exact (map_snd ..).trans d.over.symm
  specialize ht g.toRingHom (Subsingleton.elim ..) (fun a ha => hg ⟨a, ha⟩)
  rw [act_singleCart] at ht
  rw [he, ← singleEX_pullHet R i d.hom d.over y]
  exact congrArg _ ht

variable (p : Nat.Primes)

lemma eventually_galOne (n) (x : etOne p X n) :
    ∀ᶠ g : GQ in 𝓝 1, (galOne p X g).f n x = x := by
  have hc : ∀ᶠ g : GQ in 𝓝 1,
      PadicInt.toZModPow n (cycQ p g).val = PadicInt.toZModPow n 1 :=
    ((isOpen_discrete {PadicInt.toZModPow (p := p) n 1}).preimage
      ((PadicInt.continuous_toZModPow n).comp
        (Units.continuous_val.comp (continuous_cycQ p)))).mem_nhds (x := 1) (by simp)
  filter_upwards [Fiber.eventually_galQ X (ZMod ((p : ℕ)^n)) 1 x, hc] with g hx hg
  rw [galOne, ATower.Hom.smul_f]
  exact ((etOne p X).smul_of_mod_eq hg _).trans ((one_smul ℤ_[p] _).trans hx)

lemma lc_galOne (n) (x : etOne p X n) :
    IsLocallyConstant (fun g => (galOne p X g).f n x) := by
  intro s
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  have h : Tendsto (fun g' => g⁻¹ * g') (𝓝 g) (𝓝 1) := by
    simpa [ContinuousAt] using! ((continuous_const (y := g⁻¹)).mul continuous_id').continuousAt (x := g)
  filter_upwards [h.eventually (eventually_galOne X p n x)] with g' hg'
  rw [Set.mem_preimage, ← mul_inv_cancel_left g g', galOne_mul]
  change (galOne p X g).f n ((galOne p X _).f n x) ∈ s
  rw [hg']
  exact hg

variable [EtFinite]

omit [EtCellContinuous.{0}] in
lemma finite_etOne (n) : Finite (etOne p X n) := by
  have : IsSFT (snd X qbar) := ⟨⟩
  exact Et.finite_tower _ _ (snd X qbar) n

omit [EtCellContinuous.{0}] in
lemma strict_etOne : (etOne p X).Strict := by
  have := finite_etOne X p
  exact Et.strict_tower (Fiber X qbar) p 1

lemma continuous_galOne_lim
    {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℤ_[p] M]
    (l : (etOne p X).Lim →ₗ[ℤ_[p]] M) (x) :
    Continuous (fun g => l ((galOne p X g).lim x)) := by
  have := finite_etOne X p
  exact (strict_etOne X p).continuous l _ (fun n => lc_galOne X p n (x n))

lemma continuous_galOneC (l : (etOne p X).CX →ₗ[ℂ] ℂ) (x) :
    Continuous (fun g => (ιp p).symm (l (galOneC p X g x))) := by
  let e : Qpbar p ≃ₐ[ℤ_[p]] ℂ := { ιp p with commutes' := fun _ => rfl }
  let L := e.symm.toLinearEquiv.toLinearMap ∘ₗ l.restrictScalars ℤ_[p] ∘ₗ (etOne p X).toCX
  obtain ⟨n, c, x, _, rfl⟩ := (etOne p X).exists_cx x
  simp only [galOneC_def, map_sum, map_smul, ATower.Hom.cx_toCX, smul_eq_mul, map_mul]
  exact continuous_finsetSum _ (fun i _ =>
    continuous_const.mul (continuous_galOne_lim X p L (x i)))

end Modularity.LLC
end OAI.NumberTheory.Transcendence
