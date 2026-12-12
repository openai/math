module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Semistable
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Scalar
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Embed
import OAI.NumberTheory.Transcendence.Shared.PadicSpread

/-! # Constants in the integral crystalline period ring -/

public section

namespace OAI.NumberTheory.Transcendence.Deep.ACBD
open Arith.Local Filter

variable {p : ℕ} [Fact p.Prime]

lemma mem (x : BD p) :
    x ∈ ACBD p ↔ ∃ a, BT.toBD p (BT.inc a) = x := Iff.rfl

lemma t_mem (e : Cyclo p (integers ℂ_[p])) : BD.t e ∈ ACBD p := by
  rw [mem, ← BT.toBD_t, ← BT.inc_t]
  exact ⟨_,rfl⟩

lemma unram_mem (a : integers (unram p)) :
    algebraMap (unram p) (BD p) a ∈ ACBD p := by
  rw [mem, BD.unram_BT, BT.unram_int]
  exact ⟨_,rfl⟩

lemma mem_of_unram {x : Qpbar p} (hu : x ∈ unram p) (h : ‖x‖ ≤ 1) :
    algebraMap (Qpbar p) (BD p) x ∈ ACBD p := by
  have e := unram_mem (p := p) ⟨⟨x,hu⟩,h⟩
  rw [IsScalarTower.algebraMap_apply _ (Qpbar p)] at e
  exact e

theorem eventually_ι_mem (a : qbar) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p,
      algebraMap (Qpbar p) (BD p) (ι a) ∈ ACBD p := by
  filter_upwards [eventually_mem_unram a, primes_eventually_norm_le_one
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a)] with p hp hp' ι
  exact mem_of_unram (hp ι) (hp' _ ι)

theorem eventually_toBD_mem (K : IntermediateField ℚ ℂ) [NumberField K] (a : K) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι, toBD K ι a ∈ ACBD p := by
  filter_upwards [eventually_ι_mem (inclQbar K a)] with p hp ι
  rw [toBD_apply, emb_apply]
  exact hp ι

lemma zp_mem (a : ℤ_[p]) :
    algebraMap ℤ_[p] (BD p) a ∈ ACBD p := by
  refine (mem _).mpr ⟨algebraMap _ _ a, ?_⟩
  rw [AlgHom.commutes]
  exact AlgHom.map_algebraMap _ _

end OAI.NumberTheory.Transcendence.Deep.ACBD
