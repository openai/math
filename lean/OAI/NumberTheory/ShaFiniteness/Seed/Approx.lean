module

public import OAI.NumberTheory.ShaFiniteness.Twist.Approx
public import OAI.NumberTheory.ShaFiniteness.Pad.API
import OAI.NumberTheory.ShaFiniteness.Seed.Pair
import OAI.NumberTheory.ShaFiniteness.Seed.Often
import OAI.NumberTheory.ShaFiniteness.Pad.Grid

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness
namespace Seed

variable {E : Geo} {S : Finset Nat.Primes} {u : Param} {p q : Nat.Primes}
  {M : ℕ} {T : Twist E} {c : ℝ} {U : Pt}
  {K : Amb} [NumberField K]

private lemma single_ratio (u : Param) :
    1 - (u.P ^ 200)⁻¹ ≤ ((stageDeg u - 2 : ℕ) : ℝ) / stageDeg u := by
  have := stageDeg_min u
  rw [Nat.cast_sub (by omega), sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]
  gcongr
  money only

private lemma Game.single [Pads] (h : Game E S u p M T c q U) (r : Ready S u p T U K) :
    ∃ (L : Amb) (_ : NumberField L) (P : Pt),
      Fine E S u p T L P ∧
      height E P ≤ u.P ^ 2 / (u.D : ℝ)^2 ∧
      Often L (1 - (u.P ^ 200)⁻¹) (fun e : Pad p =>
        ∃ τ ∈ grid u.D, E.rho (.fin e) (P - T.ctr e - τ) < 1) := by
  let t (_ : Unit) : Pt := 0
  have hk := Nat.sub_le (stageDeg u) 2
  obtain ⟨L,_,P,hf,hh,ho⟩ := h.stage r le_rfl
    (fun s hs => good_not_dvd_D (h.good s hs) u)
    (t := t) (fun _ _ _ => Subsingleton.elim ..) (fun _ => (grid u.D).zero_mem) hk
    (by simp only [Fintype.card_unit, one_mul]; have := stageDeg_min u; omega)
    (by money only) le_rfl
    ((h.cheap.trivial ..).mono (by
      grw [h.high, h.csmall]
      money only [hk]))
  refine ⟨L,inferInstance,P,hf,hh.trans ?_, (ho ()).imp (single_ratio u) ?_⟩
  · money only
  · intro e he
    exact near_grid h.pgood (by simpa only [t, sub_zero] using he)

/-- Two prescribed reductions, in the quantitative form used for the seed. -/
theorem approx [Pads] : Approx := by
  intro E S good
  filter_upwards [prepare E S good] with u hu p M T hin
  obtain ⟨_,_,_,_,_,h,r,r'⟩ := hu p M T hin
  exact ⟨h.single r, h.pair r r'⟩

end Seed
end OAI.NumberTheory.ShaFiniteness
