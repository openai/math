module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Plane
public import OAI.NumberTheory.RankCircuits.XL.Pit.Lock

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

structure Rotor (E : Face p) where
  gate : Lock p
  first : gate.A 0 = biasLine p
  up : Idx → G p
  down : Idx → G p
  up_ok : Probes E.σ up
  down_ok : Probes E.σ' down
  up_long : E.NorthRow → up = gate.high
  down_long : E.SouthRow → down = gate.high
  up_short : ¬ E.NorthRow → up 1 = 1
  down_short : ¬ E.SouthRow → down 1 = 1
  dry : E.run (up 0) = 0 ∨ E.run (up 1) = 0

lemma rotor (E : Face p) : Nonempty (Rotor E) := by
  obtain ⟨L,f,hl⟩ := Lock.make E.odd (bias_wave E.odd) E.run
  have pair {σ : G p →* F p} (c : Continuous σ) (t : σ (tau p) ≠ 1) :
      ∃ q, Probes σ q ∧ (σ = ω p → q = L.high) ∧ (σ ≠ ω p → q 1 = 1) := by
    by_cases h : σ = ω p
    · subst σ
      exact ⟨_,L.high_ok,fun _ => rfl,fun h => (h rfl).elim⟩
    · obtain ⟨_,hq,h1⟩ := probes_short c t h
      exact ⟨_,hq,fun e => (h e).elim,fun _ => h1⟩
  obtain ⟨q,oq,lq,sq⟩ := pair E.ctσ E.σ_tau
  obtain ⟨r,hr,lr,sr⟩ := pair E.ctσ' E.σ'_tau
  refine ⟨⟨L,f,q,r,oq,hr,lq,lr,sq,sr,?_⟩⟩
  by_cases e : E.σ = ω p
  · rw [lq e]
    exact hl (by rw [← e]; exact E.run_tip)
  · exact Or.inr (by rw [sq e]; exact E.run_tip.one)

namespace Rotor
variable {E : Face p} (R : Rotor E)

abbrev flat := R.gate.flat

lemma bias_flat (i : Idx) : 𝔯 p (bias p (R.flat i)) = if i = 0 then 1 else 0 := by
  rw [show 𝔯 p (bias p (R.flat i)) = biasLine p (R.flat i) from rfl, ← R.first]
  simpa only [eq_comm] using R.gate.flat_val 0 i

def Ice (i : Idx) := E.run (R.up i) ≠ 0

lemma unique {i j} (hi : R.Ice i) (hj : R.Ice j) : i = j := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hj (R.dry.resolve_left hi)).elim
  · exact (hi (R.dry.resolve_left hj)).elim
  · rfl

lemma no_ice_one (n : ¬ E.NorthRow) : ¬ R.Ice 1 :=
  fun h => h (by rw [R.up_short n]; exact E.run_tip.one)

lemma diag_of_no_ice (h : ∀ i, ¬ R.Ice i) (g) : E.r.rho g 0 1 = 0 :=
  (E.run_zero _).mp (congrFun (R.up_ok E.run E.run_tip (fun i => not_ne_iff.mp (h i))) g)

lemma room (h : ∀ i, ¬ R.Ice i) : 1 ≤ E.r.h0 := by
  let t : sl p := ⟨!![1, 0; 0, -1], by rw [mem_sl,Matrix.trace_fin_two]; simp⟩
  have m : t ∈ E.r.fixSl := by
    rw [Resid.mem_fixSl_comm]
    intro g
    apply Matrix.ext
    intro i j
    rw [mm,mm]
    fin_cases i <;> fin_cases j <;> simp [t,E.upper,R.diag_of_no_ice h]
  have : Nontrivial E.r.fixSl :=
    ⟨⟨⟨t,m⟩,0, fun e => (one_ne_zero : (1 : F p) ≠ 0) (congrArg (fun x => x.val.val 0 0) e)⟩⟩
  exact Module.finrank_pos (R := ZMod p) (M := E.r.fixSl)

def block (i : Idx) := teich p (E.run (R.up i))

lemma red_block (i) : 𝔯 p (R.block i) = E.run (R.up i) := red_teich _

lemma unit_block {i} (hi : R.Ice i) : IsUnit (R.block i) :=
  padic_unit_iff.mpr ((R.red_block i).trans_ne hi)

end Rotor
end OAI.NumberTheory.RankCircuits.XL.Pit
