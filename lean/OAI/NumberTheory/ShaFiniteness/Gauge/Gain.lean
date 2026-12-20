module
public import OAI.NumberTheory.ShaFiniteness.Fee.Good

/-!
# Gain comparing lattices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open Filter OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

open Classical Tower WC.Bundle
variable {D : Script}

def bad (D : Script) : Finset Nat.Primes :=
  (show {p | ¬ Unram D.K p}.Finite from cofinite_unram D.K).toFinset

@[simp] theorem mem_bad (p) : p ∈ bad D ↔ ¬ Unram D.K p := Set.Finite.mem_toFinset _

namespace Plate
variable {W : WC D.wt} [W.Sound] {s : Stamp} (P : Plate D W s)

def bleed (L : P.Bases) (X : P.obj.Cut) (p : Nat.Primes) :=
  ∑ v : FinEmb D.K p, D.wt ⟨p,v⟩ * (P.red ⟨p,v⟩ X).idx (P.enf ⟨p,v⟩) (L ⟨p,v⟩)

def gain (L : P.Bases) (X : P.obj.Cut) := ∑ p ∈ bad D, P.bleed L X p

theorem price_gain {X} (h : P.Good X) (w : ℝ) (L : P.Bases)
    (i : ∀ᶠ u in cofinite, L u = P.base u)
    (e : ∀ u, Unram D.K u.1 → L u = P.enf u) :
    (P.sep w).price X = ((P.can w).modify L i).price X + P.gain L X := by
  let A := (P.can w).modify L i
  let t : Finset (FinPlace D.K) := (bad D).sigma fun _ => Finset.univ
  have j : ∀ᶠ u in cofinite, P.enf u = A.base u :=
    (P.enf_fin.and i).mono fun _ h => h.1.trans h.2.symm
  have g : A.Good X := ((P.can w).good_modify).mpr (h.can _)
  apply price_eq
  change (A.modify P.enf j).deg X = ↑(A.price X + P.gain L X)
  rw [deg_modify_sum A P.enf j t, g.price, Finset.sum_sigma, WithBot.coe_add]
  · rfl
  · intro u hu
    exact (e _ (by simpa [t] using hu)).symm

theorem price_gain_can {X} (h : P.Good X) (w) :
    (P.sep w).price X = (P.can w).price X + P.gain P.base X :=
  P.price_gain h w _ (Eventually.of_forall fun _ => rfl) (fun _ k => (P.enf_eq k).symm)

theorem bleed_sub_le {X Y} (h : X ≤ Y) (p) :
    P.bleed P.base Y p - P.bleed P.base X p ≤
      (len Y - len X) * s.ram D p := by
  rw [bleed, bleed, ←Finset.sum_sub_distrib]
  apply le_trans (Finset.sum_le_sum (g := fun v =>
    D.wt ⟨p,v⟩ * ((len Y - len X) * s.ram D p)) ?_)
  · rw [←Finset.sum_mul, D.sum_wt, one_mul]
  intro v _
  rw [←mul_sub]
  apply mul_le_mul_of_nonneg_left _ (D.wt_pos _).le
  let u : FinPlace D.K := ⟨p,v⟩
  have le := Sub.idx_mono (P.red_mono u h) (P.ram u)
  have e (Z) := (P.red u Z).idx_add (P.enf u) (P.base u)
    ((P.enf u).down (s.ram D u.1))
  simp only [Sub.idx_down, P.rank_red, u] at e le
  linarith [e X,e Y]

theorem gain_sub_le {X Y} (h : X ≤ Y) :
    P.gain P.base Y - P.gain P.base X ≤
      (len Y - len X) * (6 * s.t * rdLog D.K / s.a) := by
  rw [gain,gain, ← Finset.sum_sub_distrib, rdLog_sum (bad D)
    (fun p hp => by simpa using hp), Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_le_sum (fun p _ => P.bleed_sub_le h p)

end Plate

namespace Cabinet
variable (C : Cabinet D) (s : C.menu) (p : Fee.Probe D)

theorem price_gain {X} (h : (C.slot s).Good X) (w) :
    ((C.slot s).sep w).price X = (C.shrunk s p w).price X +
      (C.slot s).gain (C.shrink s p) X := by
  apply (C.slot s).price_gain h
  intro u k
  rw [(C.slot s).enf_eq k]
  exact C.shrink_eq s p ((C.slot s).enf_eq k)

end Cabinet
end OAI.NumberTheory.ShaFiniteness
