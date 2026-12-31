module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Cash
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Voucher
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchOn

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Counter.Cash
open Mint

open AG Lab

variable {R : Roster} {S : Shape R} {τ : Type}

variable {P : Counter S Unit} {M : ℝ} (f : Cash P τ M) {X : Node R.k}

def win (w : Window X P) : Window X f.dst := ⟨w.f,w.map⟩

variable [Finite τ] {w : Window X P} {s : P.desk.Script} {j : ℕ}

lemma pushes {x} (h : w.Matches s j x) :
    (f.win w).Matches (f.hom.script s) j x := by
  intro d A hA
  obtain ⟨d,a,mem,rfl,rfl⟩ := f.hom.mem_script.mp hA
  have e z : f.hom.poly (expPart j z) = expPart j (f.vec z) := by
    rw [expPart, map_rat_smul, map_pow, ← Desk.deriv, f.hom.poly_deriv]; rfl
  change w.view.MatchOn f.dst.H j (P.M.supp (P.costs.eCost d)) (w.gaze.kPull x) _
  exact (h mem).remap f.vec f.hom.poly f.H_vec e

lemma voucher [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    {α} (h : w.Voucher s j α) :
    (f.win w).Voucher (f.hom.script s) j α := by
  obtain ⟨t,tj,r,hr⟩ := h.reach f.good (orthant_pos.mpr (fun _ => zero_lt_one) :
    (orthant Unit).Pos 1)
  obtain ⟨x,k,z⟩ := h.witness
  exact ⟨⟨t,tj,_,1,orthant_nn.mpr (fun _ => zero_le_one),f.cheap hr⟩,x,f.pushes k,z⟩

end Counter.Cash
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
