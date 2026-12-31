module

import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Balanced.Balance
public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Axis

/-!
# Balanced lamps and passive ordinary gap
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Supply Fire Cube Mirror
open scoped Ac

namespace Lamp

variable {B : Bench} {p : Lamp B} (h : p.Balanced)

lemma Balanced.deep (h : p.Balanced) (X) : p.deep X = ⊥ := by
  simp [Lamp.deep,h.dark]

namespace Balanced
include h
lemma value (X) : p.ν X = len p.C X := by
  rw [ν,h.factor,h.deep,one_mul]
  simpa using (len p.C).sb_add_quot (⊥ : Sb X)

lemma view : View p.cost p.eval 1 where
  rank X := by rw [p.eye.len_eval,h.scale,one_mul,mul_one]; rfl
  cost f := by
    simp only [cost, short, h.factor, h.unit, one_mul, div_one, mul_one]
    rw [(len p.C).rk_seq_monic _ (by rw [Mor.monic_iff_ker,Sb.ker_proj,h.deep])]
    rfl

end Balanced

private lemma cost_wr {X : B.N} (E) (U : p.Cut X)
    (g : ∃ f : B.Arr X X, (p.eye.map f).range = U) :
    (len p.C).sb (p.wr U E) = (len p.C).sb U * B.rank E := by
  rw [wr,dite_eq_left g]
  rw [p.eye.map_wr]
  change (len p.C).rk _ = _
  rw [p.eye.rk_wr,Length.rk,g.choose_spec]

lemma wrTop {X : B.N} (E) : p.wr (⊤ : p.Cut X) E = ⊤ := by
  apply (len_faithful _).sb_eq le_top
  rw [cost_wr E _ ⟨aid _, by simp⟩]
  simp only [Length.sb_top,p.eye.len_eval,B.rank_tensor,mul_assoc]

lemma wrBot {X : B.N} (E) : p.wr (⊥ : p.Cut X) E = ⊥ := by
  symm
  apply (len_faithful _).sb_eq bot_le
  rw [cost_wr E _ ⟨0, by simp⟩]
  simp

end Lamp

variable {I : Type} {M : Machine I} {n : ℕ} {p : Lamps M} {i : I}
variable {Y : Fin n → I → Tokens} {E : Battery M} {f : ∀ j, StepOp (Y j) E}

theorem gap_cost [GapKit]
    (h : (p i).Balanced)
    {G} (valid : (M.book i).Valid G)
    {A : Vtx n → Tokens}
    (sub : ∀ s, A s ⊆ G)
    (step : ∀ s t j, Step s t j → CatWords (A s) (Y j i) (A t))
    {ρ x} (runs : (Forge.mixer f i).Runs ρ x) (k : ℕ) :
    (p i).ν (tooth f (fun _ => (⊤ : Plate p)) (fun _ => ⊥) i A k) =
      presses (p i).cost (M.book i) A (Forge.mixer f i) k := by
  rw [h.value,tooth]
  rw [show (fun s => (⊤ : Plate p).wr i (A s) (E i)) = fun s => ⊤ from
    funext fun _ => Lamp.wrTop _]
  rw [show (fun s => (⊥ : Plate p).wr i (A s) (E i)) = fun s => ⊥ from
    funext fun _ => Lamp.wrBot _]
  exact (GapKit.raw h.view _ _ (GapKit.bolt_zero valid sub step runs) k).trans (mul_one _)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
