module

public import OAI.NumberTheory.Langlands.LMS.Stage.HullTheorem
public import OAI.NumberTheory.Langlands.LMS.StabilizeAPI
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.LMS.DyadicMix.MixTransport
import OAI.NumberTheory.Langlands.LMS.Stage.ExtensionJump
import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# Stabilization as an admissible jump
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open Geometry.Langlands

variable {C : Ac.{0}} [Tensor C] [Rows C] {A : Row C}

section
variable {S T : LMS C} (e : S.Embedding T)

private lemma gauss {x : S A} (hx : IsGauss₀ x) : IsGauss₀ (e x) := by
  rw [IsGauss₀, e.dist_zero, ← hx, ← e.map_zero A]
  refine displacement_eq _ _ (integrable_displacement ..) ?_
  intro s
  rw [callPayoff_displacement, ← e.map_shift, e.gap_map]

private lemma fits {x : S A} {g : Gauge} (hx : g.Fits x) : g.Fits (e x) where
  norm := (e.dist_zero _).trans_le hx.norm
  tail ε hε k := by
    have hd : e (S.dyadic x k) = T.dyadic (e x) k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        change e (S.mul (S.dyadic _ _) _) = T.mul (T.dyadic _ _) _
        rw [e.map_mul, ih]
    have ht := mul_nonneg (g.cutoff_nonneg ε) (Real.sqrt_nonneg ((2:ℝ)^k))
    rw [← hd, ← e.map_zero (A.dyadic k), ← dist_chop_self _ _ ht, chop,
      ← e.map_shift, ← e.map_shift, ← e.map_inf, ← e.map_sup, e.dist_map,
      ← chop, dist_chop_self _ _ ht]
    exact hx.tail ε hε k

end


variable {V : Type} {n : V → ℝ} {S T : Stage C n}

def FramedPreserves : Prop :=
  ∀ {D : Ac.{0}} [Tensor D] [Rows D] {G H : LMS D}
    (e : G.Embedding H), e.Framed → Rack.Preserves G H id e.toFun

namespace Stabilize

variable (f : S.Ext T)

abbrev emb : (p : EN.RefSite V) → (S.sys p).Embedding (T.sys p)
  | .gen => f.gen
  | .loc v => f.loc v

@[instance_reducible]
def jump : S.Jump T where
  reg := .id _
  map p := (emb f p).toFun
  centered p _ _ hx := by
    change (T.sys p).Centered (emb f p _)
    rw [Centered, ← (emb f p).map_mul, (emb f p).dist_zero, (emb f p).dist_zero]
    exact hx
  map_zero p := (emb f p).map_zero
  dist_map p _ _ _ _ _ := (emb f p).dist_map ..
  map_act p _ _ e _ _ := (emb f p).map_act e _
  map_mul p _ _ x y _ _ := ((emb f p).map_mul x y).trans ((T.sys p).act_refl _).symm
  map_sun p _ _ _ := by cases p; exact rfl; exact f.solar ..
  d_le _ := EReal.neg_le_neg_iff.mp (f.le _)

lemma admissible (h : FramedPreserves) (hf : f.Framed) : (jump f).Admissible where
  preserves v := h _ (hf.loc v)
  fits p _ _ _ _ := fits (emb f p)

end Stabilize
open Stabilize

lemma stable_mixed [HaveStabilize.{0,0}] (h : FramedPreserves)
    (k : Candidate S) (hs : HasSpectators k.D)
    (hd : ∀ A, (k.row A).dim = 1) (hm : k.j.Mixes) :
    ∃ l : Candidate S, l.T.Stable ∧ (∀ A, (l.row A).dim = 1) ∧ l.j.Mixes := by
  obtain ⟨T, hT, f, hf⟩ := HaveStabilize.extend hs k.T
  refine ⟨k.extend _ (admissible f h hf), hT, hd, fun A m => ?_⟩
  exact (hm A m).postcomp f.gen.toFun (fun x y _ _ => f.gen.dist_map x y)
    (fun _ => gauss f.gen)

end OAI.NumberTheory.Langlands.LMS.Stage
