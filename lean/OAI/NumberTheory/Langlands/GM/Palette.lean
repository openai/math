module

public import OAI.NumberTheory.Langlands.GM.Node
public import OAI.NumberTheory.Langlands.GM.WordCoeff

/-!
# Fourier expansion of regular class functions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}


open LAG

def CyclicOn (G : Subgroup Aˣ) (f : Aˣ → ℂ) : Prop :=
  ∀ a ∈ G, ∀ b ∈ G, f (a*b) = f (b*a)

structure Palette (G : Subgroup Aˣ) (f : Aˣ → ℂ) where
  paint : Weight G → Aˣ → ℂ
  s : Finset (Weight G)
  reg : ∀ w, Regular ℂ (paint w)
  sum : ∀ (t : Tor G), ∀ g ∈ G, f (torPoint t * g) = ∑ w ∈ s, t w * paint w g

theorem exists_palette (G : Subgroup Aˣ) {f : Aˣ → ℂ} (hf : Regular ℂ f) :
    Nonempty (Palette G f) := by
  obtain ⟨J,_,_,s,u,v,hv⟩ := coeff_gl hf
  let L := dotProductBilin ℂ ℂ u
  refine ⟨fun w g => L (s.slice w (s.play g v)), s.scores G, fun w => ?_, fun t g _ => ?_⟩
  · exact s.regular_act.linear ((L.comp (s.slice w)).comp ((mulVecBilin ℂ ℂ).flip v))
  rw [hv]
  change L (s.play (torPoint t * g) v) = _
  rw [s.play_mul,s.play_scores,map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul L _ _

namespace Palette
variable {f : (Matrix ι ι ℂ)ˣ → ℂ} (p : Palette G f) {w : Weight G} {g : (Matrix ι ι ℂ)ˣ}

lemma left (h : HasCut G) (hw : w ∈ p.s) (hg : g ∈ G) (t : Tor G) :
    p.paint w (torPoint t * g) = t w * p.paint w g := by
  apply sub_eq_zero.mp
  refine wt_coeff_zero_scalar p.s (fun v => p.paint v (torPoint t * g) - t v * p.paint v g)
    (fun r => ?_) w hw
  simp only [mul_sub,← mul_assoc,Finset.sum_sub_distrib]
  change _ - (∑ v ∈ p.s, (r*t) v * p.paint v g) = 0
  rw [← p.sum _ _ (G.mul_mem (h.tor_mem _) hg), ← p.sum _ _ hg, map_mul, mul_assoc, sub_self]

lemma right (h : HasCut G) (hf : CyclicOn G f) (hw : w ∈ p.s) (hg : g ∈ G) (t : Tor G) :
    p.paint w (g * torPoint t) = t w * p.paint w g := by
  apply sub_eq_zero.mp
  refine wt_coeff_zero_scalar p.s (fun v => p.paint v (g * torPoint t) - t v * p.paint v g)
    (fun r => ?_) w hw
  simp only [mul_sub,← mul_assoc,Finset.sum_sub_distrib]
  change _ - (∑ v ∈ p.s, (r*t) v * p.paint v g) = 0
  rw [← p.sum _ _ (G.mul_mem hg (h.tor_mem _)), ← p.sum _ _ hg, mul_comm r t, map_mul, mul_assoc,
    hf _ (h.tor_mem _) _ (G.mul_mem (h.tor_mem _) hg), mul_assoc, sub_self]
