module

public import OAI.NumberTheory.Langlands.Law.Swap.Stack
public import OAI.NumberTheory.Langlands.BiproRat
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-! # Slimming two-sided relations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac
open bipro

variable {A : Ac.{0}} [Abel A] {X Z : A} {Y : Bool → A}
local notation "ν" => Length.sb (len A)

namespace Twin

variable (J : Twin X) (f : ∀ s, Mor X (Y s)) (g : Bool → Mor X Z)

def prune : Twin X := J ⊓ (bipro.map f).ker

theorem project_prune (s) :
    project (prune J f) s ≤ project J s ⊓ (f s).ker := by
  rw [project,Mor.push_le_iff,Mor.pull_inf]
  apply inf_le_inf
  · exact Mor.push_le_iff.mp le_rfl
  · rw [← Mor.pull_bot, ← Mor.pull_bot, ← Mor.seq_pull, ← map_proj, Mor.seq_pull]
    exact Mor.pull_mono _ bot_le

theorem single_prune (s) :
    single (prune J f) s ≤ single J s ⊓ (f s).ker :=
  le_inf (Mor.pull_mono _ inf_le_left)
    ((single_le ..).trans ((project_prune ..).trans inf_le_right))

/-- Force f outputs to zero, return g outputs. -/
def slim : Twin Z := (bipro.map g).push (prune J f)

variable [Measured A]

theorem full_slim (room : len A Z + (∑ s, len A (Y s)) ≤ ν J)
    {r} (lo : ∀ s, ν (single J s ⊓ (f s).ker) ≤ r)
    (both : ∀ s, ν ((project J s ⊓ (f s).ker) ⊓ (g s).ker) ≤ r) :
    Full (slim J f g) (2*r) := by
  have vol : len A Z ≤ ν (prune J f) := by
    have t := (len A).sb_le ((bipro.map f).push J)
    rw [Length.apply_bipro] at t
    unfold prune
    linarith only [(len A).sb_push_add (bipro.map f) J,t,room]
  intro s
  have e : project (slim J f g) s = (g s).push (project (prune J f) s) := by
    simp [project,slim, ← Mor.seq_push]
  rw [e]
  have low := le_trans ((len A).sb_mono (single_prune J f (!s))) (lo _)
  have high := le_trans ((len A).sb_mono (inf_le_inf (project_prune J f s) le_rfl)) (both _)
  have gap : ν (prune J f) - ν ((g s).push (project (prune J f) s)) ≤ 2*r := by
    linarith only [low,high,mass_project (prune J f) s,
      (len A).sb_push_add (g s) (project (prune J f) s)]
  exact ⟨le_trans (sub_le_sub_right ((len A).sb_push_le ..) _) gap,
    le_trans (sub_le_sub_right vol _) gap⟩

theorem defect_slim (x : Bool → Mor X X) (y : ∀ s, Mor (Y s) (Y s)) (z : Bool → Mor Z Z)
    (h : ∀ s, x s ≫ₐ f s = f s ≫ₐ y s)
    (k : ∀ s, g s ≫ₐ z s = x s ≫ₐ g s) :
    defect (slim J f g) (bipro.map z) ≤ defect J (bipro.map x) := by
  refine le_trans (defect_push _ _ (bipro.map x) _ (by simp [map_seq_map,k])) ?_
  apply defect_inter
  rw [Mor.push_le_iff, ← Mor.pull_bot, ← Mor.seq_pull]
  simp only [map_seq_map,h]
  rw [← map_seq_map, Mor.seq_pull]
  exact Mor.pull_mono _ bot_le

end Twin

namespace Syntax

open Bus
variable [QLinear A] (S : Syntax X)
  {I J : Type} [Finite I] [Finite J]
  {K : Bool → Type} [∀ s, Finite (K s)]
  (R : Twin (copies I X)) (f : ∀ s, Matrix (K s) I ℚ) (g : Bool → Matrix J I ℚ)

private theorem row_entry (M : Matrix J I ℚ) (s : Bool) (j : J) (i) :
    S.writes (((flat I X).many Bool).pin i ≫ₐ proj _ s ≫ₐ scalar X M ≫ₐ proj _ j) := by
  rcases i with ⟨t,i⟩
  rw [many_pin,flat_pin,Mor.seq_assoc]
  by_cases e : t = s
  · subst t
    rw [incl_proj_seq, ← entry, entry_scalar]
    exact S.rat _
  · rw [incl_proj_ne_seq _ e, Mor.seq_zero]
    exact S.zero

theorem sees_slim (h : S.Sees ((flat I X).many Bool) R) :
    S.Sees ((flat J X).many Bool)
      (R.slim (fun s => scalar X (f s)) (fun s => scalar X (g s))) := by
  apply Sees.push (a := (flat I X).many Bool)
  swap
  · rintro ⟨s,j⟩ i
    rw [many_tap,flat_tap, ← Mor.seq_assoc (bipro.map _), map_proj, Mor.seq_assoc]
    exact row_entry ..

  apply h.inf
  refine Sees.meet (fun s => (proj _ s ≫ₐ scalar X (f s)).pull ⊥) ?_ ?_
  · intro s
    apply (Sees.bot (flat _ X)).pull
    intro j i
    rw [flat_tap,Mor.seq_assoc]
    exact row_entry ..
  · intro W
    rw [← Mor.pull_bot, ← Mor.push_le_iff, ← Sb.prodPi_bot, Sb.le_prodPi_iff]
    simp only [← Mor.seq_push,map_proj]
    exact forall_congr' (fun _ => Mor.push_le_iff)

end Syntax
end OAI.NumberTheory.Langlands.Law.Swap
