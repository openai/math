/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Speaker
public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Stats

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096

open Stairs ScaleSeq
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W U : C.Obj}

lemma some_cell (G : Scale) : Nonempty (grid G).cell :=
  ⟨(grid G).cellAt 0 ⟨by rw [lo]; norm_num, by rw [hi]; norm_num⟩⟩

lemma some_average (f : (grid G).cell → G.R) (l : Legal f := by legal) :
    ∃ i, |avg f| ≤ |f i| := by
  have := some_cell G
  have h : Legal (fun i => |f i|) := by legal
  obtain ⟨i,h⟩ := h.exists_max
  exact ⟨i,avg_abs h⟩

lemma frac_inv (h₁ : QS 400000 ≤ g) (h₂ : g ≤ G) (i : (grid G).cell) :
    g.Mod (frac i)⁻¹ := by
  have bounds := (frac_spec i).2
  rw [step_of G (by trop)] at bounds
  trop

variable {tail : ℝˢ → V.Sub} {P : V.Flag}

lemma neutral (F : Follows tail P) (X : V.Flag)
    (h : ∀ i, g.Tiny (profile tail X i)) : g.Tiny (P.pair X) := by
  obtain ⟨i,e⟩ := some_average _ (F.profile_legal X)
  rw [F.pair]
  rtrop only [h i,e]

lemma neutral_diff (F : Follows tail P) (X Y : V.Flag)
    (h : ∀ i, g.Tiny (profile tail X i - profile tail Y i : G.R)) :
    g.Tiny (P.pair X - P.pair Y : G.R) := by

  have lx : Legal (profile tail X) := F.profile_legal X
  have ly : Legal (profile tail Y) := F.profile_legal Y
  obtain ⟨i,e⟩ := some_average (fun i => profile tail X i - profile tail Y i)
  rw [F.pair,F.pair,← avg_sub _ _ lx ly]
  rtrop only [h i,e]

lemma profile_kernel (X : V.Flag) (i : (grid G).cell)
    {f : V ⟶ₕ W} (p : f.Surjective) (e : tail (frac i) = f.ker) :
    profile tail X i = G.res (frac i)*X.tr - (p.push X).tr := by
  rw [profile,e,moment_kernel p, wish_eq]
  ring

end OAI.NumberTheory.RankCircuits.Collision
