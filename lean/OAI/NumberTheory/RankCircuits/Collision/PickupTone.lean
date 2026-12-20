/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Pickup
public import OAI.NumberTheory.RankCircuits.Collision.Ducking

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

variable {R} {r : Grove} {S : Session R r}

namespace Pickup
variable {n : ℤ} {s : Slot} {V : z.main.H.Obj} {c : Car V}
variable (A : Pickup S n s c)

lemma seen {f X} (x : (R.car A.sector).Seen f X) :
    c.Seen (fun z' => f (axis (r.θ z) n z', 0)) (A.read.map X) := by
  rw [A.read_eq]
  exact A.passes.seen (S.bar_seen A.thick x)

lemma center : c.Seen 0 A.head := A.seen (R.y_seen A.sector)

variable (P : Phrase)

lemma output_nudged (a) : (A.output P a).Nudged A.head (std P.D) :=
  (R.vote_nudged A.sector P a).map A.read

lemma template_nudged (a) : (A.template P a).Nudged A.head (std P.D) :=
  ((Stage.nudged_add_right _ (A.slope.box.scale _ _)).trans
    ((R.spin_nudged A.sector P a).map A.read)).mono (by
       rw [max_eq_left P.limits.1]
       linarith only [P.limits.2.1,P.limits.2.2])

lemma audible_out (a) : Audible (A.output P a) A.head := audible (A.output_nudged P a)
lemma audible_temp (a) : Audible (A.template P a) A.head := audible (A.template_nudged P a)

variable {x : ℝ} (p : Pitch s.a x) (i : lane)
include p

lemma reading :
    Reading A.slope c P i x (axis (r.θ z) n) (A.template P (iconst _ i)) :=
  ⟨A.silent, A.law ▸ (S.vane.projects n),
    A.slope.glint _ (A.seen (R.spin_seen A.sector P p i)) P.amp_nn⟩

lemma deflect (m : z.main.G.Mod (std P.D * A.lag)) :
    ∃ X, Unison (A.output P (iconst _ i)) X ∧
      X ≤ (A.template P (iconst _ i)).shift (std P.D * A.lag) m := by
  rw [template,output,A.read_eq,A.read_eq,R.vote_eq]
  exact duck A.passes.epi A.volume P.amp_nn
    (S.bar_adjoin _ A.thick (R.spin_seen A.sector P p i) _)
    (A.delay A.drop_spec) m (mul_le_mul_of_nonneg_right (by
      linarith only [P.limits.1,P.limits.2.1,P.limits.2.2]) A.nn)

lemma lower_output (h : A.lag = 0) :
    ∃ X, Unison (A.output P (iconst _ i)) X ∧ X ≤ A.template P (iconst _ i) := by
  simpa only [h,mul_zero,Flag.shift_zero] using A.deflect P p i (by trop)

lemma owe :
    (A.output P (iconst _ i)).nowe (A.template P (iconst _ i)) 0 ≤ₐ[2]
      z.main.G.res (std P.D * A.lag) := by
  obtain ⟨_,u,e⟩ := A.deflect P p i (by trop [A.limited])
  exact u.owe_bound (mul_nonneg P.pos_std.le A.nn) e

end Pickup
end OAI.NumberTheory.RankCircuits.Collision
