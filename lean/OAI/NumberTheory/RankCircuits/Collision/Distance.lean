/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Sound
public import OAI.NumberTheory.RankCircuits.Assembly.Nudge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096

open Pas Prism Assembly ScaleSeq
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W U : C.Obj}
namespace Stage
variable {s : Stage V} {t : Stage W}

open HX.Obj.Flag

lemma nudged_add_right (X : V.Flag) {Y : V.Flag} {a} (hy : Y.box a)
    (ma : G.Mod a := by score_mod) :
    (X+Y).Nudged X a := by
  obtain ⟨l,r⟩ := (within_iff _ _ _ ma.neg ma).mp hy
  exact Nudged.of_bracket (mk := ma) (by rw [← plus_const]; exact add_mono le_rfl l)
    (by rw [← plus_const]; exact add_mono le_rfl r)

variable (d : Recipe) (q : Strip) (j : ℕ) (ε : ℝˢ)


lemma Printed.spin_nudged (h : Printed s) (r) :
    (s.spin d q ε r).Nudged s.y (std (halfWidth d q)) := by
  obtain ⟨p,n⟩ := h.lip_box d q r
  have k := nudged_add_right s.y p
  have l := nudged_add_right s.y n
  have pos : 0 < std (halfWidth d q) := by standardize; exact half_pos ..
  unfold Stage.spin spinVote
  refine Nudged.of_bracket (mk := by rtrop only) ?_ ?_
  · refine (seg_self _ (1/2)).ge.trans ?_
    exact seg_mono (le_inf le_sup_right (shift_mono le_rfl (by trop only [pos])))
      (le_inf (l.symm.shift_le.trans le_sup_right) k.symm.shift_le)
  · refine le_trans ?_ (seg_self _ (1/2)).le
    exact seg_mono inf_le_right (inf_le_right.trans k.le_shift)

lemma Printed.vote_nudged (h : Printed s) (hj : j ≤ d.N) (r) :
    (s.vote d q j ε r).Nudged s.y (3/2 * std (halfWidth d q)) := by
  rw [vote_eq]
  refine ((nudged_add_right _ (h.box.scale _ _)).trans (h.spin_nudged d q ε r)).mono ?_
  standardize
  unfold halfWidth
  cash only [rampAmt_le d q hj, rampAmt_nn d q j]


lemma mix_const (w : Paint lane) (i) :
    icomp w (iconst lane i) = iconst lane (w i) := by standardize; rfl

lemma Printed.spin_scalar (h : Printed s) (i : lane) :
    s.spin d q ε (iconst _ i) =
      let a := std (halfWidth d q)
      let b := lip d q i
      have mb : G.Mod b := by unfold b; trop [lip_finite d q i]
      let X := s.run (iconst _ (ask d q ε i))
      let Y := s.run (iconst _ (murmur d ε i))
      ((X ⊔ s.y.shift (-a) (by unfold a; rtrop only)) ⊓
        s.y.shift a (by unfold a; rtrop only)).seg
          ((Y ⊔ s.y.shift (-b) mb.neg) ⊓ s.y.shift b mb) (1/2) := by
  obtain ⟨p,n⟩ := lip_printable d q (iconst lane i) h.large
  have neg : -iconst lane (lip d q i) = iconst lane (-lip d q i) := by standardize; rfl
  rw [mix_const] at p n
  rw [neg] at n
  have mb : G.Mod (lip d q i) := by trop [lip_finite d q i]
  simp only [Stage.spin, spinVote, mix_const, neg,
    (h.covers.stripe p).eq (h.covers.stripe_const (ma := mb)),
    (h.covers.stripe n).eq (h.covers.stripe_const (ma := mb.neg)),
    plus_const]

end Stage
end OAI.NumberTheory.RankCircuits.Collision
