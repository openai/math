/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Stage
public import OAI.NumberTheory.RankCircuits.Collision.Book

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096

open Pas Prism Assembly ScaleSeq
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W U : C.Obj}
namespace Stage
variable {s : Stage V} {t : Stage W}

/-- Board budget (weak). -/
structure Printed (s : Stage V) : Prop where
  large : QS 400000 < G
  covers : s.board.Covers (fun M => zHt M ≼ 1)
  box : s.P.box (1/2)

/-- Packability at scale g. -/
structure Sound (g : Scale) (s : Stage V) : Prop extends Printed s where
  ys : File g s.board s.y
  Ps : File g s.board s.P
  turns : ∀ ⦃w v : Paint lane⦄, (∀ i, w i ≼ 1) → (∀ i, v i ≼ 1) →
    ∀ ⦃M⦄, zHt M = 0 → Fits M w v →
      SemiconjBy (s.board.seat M) (s.turn w).hom (s.turn v).hom

/-- Intertwining across stages, at raw leakage level. -/
structure Link (g : Scale) (s : Stage V) (f : V ⟶ₕ W) (t : Stage W) : Prop where
  ys : Hears g s.y f t.y
  Ps : Hears g s.P f t.P
  turn : ∀ ⦃w : Paint lane⦄, (∀ i, w i ≼ 1) →
    f.comp (s.turn w).hom = (t.turn w).hom.comp f
  mask : ∀ c, f.comp (s.board.mask c) = (t.board.mask c).comp f

lemma ask_finite (d q) {ε} (he : ε ≼ 1) (i) : ask d q ε i ≼ 1 := by
  trop [ask_le d q ε i]

lemma murmur_finite (d) {ε} (he : ε ≼ 1) (i) : murmur d ε i ≼ 1 := by
  trop [murmur_le d ε i]


lemma comp_finite {w : Paint lane} (hw : ∀ i, w i ≼ 1) (r : Reindex) (i) :
    icomp w r i ≼ 1 := by rw [icomp_apply]; exact hw _

lemma Printed.lip_box (h : Printed s) (d q r) :
    (s.board.stripe (icomp (lip d q) r)).box (std (halfWidth d q)) ∧
    (s.board.stripe (- icomp (lip d q) r)).box (std (halfWidth d q)) := by
  obtain ⟨p,n⟩ := lip_printable d q r h.large
  constructor
  · refine (h.covers.stripe p).box h.covers (fun i => ?_)
    rw [icomp_apply]
    trop only [lip_bounds d q (r i)]
  · refine (h.covers.stripe n).box h.covers (fun i => ?_)
    rw [show (- icomp (lip d q) r) i = -lip d q (r i) by standardize; rfl]
    trop only [lip_bounds d q (r i)]

namespace Sound

variable (h : Sound g s)
include h

lemma run {w : Paint lane} (hw : ∀ i, w i ≼ 1) :
    Book g s.board (fun r => s.run (icomp w r)) :=
  h.ys.book.smul (u := fun r => s.turn (icomp w r)) (by legal)
    (fun d e _ hp hf => h.turns (comp_finite hw d) (comp_finite hw e) hp (hf.map w))


lemma spin (d q) {ε} (he : ε ≼ 1) :
    Book g s.board (s.spin d q ε) := by
  have pos : Book g s.board (fun r => s.board.stripe (icomp (lip d q) r)) := by
    refine ⟨by legal, fun r => (h.lip_box d q r).1.fits (by rtrop only), ?_⟩
    intro r t M hm hf
    exact Hears.via ((h.covers.stripe (lip_printable d q r h.large).1).image h.covers
      (h.covers.stripe (lip_printable d q t h.large).1) (by trop) (hf.map _))
  have neg : Book g s.board (fun r => s.board.stripe (- icomp (lip d q) r)) := by
    refine ⟨by legal, fun r => (h.lip_box d q r).2.fits (by rtrop only), ?_⟩
    intro r t M hm hf
    refine Hears.via ((h.covers.stripe (lip_printable d q r h.large).2).image h.covers
      (h.covers.stripe (lip_printable d q t h.large).2) (by trop) ?_)
    standardize with hf
    intro i j h'
    simp [hf i j h']
  unfold Stage.spin spinVote
  refine Book.seg (Book.inf (Book.sup (h.run (ask_finite d q he)) ?_) ?_)
    (Book.inf (Book.sup (h.run (murmur_finite d he)) (h.ys.book.add neg))
      (h.ys.book.add pos)) _
  all_goals exact h.ys.book.shift (by rtrop only)


lemma vote (d q j) {ε} (he : ε ≼ 1) :
    Book g s.board (s.vote d q j ε) := by
  change Book _ _ (fun r => s.spin d q ε r + s.P.scale (std (rampAmt d q j)))
  exact (h.spin d q he).add (h.Ps.book.scale (by rtrop only))

end Sound

namespace Link

variable {f : V ⟶ₕ W} (h : Link g s f t)
include h

lemma run {w : Paint lane} (hw : ∀ i, w i ≼ 1) :
    Hears g (s.run w) f (t.run w) :=
  h.ys.smul (h.turn hw)

lemma stripe (a : Printed s) (b : Printed t) {w : Paint lane} (hw : Printable G w) :
    Hears g (s.board.stripe w) f (t.board.stripe w) := by
  refine Hears.via fun u => ?_
  rw [a.covers.stripe hw u, b.covers.stripe hw u,  Hom.range, ← Hom.image_comp, h.mask, Hom.image_comp]
  exact Hom.image_le_range _ _


lemma spin (a : Printed s) (b : Printed t) (d q) {ε} (he : ε ≼ 1) (r) :
    Hears g (s.spin d q ε r) f (t.spin d q ε r) := by
  obtain ⟨p,n⟩ := lip_printable d q r a.large
  unfold Stage.spin spinVote
  exact (((h.run (comp_finite (ask_finite d q he) r)).sup (h.ys.shift _ _)).inf
    (h.ys.shift _ _)).seg (((h.run (comp_finite (murmur_finite d he) r)).sup
      (h.ys.add (h.stripe a b n))).inf (h.ys.add (h.stripe a b p))) _

lemma vote (a : Printed s) (b : Printed t) (d q j) {ε} (he : ε ≼ 1) (r) :
    Hears g (s.vote d q j ε r) f (t.vote d q j ε r) := by
  simp only [vote_eq]
  exact (h.spin a b d q he r).add (h.Ps.scale (by rtrop only))

end Link
end Stage
end OAI.NumberTheory.RankCircuits.Collision
