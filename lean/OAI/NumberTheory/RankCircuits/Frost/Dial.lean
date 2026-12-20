/- Changed for OAI.NumberTheory.EllipticRank: stamp parameters and HX wire signature. -/
module

public import OAI.NumberTheory.RankCircuits.Rectangle.Guards
public import OAI.NumberTheory.RankCircuits.Rectangle.SlotOrder
public import OAI.NumberTheory.RankCircuits.Lens.Sized

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open Square HX NSA Growth

set_option synthInstance.maxSize 4096

variable {z : Params} {kx : HX.Sig z.G}

variable {s t u : Slot} {x y : ℝˢ}

/-- Interior cut. -/
@[internal] def Notch (s : Slot) (x : ℝˢ) := s.a < x ∧ x < s.b

namespace Wise
@[internal] abbrev fore (s : Slot) (x : ℝˢ) := s.trim s.a x
@[internal] abbrev aft (s : Slot) (x : ℝˢ) := s.trim x s.b
lemma fore_le (s : Slot) (x : ℝˢ) : fore s x ≤ s := s.trim_le ..
lemma aft_le (s : Slot) (x : ℝˢ) : aft s x ≤ s := s.trim_le ..
end Wise

namespace Notch
open Wise

lemma before (h : Notch s x) : s.Cell s.a x := ⟨le_rfl,h.1.le,h.2.le⟩
lemma after (h : Notch s x) : s.Cell x s.b := ⟨h.1.le,h.2.le,le_rfl⟩
lemma seam (h : Notch s x) : (fore s x).b = x ∧ (aft s x).a = x :=
  ⟨(h.before.trim h.1).2, (h.after.trim h.2).1⟩
lemma apart (h : Notch s x) : (fore s x).Apart (aft s x) :=
  Or.inl (h.seam.1.trans h.seam.2.symm).le
lemma sum (h : Notch s x) : s.mu = (fore s x).mu + (aft s x).mu := by
  rw [fore,aft,h.before.trim_mu h.1,h.after.trim_mu h.2,s.muOn_add,s.muOn_full]

lemma le_fore (h : Notch s x) (ht : t ≤ s) (p : t.b ≤ x) : t ≤ fore s x := by
  rw [Slot.le_def,HB.subset] at ht ⊢
  rw [fore,s.trim_t]
  exact ⟨⟨(h.before.trim h.1).1.le.trans ht.1.1,p.trans h.seam.1.ge⟩,ht.2⟩
lemma le_aft (h : Notch s x) (ht : t ≤ s) (p : x ≤ t.a) : t ≤ aft s x := by
  rw [Slot.le_def,HB.subset] at ht ⊢
  rw [aft,s.trim_t]
  exact ⟨⟨h.seam.2.le.trans p, ht.1.2.trans (h.after.trim h.2).2.ge⟩,ht.2⟩
end Notch

open Wise in
structure Wise (z : Params) {kx : HX.Sig z.G} {C : HX z.G kx} {X : Slot → C.Obj}
    (r : ∀ s t, X s ⟶ₕ X t) : Prop where
  legal_X : Legal X
  legal_r : Legal r
  self {s : Slot} : z.Live s → r s s = Hom.id _
  trans {s t u : Slot} : z.Live s → t ≤ s → u ≤ t → (r t u).comp (r s t) = r s u
  split {s : Slot} {x : ℝˢ} : z.Live s → Notch s x →
    ((r s (fore s x)).pair (r s (aft s x))).Bijective

namespace Wise

variable {C : HX z.G kx} {X Y : Slot → C.Obj}
  {r : ∀ s t, X s ⟶ₕ X t} (w : Wise z r) {o : Obs z.G}

include w

open Classical in
def dial (w : Wise z r) (s : Slot) : RadialView (X s) := fun x =>
  if h : z.Live s ∧ Notch s x then
    (Hom.inv _ (w.split h.1 h.2)).comp ((r s (fore s x)).pair 0)
  else if s.b ≤ x then Hom.id _ else 0

omit w in
@[legal] lemma legal_dial (z : Params) {kx : HX.Sig z.G} (C : HX z.G kx) : Legal (@dial z kx C) := by
  unfold dial; legal

lemma legal : Legal w.dial := by
  exact (((legal_dial z C).app w.legal_X).app w.legal_r).app (by legal)

lemma test (hs : z.Live s) (x : ℝˢ) {a b : (X s).El o}
    (l : ∀ t, t ≤ s → t.b ≤ x → r s t a = r s t b)
    (p : ∀ t, t ≤ s → x ≤ t.a → r s t a = r s t b) : a = b := by
  rcases le_or_gt s.b x with e|e
  · simpa [w.self hs] using l s le_rfl e
  rcases le_or_gt x s.a with f|f
  · simpa [w.self hs] using p s le_rfl f
  have h : Notch s x := ⟨f,e⟩
  apply (w.split hs h).1
  rw [Hom.pair_apply, Hom.pair_apply,
      l _ (fore_le s x) h.seam.1.le, p _ (aft_le s x) h.seam.2.ge]

lemma halves (hs : z.Live s) (h : Notch s x) (a : (X s).El o) :
    r s (fore s x) (w.dial s x a) = r s (fore s x) a ∧
    r s (aft s x) (w.dial s x a) = 0 := by
  rw [dial,dite_eq_left ⟨hs,h⟩, Hom.comp_apply]
  have := Hom.apply_inv (w.split hs h) (((r s (fore s x)).pair 0) a)
  rw [HX.Obj.El.ext_iff] at this
  simpa only [Hom.pair_apply, Hom.zero_apply, HX.Obj.El.fst_pair, HX.Obj.El.snd_pair] using this

lemma start (h : x ≤ s.a) : w.dial s x = 0 := by
  rw [dial,dite_eq_right (fun p => (not_lt_of_ge h) p.2.1),ite_eq_right (not_le.mpr (h.trans_lt s.lt))]

lemma finish (h : s.b ≤ x) : w.dial s x = Hom.id _ := by
  rw [dial,dite_eq_right (fun p => (not_lt_of_ge h) p.2.2),ite_eq_left h]

lemma before (hs : z.Live s) (ht : t ≤ s) (p : t.b ≤ x) (a : (X s).El o) :
    r s t (w.dial s x a) = r s t a := by
  rcases le_or_gt s.b x with e|e
  · rw [w.finish e, Hom.id_apply]
  have l := HB.subset.mp ((Slot.le_def ..).mp ht).1
  have h : Notch s x := ⟨l.1.trans_lt (t.lt.trans_le p), e⟩
  rw [← w.trans hs (fore_le ..) (h.le_fore ht p), Hom.comp_apply, (w.halves hs h a).1,
      Hom.comp_apply]

lemma after (hs : z.Live s) (ht : t ≤ s) (p : x ≤ t.a) (a : (X s).El o) :
    r s t (w.dial s x a) = 0 := by
  rcases le_or_gt x s.a with e|e
  · simp [w.start e]
  have l := HB.subset.mp ((Slot.le_def ..).mp ht).1
  have h : Notch s x := ⟨e,p.trans_lt (t.lt.trans_le l.2)⟩
  rw [← w.trans hs (aft_le ..) (h.le_aft ht p), Hom.comp_apply, (w.halves hs h a).2,
      Hom.apply_zero]

lemma dial_res (hs : z.Live s) (ht : t ≤ s) (x) :
    (r s t).comp (w.dial s x) = (w.dial t x).comp (r s t) := by
  ext a
  rw [Hom.comp_apply,Hom.comp_apply]
  apply w.test (hs.mono ht) x
  · intro u hu p
    rw [w.before (hs.mono ht) hu p]
    rw [← Hom.comp_apply, w.trans hs ht hu, w.before hs (hu.trans ht) p,
        ← Hom.comp_apply, w.trans hs ht hu]
  · intro u hu p
    rw [w.after (hs.mono ht) hu p, ← Hom.comp_apply, w.trans hs ht hu]
    exact w.after hs (hu.trans ht) p a

lemma dial_map {q : ∀ s t, Y s ⟶ₕ Y t} (v : Wise z q)
    (hs : z.Live s) (f : ∀ t, X t ⟶ₕ Y t)
    (comm : ∀ t, t ≤ s → (q s t).comp (f s) = (f t).comp (r s t)) (x) :
    (v.dial s x).comp (f s) = (f s).comp (w.dial s x) := by
  ext a
  rw [Hom.comp_apply,Hom.comp_apply]
  apply v.test hs x
  · intro t ht p
    rw [v.before hs ht p, ← Hom.comp_apply, ← Hom.comp_apply, comm t ht,
        Hom.comp_apply, Hom.comp_apply, w.before hs ht p]
  · intro t ht p
    rw [v.after hs ht p, ← Hom.comp_apply, comm t ht,
        Hom.comp_apply, w.after hs ht p, Hom.apply_zero]

lemma dial_on (hs : z.Live s) : (w.dial s).On s.a s.b where
  legal := w.legal.app (by legal)
  left := w.start le_rfl
  right := w.finish le_rfl
  comp x y := by
    ext a
    rw [Hom.comp_apply]
    apply w.test hs x
    · intro t ht p
      rw [w.before hs ht p]
      rcases le_total y x with h|h
      · rw [min_eq_right h]
      · rw [min_eq_left h, w.before hs ht (p.trans h), w.before hs ht p]
    · intro t ht p
      rw [w.after hs ht p, w.after hs ht ((min_le_left x y).trans p)]

lemma notch_rank (hs : z.Live s) (h : Notch s x) :
    (w.dial s x).rank = (X (fore s x)).dim := by
  have surj : (r s (fore s x)).Surjective := by
    intro o a
    obtain ⟨b,hb⟩ := (w.split hs h).2 (a.pair 0)
    exact ⟨b, by simpa using congrArg HX.Obj.El.fst hb⟩
  have ker : (w.dial s x).ker = (r s (fore s x)).ker := by
    ext a
    rw [Hom.mem_ker,Hom.mem_ker]
    constructor
    · intro ha
      rw [← (w.halves hs h a).1,ha,Hom.apply_zero]
    · intro ha
      apply (w.split hs h).1
      simp [(w.halves hs h a).1,(w.halves hs h a).2,ha]
  rw [← surj.rank,Hom.rank,Hom.rank]
  apply add_left_cancel (a := (w.dial s x).ker.dim)
  rw [Hom.dim_ker_add_range, ker, Hom.dim_ker_add_range]

omit w in
lemma slice_diff {P : C.Obj} {r : RadialView P} {a b : ℝˢ} (h : r.On a b)
    (e : x ≤ y) : (r.slice x y).rank + (r x).rank = (r y).rank := by
  have step := (r x).dim_inf_ker_add_image (r y).range
  rw [inf_comm, ← h.range_slice e] at step
  have image : (r x).image (r y).range = (r x).range := by
    rw [Hom.range, ← Hom.image_comp, h.comp, min_eq_left e]
    rfl
  rwa [image] at step

lemma dial_rank (hs : z.Live s) (k : z.G.R)
    (d : ∀ t, t ≤ s → (X t).dim = k * z.G.res t.mu)
    (c : s.Cell x y) :
    ((w.dial s).slice x y).rank = k * z.G.res (s.muOn x y) := by
  have pref (t : ℝˢ) (p : s.a ≤ t) (q : t ≤ s.b) :
      (w.dial s t).rank = k * z.G.res (s.muOn s.a t) := by
    rcases eq_or_lt_of_le p with rfl|lt
    · simp [w.start (le_refl s.a),Slot.muOn_self,Hom.rank]
      ext; simp [hx_mem, eq_comm]
    rcases eq_or_lt_of_le q with rfl|gt
    · have surj : (Hom.id (X s)).Surjective := by intro _ a; exact ⟨a, by simp⟩
      rw [w.finish le_rfl,surj.rank,d s le_rfl,s.muOn_full]
    have h : Notch s t := ⟨lt,gt⟩
    rw [w.notch_rank hs h, d _ (fore_le ..), fore, h.before.trim_mu h.1]
  apply add_right_cancel (b := (w.dial s x).rank)
  rw [slice_diff (w.dial_on hs) c.2.1, pref x c.1 (c.2.1.trans c.2.2),
      pref y (c.1.trans c.2.1) c.2.2, add_comm, ← mul_add,
      ← Scale.res_add, Slot.muOn_add] <;> trop

end Wise

end OAI.NumberTheory.RankCircuits.Frost
