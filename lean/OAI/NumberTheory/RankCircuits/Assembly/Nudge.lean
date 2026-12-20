/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Flags.Via

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag

open NSA Growth
set_option synthInstance.maxSize 4096


variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}

structure Nudged (X Y : V.Flag) (k : ℝˢ) : Prop where
  cut (t) : X.cut t ≤ Y.cut (t-k)
  back (t) : Y.cut t ≤ X.cut (t-k)

namespace Nudged

variable {X Y Z T : V.Flag} {k l : ℝˢ}

theorem symm (h : X.Nudged Y k) : Y.Nudged X k := ⟨h.back,h.cut⟩

theorem refl (X : V.Flag) : X.Nudged X 0 := ⟨by simp,by simp⟩

theorem mono (h : X.Nudged Y k) (e : k ≤ l) : X.Nudged Y l :=
  ⟨fun t => (h.cut t).trans (Y.antitone (by trop)),
    fun t => (h.back t).trans (X.antitone (by trop))⟩

theorem trans (h : X.Nudged Y k) (i : Y.Nudged Z l) : X.Nudged Z (k+l) := by
  constructor
  · intro t; rw [← sub_sub]; exact (h.cut _).trans (i.cut _)
  · intro t; rw [add_comm,← sub_sub]; exact (i.back _).trans (h.back _)

theorem box (h : X.Nudged Y k) (y : Y.box l) : X.box (l+k) where
  low {t} ht := by
    have := h.back (t+k)
    rwa [y.low (by trop),add_sub_cancel_right,top_le_iff] at this
  high ht := le_bot_iff.mp ((h.cut _).trans_eq (y.high (by trop)))


theorem le_shift (h : X.Nudged Y k) (mk : G.Mod k := by score_mod) : X ≤ Y.shift k mk :=
  fun t => by rw [cut_shift]; exact h.cut t

theorem shift_le (h : X.Nudged Y k) (mk : G.Mod k := by score_mod) :
    X.shift (-k) mk.neg ≤ Y :=
  fun t => by rw [cut_shift]; simpa using h.cut (t+k)

theorem of_shift {mk : G.Mod k}
    (h : X ≤ Y.shift k mk) (i : Y ≤ X.shift k mk) : X.Nudged Y k :=
  ⟨fun t => by simpa using h t, fun t => by simpa using i t⟩

theorem of_bracket {mk : G.Mod k}
    (h : Y.shift (-k) mk.neg ≤ X) (i : X ≤ Y.shift k mk) : X.Nudged Y k :=
  ⟨fun t => by simpa using i t, fun t => by simpa using h (t-k)⟩

theorem map {κD : HX.Sig G} {D : HX G κD} {U : D.Obj} (h : X.Nudged Y k) (f : CutMap V U) :
    (f.map X).Nudged (f.map Y) k :=
  ⟨fun t => f.mono (h.cut t),fun t => f.mono (h.back t)⟩

theorem move (h : X.Nudged Y k) (u : V ≃ₕ W) :
    (u.move X).Nudged (u.move Y) k := h.map u.cutMap

theorem d₁ (h : X.Nudged Y k) (mk : G.Mod k := by score_mod) :
    X.d₁ Y ≤ max (G.res k) 0 * V.dim :=
  d₁_le_of_bracket (h.shift_le mk) (h.symm.le_shift mk)


theorem inf (h : X.Nudged Y k) (i : Z.Nudged T k) : (X ⊓ Z).Nudged (Y ⊓ T) k :=
  ⟨fun t => inf_le_inf (h.cut t) (i.cut t),fun t => inf_le_inf (h.back t) (i.back t)⟩

theorem sup (h : X.Nudged Y k) (i : Z.Nudged T k) : (X ⊔ Z).Nudged (Y ⊔ T) k :=
  ⟨fun t => sup_le_sup (h.cut t) (i.cut t),fun t => sup_le_sup (h.back t) (i.back t)⟩

theorem add (h : X.Nudged Y k) (i : Z.Nudged T l) : (X + Z).Nudged (Y + T) (k+l) :=
  ⟨fun _ => cut_add_le.mpr fun x y e =>
    (inf_le_inf (h.cut x) (i.cut y)).trans (le_cut_add (by trop)),
   fun _ => cut_add_le.mpr fun x y e =>
    (inf_le_inf (h.back x) (i.back y)).trans (le_cut_add (by trop))⟩

theorem scale (h : X.Nudged Y k) (s) (m : G.Mod s := by score_mod) :
    (X.scale s m).Nudged (Y.scale s m) (max s 0 * k) := by
  rcases le_or_gt s 0 with e | e
  · rw [max_eq_right e,zero_mul,scale_of_nonpos e,scale_of_nonpos e]
    exact refl _
  · constructor <;> intro t <;>
      rw [cut_scale e,cut_scale e,sub_div,max_eq_left e.le,mul_div_cancel_left₀ k e.ne']
    · exact h.cut _
    · exact h.back _


theorem shift (h : X.Nudged Y k) (s) (m : G.Mod s := by score_mod) :
    (X.shift s m).Nudged (Y.shift s m) k := by
  constructor <;> intro <;> rw [cut_shift,cut_shift,sub_right_comm _ k]
  · exact h.cut _
  · exact h.back _

theorem seg (h : X.Nudged Y k) (i : Z.Nudged T l) {t : ℝˢ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    (X.seg Z t).Nudged (Y.seg T t) ((1-t)*k+t*l) :=
  ((h.scale _ _).add (i.scale _ _)).mono (by
    rw [max_eq_left lo,min_eq_left hi,max_eq_left (sub_nonneg.mpr hi),max_eq_left lo])
