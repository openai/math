module

public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Kit
public import OAI.NumberTheory.RankCircuits.Flags.UI
public import OAI.NumberTheory.RankCircuits.NSA.ShadowPart

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Velo

open Arena Growth NSA St
variable {g : Scale} {A : Arena g} {V : A.Obj}


/-- Tangent chart at a point of a unit-mass object. -/
structure Focus (V : A.Obj) where
  center : V.Pt
  mass : V.mass = 1

namespace Focus

/-- Points of a tangent space: flags with UI squared displacement
from the basepoint, modulo infinitesimal RMS distance. Presented
as equivalence classes. -/
@[ext]
structure Tang (C : Focus V) where
  Seen : V.Pt → Prop
  exists_seen : ∃ X, Seen X
  ui {X} : Seen X → X.UI C.center
  seen_iff {X Y} : Seen X → (Seen Y ↔ Y.d X ≺ 1)

variable {C : Focus V} {X Y : V.Pt}

/-- Project a flag. -/
def proj (C : Focus V) (X : V.Pt) (h : X.UI C.center) : C.Tang where
  Seen Y := Y.d X ≺ 1
  exists_seen := ⟨X, by rw [X.d_self]; trop⟩
  ui k := (Pt.UI.of_tiny k).trans h
  seen_iff {U W} k := by trop [W.abs_d_sub_pair W U X, W.d_self]

lemma seen_proj (C : Focus V) {X : V.Pt} (h : X.UI C.center) : (C.proj X h).Seen X := by
  change X.d X ≺ 1
  rw [X.d_self]
  trop


namespace Tang

def out (x : C.Tang) : V.Pt := x.exists_seen.choose
lemma rep (x : C.Tang) : x.Seen x.out := x.exists_seen.choose_spec
lemma out_ui (x : C.Tang) : x.out.UI C.center := x.ui x.rep

instance : Zero C.Tang := ⟨C.proj C.center (.refl _)⟩
lemma seen_zero (C : Focus V) : (0:C.Tang).Seen C.center := C.seen_proj _

namespace Seen
variable {x y : C.Tang}

lemma unique (h : x.Seen X) (k : y.Seen X) : x = y := by
  apply Tang.ext
  funext Y
  exact propext ((x.seen_iff h).trans (y.seen_iff k).symm)

lemma eq (h : x.Seen X) (k : y.Seen Y) : x = y ↔ X.d Y ≺ 1 :=
  ⟨fun e => (y.seen_iff k).mp (e ▸ h), fun d => h.unique ((y.seen_iff k).mpr d)⟩

lemma of_tiny (h : x.Seen X) (e : Y.d X ≺ 1) : x.Seen Y := (x.seen_iff h).mpr e
lemma tiny (h : x.Seen X) (k : x.Seen Y) : X.d Y ≺ 1 := (h.eq k).mp rfl
lemma to_out (h : x.Seen X) : X.d x.out ≺ 1 := h.tiny x.rep
lemma from_out (h : x.Seen X) : x.out.d X ≺ 1 := x.rep.tiny h

lemma ui (h : x.Seen X) : X.UI C.center := x.ui h
lemma ui₂ (h : x.Seen X) (k : y.Seen Y) : X.UI Y := h.ui.trans k.ui.symm
lemma bdd (h : x.Seen X) (k : y.Seen Y) : X.d Y ≼ 1 := (h.ui₂ k).bdd (by trop [C.mass])

end Seen

variable {x y : C.Tang}

instance : LE C.Tang := ⟨fun x y => x.out.tail y.out 0 ≺ 1⟩

lemma Seen.le (h : x.Seen X) (k : y.Seen Y) : x ≤ y ↔ X.tail Y 0 ≺ 1 := by
  change x.out.tail y.out 0 ≺ 1 ↔ _
  trop [X.abs_tail_sub Y x.out y.out 0, h.to_out, k.to_out]

lemma Seen.mono (h : x.Seen X) (k : y.Seen Y) (l : X ≤ Y) : x ≤ y := by
  rw [h.le k, (X.tail_eq_zero Y 0).mpr (by simpa)]
  trop

instance : PartialOrder C.Tang where
  le_refl x := x.rep.mono x.rep le_rfl
  le_trans x y z := by
    rw [x.rep.le y.rep, y.rep.le z.rep, x.rep.le z.rep]
    have t := x.out.tail_triangle y.out z.out 0 0
    rw [add_zero] at t
    trop
  le_antisymm x y := by
    rw [x.rep.le y.rep, y.rep.le x.rep, x.rep.eq y.rep]
    have t := x.out.tail_sum y.out 0
    rw [neg_zero, Pt.shift_zero] at t
    trop

instance : Max C.Tang := ⟨fun x y =>
  C.proj (x.out ⊔ y.out) (by simpa using x.out_ui.sup y.out_ui)⟩

lemma Seen.sup (h : x.Seen X) (k : y.Seen Y) : (x ⊔ y).Seen (X ⊔ Y) := by
  change (X ⊔ Y).d (x.out ⊔ y.out) ≺ 1
  trop [X.d_sort Y x.out y.out, h.to_out, k.to_out]

instance : Min C.Tang := ⟨fun x y =>
  C.proj (x.out ⊓ y.out) (by simpa using x.out_ui.inf y.out_ui)⟩

lemma Seen.inf (h : x.Seen X) (k : y.Seen Y) : (x ⊓ y).Seen (X ⊓ Y) := by
  change (X ⊓ Y).d (x.out ⊓ y.out) ≺ 1
  trop [X.d_sort Y x.out y.out, h.to_out, k.to_out]

instance : Lattice C.Tang where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_sup_left x y := x.rep.mono (x.rep.sup y.rep) le_sup_left
  le_sup_right x y := y.rep.mono (x.rep.sup y.rep) le_sup_right
  inf_le_left x y := (x.rep.inf y.rep).mono x.rep inf_le_left
  inf_le_right x y := (x.rep.inf y.rep).mono y.rep inf_le_right
  sup_le x y z := by
    rw [x.rep.le z.rep, y.rep.le z.rep, (x.rep.sup y.rep).le z.rep]
    have h := x.out.tail_sort y.out z.out z.out 0
    rw [sup_idem, inf_idem] at h
    trop
  le_inf x y z := by
    rw [x.rep.le y.rep, x.rep.le z.rep, x.rep.le (y.rep.inf z.rep)]
    have h := x.out.tail_sort x.out y.out z.out 0
    rw [sup_idem, inf_idem] at h
    trop

/-- Manipulate an ordered pair with exactly ordered representatives. -/
lemma reps_le (l : x ≤ y) : ∃ X Y, x.Seen X ∧ y.Seen Y ∧ X ≤ Y :=
  ⟨_,_,x.rep,sup_eq_right.mpr l ▸ (x.rep.sup y.rep), le_sup_left⟩


def segment (x y : C.Tang) (t : ℝ) : C.Tang :=
  C.proj (x.out.seg y.out (g.ofReal t)) (by simpa using x.out_ui.seg y.out_ui (g.ofReal t))

lemma Seen.segment (h : x.Seen X) (k : y.Seen Y) (t : ℝ) :
    (x.segment y t).Seen (X.seg Y (g.ofReal t)) := by
  suffices ∀ a : g.R, (X.seg Y a).d (x.out.seg y.out a) ≺ 1 from this _
  intro a
  let b := min (max a 0) 1
  have bp : 0 ≤ b := by trop +zetaDelta
  have bu : b ≤ 1 := by trop +zetaDelta
  have e (U W : V.Pt) : U.seg W a = U.seg W b := (U.seg_eq W bp bu).symm
  rw [e,e x.out]
  trop [h.to_out, k.to_out, X.d_seg_diag Y x.out y.out bp bu]

def translate (x : C.Tang) (c : ℝ) : C.Tang :=
  C.proj (x.out.shift (g.ofReal c)) ((Pt.UI.shift x.out (by trop)).trans x.out_ui)

lemma Seen.translate (h : x.Seen X) (c : ℝ) :
    (x.translate c).Seen (X.shift (g.ofReal c)) := by
  change (X.shift _).d (x.out.shift (g.ofReal c)) ≺ 1
  rw [Pt.d_shift_shift]
  exact h.to_out


def delta (x y : C.Tang) := sts (x.out.d y.out)
def square (x y : C.Tang) := (x.delta y)^2
def trace (x : C.Tang) := sts (x.out.tr - C.center.tr)

namespace Seen

lemma delta (h : x.Seen X) (k : y.Seen Y) : HasSt (X.d Y) (x.delta y) := by
  apply (has_sts (x.rep.bdd y.rep)).of_approx
  trop [X.abs_d_sub_pair x.out Y y.out, h.to_out, k.to_out]

lemma sq (h : x.Seen X) (k : y.Seen Y) : HasSt (X.d Y ^ 2) (x.square y) :=
  (h.delta k).pow 2

lemma trace (h : x.Seen X) : HasSt (X.tr - C.center.tr) x.trace := by
  have m : V.mass.sqrt ≼ 1 := by trop [V.mass.sqrt_props,C.mass]
  apply (has_sts (by
    trop [x.out.abs_tr_sub C.center,x.rep.bdd (seen_zero C)])).of_approx
  trop [X.abs_tr_sub x.out,h.to_out]

lemma diff (h : x.Seen X) (k : y.Seen Y) :
    HasSt (X.tr - Y.tr) (x.trace - y.trace) := by simpa using h.trace.sub k.trace

lemma le_owe (h : x.Seen X) (k : y.Seen Y) :
    x ≤ y ↔ X.owe Y 0 ≺ 1 := by
  rw [h.le k]
  constructor
  · trop [X.owe_le_tail Y 0, V.mass.sqrt_props,C.mass]
  · exact (h.ui₂ k).pos.tiny

end Seen
end Tang
end Focus
end OAI.NumberTheory.RankCircuits.Velo
