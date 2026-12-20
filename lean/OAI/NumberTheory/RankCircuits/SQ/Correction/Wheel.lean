/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.HX.Iso
public import OAI.NumberTheory.RankCircuits.SQ.Correction.Curve

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Correction

open Growth NSA Tally HX
open scoped Classical

set_option synthInstance.maxSize 4096

open Square Square.Curve
open HX.Obj
open scoped HX.Sizes

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t} {q : Correction t}
variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}

variable {P : q.Port H}

/-- A sample step which essentially preserves the law of sampled rotations.
Sparse tests do not include full group averages; instead a small set of
generator rotations act as shifts on long Følner walks. Here translation
by that generator can fail on walk endpoints; `v` records position, so
we still charge such failures. -/
def Shiftable {I : NSA.Obj.{0}} {V : H.Obj}
    (turn : I → V.Aut) (i : I) : Prop :=
  ∃ (f : I → I) (v : I → G.R),
    Legal f ∧ Function.Bijective f ∧ Legal v ∧
    ∀ j, (turn (f j) = turn i * turn j ∧ v (f j) ≤ v j + 1) ∨
      v (f j) + (G.res G.v)^2 ≤ v j + 1

/-- Family of automorphisms on a port, indexed by samples,
with sufficiently many shifts. -/
structure Wheel (P : q.Port H) where
  turn : q.samples → P.total.Aut
  legal₀ : Legal turn
  transmits (M : P.total.Sub) :
    (∀ i, Shiftable turn i → t.h.Tiny (((turn i).hom.image M).leak M)) →
    ∀ i, t.h.Tiny (((turn i).hom.image M).leak M)

namespace Wheel

instance : Law (Wheel P) ((spaceOf q.samples).hom H.zoneSpace) := Law.pull turn
instance : AllLegal (Wheel P) := ⟨fun w => w.legal₀⟩

@[legal] theorem legal_turn : Legal (@turn G _ H t q) := by
  legal_intro I A hA w hw
  exact hw

@[legal] theorem legal_mk : Legal (@mk G _ H t q) := by
  legal_intro I A hA w hw l hl e he
  exact hw

variable (w : Wheel P)

def orbit (A : P.total.Sub) (i : q.samples) : P.total.Sub := (w.turn i).hom.image A

def price (A : P.total.Sub) := penalty q.c (w.orbit A)

def cost (A M : P.total.Sub) := expected q.c (w.orbit A) M

@[legal] theorem legal_orbit : Legal (@orbit G _ H t q) := by unfold orbit; legal
@[legal] theorem legal_price : Legal (@price G _ H t q) := by unfold price; legal
@[legal] theorem legal_cost : Legal (@cost G _ H t q) := by unfold cost; legal

variable (A B M N : P.total.Sub)

@[simp] theorem dim_orbit (i : q.samples) : (w.orbit M i).dim = M.dim :=
  (w.turn i).dim_image M

@[simp] theorem leak_orbit (i : q.samples) :
    (w.orbit M i).leak (w.orbit N i) = M.leak N :=
  (w.turn i).leak_image M N

theorem turn_leak_symm (i : q.samples) : M.leak (w.orbit M i) = (w.orbit M i).leak M := by
  rw [Sub.leak_eq, Sub.leak_eq, sup_comm, dim_orbit]

theorem cost_orbit (i : q.samples) (hi : Shiftable w.turn i) :
    G.res G.v * w.cost A (w.orbit M i) ≤ₐ[t.h.v] G.res G.v * w.cost A M := by
  obtain ⟨f,v,lf,hf,lv,e⟩ := hi
  have gap :
      (G.res G.v)^2 * (w.cost A (w.orbit M i) - w.cost A M) ≤
        P.total.dim * (avg v + 1 - avg (fun j => v (f j))) := by
    unfold cost expected
    rw [← avg_bij (fun j => toll q.c (w.orbit A j) (w.orbit M i)) f hf]
    focus_sum
    intro j
    have eq : toll q.c (w.orbit (w.orbit A j) i) (w.orbit M i) =
        toll q.c (w.orbit A j) M := by simp [toll]
    rw [← eq]
    rcases e j with ⟨k,b⟩ | b
    · rw [show w.orbit A (f j) = w.orbit (w.orbit A j) i by simp [orbit,k]]
      cash [b]
    · let U := w.orbit A (f j)
      let V := w.orbit (w.orbit A j) i
      have l : U.leak V ≤ P.total.dim := by cash [U.dim_le] unfold [Sub.leak]
      apply mul_le_mul_of_nonneg_left (show toll q.c U _ - toll q.c V _ ≤ P.total.dim from
        (sub_le_iff_le_add.mpr (toll_leak ..)).trans l) (sq_nonneg _) |>.trans
      rw [mul_comm]
      cash [b]
  rw [avg_bij v f hf] at gap
  have key :
      G.res G.v * (G.res G.v * w.cost A (w.orbit M i) - G.res G.v * w.cost A M) ≤
      P.total.dim := by cash only [gap]
  rtrop only [key,P.mod_total]

theorem price_floor : q.c * A.dim ≤ w.price A := by
  refine le_trans ?_ (penalty_floor q.nn q.le_one (w.orbit A) (by legal))
  focus_sum
  intro i
  rw [dim_orbit]

theorem price_le_cost : w.price A ≤ₐ[t.h.v] w.cost A M := by
  unfold price cost
  rtrop only [penalty_le q.c (w.orbit A) (by legal) M, P.tiny_error]

/-- Negligible movement under dependency on arbitrary rotation. -/
def Still (s : Scale) (M : P.total.Sub) : Prop :=
  ∀ i, s.Tiny ((w.orbit M i).leak M)

theorem still_bot (s : Scale) : w.Still s ⊥ := by
  intro i
  simp [orbit]
  rtrop

theorem still_top (s : Scale) : w.Still s ⊤ := by
  intro i
  rw [Sub.leak_top]
  rtrop

namespace Still

variable {w M N} {s : Scale}

theorem mono {s' : Scale} (hm : w.Still s M) (h : s' ≤ s) : w.Still s' M := by
  intro i
  rtrop only [hm i,h]

theorem inf (hm : w.Still s M) (hn : w.Still s N) : w.Still s (M ⊓ N) := by
  intro i
  rw [orbit, Iso.image_inf]
  change s.Tiny ((w.orbit M i ⊓ w.orbit N i).leak (M ⊓ N))
  rtrop only [hm i, hn i, Sub.leak_inf_le (w.orbit M i) (w.orbit N i) M N]

theorem sup (hm : w.Still s M) (hn : w.Still s N) : w.Still s (M ⊔ N) := by
  intro i
  rw [orbit, Hom.image_sup]
  change s.Tiny ((w.orbit M i ⊔ w.orbit N i).leak (M ⊔ N))
  rtrop only [hm i, hn i, Sub.leak_sup_le (w.orbit M i) (w.orbit N i) M N]

theorem congr (hm : w.Still s M) (h : s.Tiny (M.delta N)) : w.Still s N := by
  intro i
  unfold Sub.delta at h
  rtrop only [hm i, h,
    (w.orbit N i).leak_triangle (w.orbit M i) N,
    w.leak_orbit N M i, (w.orbit M i).leak_triangle M N]

theorem orbit_leak (hm : w.Still s M) (i : q.samples) :
    (w.orbit A i).leak M =ₐ[s.v] A.leak M := by
  rtrop only [w.leak_orbit A M i, hm i, w.turn_leak_symm M i,
    (w.orbit A i).leak_triangle M (w.orbit M i), (w.orbit A i).leak_triangle (w.orbit M i) M]

theorem cost_eq (hm : w.Still s M) : w.cost A M =ₐ[s.v] toll q.c A M := by
  unfold cost expected
  vfocus_sum
  intro i
  unfold toll
  rtrop only [hm.orbit_leak A i]

theorem price_le (hm : w.Still s M) (hs : s ≤ t.h) :
    w.price A ≤ₐ[s.v] toll q.c A M := by
  rtrop only [hs, w.price_le_cost A M, hm.cost_eq A]

theorem price_eq (hm : w.Still s M) (hs : s ≤ t.h) :
    w.price M =ₐ[s.v] q.c * M.dim := by
  have upper := hm.price_le M hs
  rw [toll, Sub.leak_self, zero_add] at upper
  rtrop only [upper,w.price_floor M]

end Still

/-- Stationary optimizer mask, through h. -/
structure Best (A M : P.total.Sub) : Prop where
  still : w.Still t.h M
  price_eq : w.price A =ₐ[t.h.v] toll q.c A M

variable {w A M N}

theorem Still.best (ha : w.Still t.h A) : w.Best A A := by
  refine ⟨ha, ?_⟩
  rw [toll, Sub.leak_self, zero_add]
  exact ha.price_eq le_rfl

theorem Best.congr (hm : w.Best A M) (h : t.h.Tiny (M.delta N)) : w.Best A N := by
  refine ⟨hm.still.congr h, ?_⟩
  have p := hm.price_eq
  unfold toll at *
  unfold Sub.delta at h
  rtrop +ring only [p,h,q.nn,q.le_one,A.leak_triangle M N,A.leak_triangle N M,
    M.dim_le_add_leak N,N.dim_le_add_leak M, q.c * (M.dim-N.dim)]

end Wheel

end OAI.NumberTheory.RankCircuits.SQ.Correction
