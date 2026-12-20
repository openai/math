/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Basin.Basic
public import OAI.NumberTheory.RankCircuits.MW.Stage.Coach
public import OAI.NumberTheory.RankCircuits.MW.Tango.Market
import OAI.NumberTheory.RankCircuits.Flags.Via

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Basin

open NSA Growth HX HX.Obj Square Cabinet Assembly
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} (B : Basin R)

abbrev carry (S : Stage C.z) (u : C.Line) (F : S.V.Flag) := (C.play S.s u).move F

theorem carry_sq (u : C.Line) (F P : S.V.Flag) :
    sqDist (carry S u F) (carry S u P) = sqDist F P := by simp [carry,sqDist,dot]

variable {B}

def Paid (u : C.Line) (X : B.Pt) (h : ℝ) :=
  Capped (S.height (carry S u X.flag)) (B.rate * h)

/-- Price within the cap after recovery at the same macro point. -/
def Price (u : C.Line) (X : B.Pt) (h : ℝ) :=
  ∃ Y : B.Pt, dist X Y = 0 ∧ Paid u Y h

variable {u : C.Line} {X Y : B.Pt} {h k : ℝ}

theorem Paid.price (p : Paid u X h) : Price u X h := ⟨X,dist_self _,p⟩

theorem Price.nn (p : Price u X h) : 0 ≤ h :=
  let ⟨_,_,q⟩ := p
  nonneg_of_mul_nonneg_right (Capped.nonneg (Capped.down q (.of_le (S.height_nn _)))) B.pos

theorem Pt.carry (X : B.Pt) (u) : (carry S u X.flag).Fits C.u :=
  ⟨_,B.mod_u,Flag.Within.move _ X.box⟩

/-- Pull a placed flag of bounded distance back into the basin. -/
theorem pull (X : B.Pt) {P : S.V.Flag} (b : P.box B.c)
    (d : sqDist P (carry S u X.flag) ≼ 1) :
    ∃ Y : B.Pt, carry S u Y.flag = P := by
  let Y := (C.play S.s u).symm.move P
  have e : carry S u Y = P := by simp [carry,Y]
  rw [← e,carry_sq,S.sd] at d
  exact ⟨⟨Y,Flag.Within.move _ b,X.mem (by trop -triggers only [d])⟩,e⟩

theorem arrive (X : B.Pt) {P : S.V.Flag} (b : P.box B.c)
    (d : sqDist P (carry S u X.flag) ≺ 1)
    (p : Capped (S.height P) (B.rate * h)) : Price u X h := by
  obtain ⟨Y,rfl⟩ := pull X b (show sqDist P (carry S u X.flag) ≼ 1 by trop -triggers)
  rw [carry_sq] at d
  have : dist Y X ^ 2 = 0 := ((Y.sd X).eq .zero).mpr (by trop -triggers only [d])
  exact ⟨Y, by rw [dist_comm]; cash only [this], p⟩

theorem through {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x y b : K} (p : x ≤ₐ[b] y) : x ≤ₐ[2] y := by trop -triggers only [p]

theorem Paid.blend (p : Paid u X h) (q : Paid u Y k) {t : ℝ} (l : 0 ≤ t) (r : t ≤ 1) :
    Paid u (seg X Y t) ((1-t)*h + t*k) := by
  have c := S.lens_u.convex (X.carry u) (Y.carry u)
    (t:=std t) (up_nn l) (up_le r)
  rw [Scale.res_std] at c
  have b := (Capped.scale p (sub_nonneg.mpr r)).add (Capped.scale q l)
  rw [EmbedStd.sub,EmbedStd.one,
    show (1-t)*(B.rate*h)+t*(B.rate*k) = B.rate*((1-t)*h + t*k) by ring] at b
  rw [Paid,seg_eq X Y l r,carry,Iso.move_seg]
  exact b.down (through c)

theorem Price.blend (p : Price u X h) (q : Price u Y k) {t : ℝ} (l : 0 ≤ t) (r : t ≤ 1) :
    Price u (seg X Y t) ((1-t)*h + t*k) := by
  obtain ⟨Z,a,b⟩ := p
  obtain ⟨W,c,d⟩ := q
  have j := joint X Y Z W t l r
  rw [a,c] at j
  exact ⟨_,by cash only [j],b.blend d l r⟩

private theorem small {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]
    {x : K} (p : 0 ≤ x) (k : ∀ ε : ℝ, 0 < ε → Capped x ε) : x ≤ₐ[2] 0 := by
  have st := has_sts (x:=x) (by trop only [p,k 1 zero_lt_one])
  apply (st.le .zero).mp
  by_contra! h
  obtain ⟨_,l,r⟩ := exists_between h
  exact r.not_ge ((k _ l).back st)

theorem epi (B : Basin R) (u : C.Line) : Tango.Epigraph seg (Price (B:=B) u) where
  nn _ _ p := p.nn
  convex _ _ _ _ _ l r p q := p.blend q l r
  closed X h k := by
    obtain ⟨P,b,m⟩ := S.lens_u.select B.mod_u B.nn (r:=up (B.rate*h)) (by rtrop)
      (X.carry u)
    have n : 0 ≤ sqDist P (carry S u X.flag) := by rw [S.sd]; exact sq_nonneg _
    suffices max (S.height P - up (B.rate*h)) (sqDist P (carry S u X.flag)) ≤ₐ[2] 0 from
      arrive X b (by trop -triggers only [this,n]) (by trop -triggers only [this])
    apply small (n.trans (le_max_right ..))
    intro ε e
    obtain ⟨δ,d,g⟩ := exists_between (lt_min zero_lt_one (lt_min e (div_pos e B.pos)))
    obtain ⟨Y,r,⟨Z,near,p⟩,l,a⟩ := k δ d
    refine Capped.down ?_ (through (m _ (Flag.Within.move (C.play S.s u) Z.box)))
    rw [show (C.play S.s u).move Z.flag = carry S u Z.flag by rfl,carry_sq]
    have s := (Capped.st (Z.sd X)).mono (b:=ε)
      (by rw [dist_comm]; cash only [dist_triangle X Y Z,l,near,d,g,
        show 0 ≤ dist X Z from dist_nonneg])
    have t := Capped.mono p (b:=B.rate*h+ε) (by cash only [B.pos,a,g])
    rw [Capped,EmbedStd.add] at t
    trop -triggers only [s,t]
