module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Service
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap

/-!
# Post office: slot coordinates of a letter
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Combinatorics.Langlands

open ArithmeticIntersections Fwd.Delivery
open scoped Ac
variable {A : Arith} {P : PrimePlaces A} {t : Terrain} {L : ℝ} {T : ETape P L}

structure Office [A.Full] (T : ETape P L) : Prop where
  v : T.Valid
  m : T.mult = 1

lemma Page.pos (i : Page t L) : 0 < i.w := i.box.val.mass_pos.trans i.broad

variable [A.Full]

namespace Office
variable (h : Office T)
include h

lemma mono (i : Page t L) : (T.evG i.box i.w).Monic := h.v.evG_monic i.broad

lemma wet_mono (i : Page t L) (p a b) : (T.evR p i.box i.w a b).Monic :=
  h.v.evR_monic p i.broad a b

lemma rk_push (i : Page t L) (x) : rk ((T.evG i.box i.w).push x) = rk x :=
  (len A.G).sb_push_monic (h.mono i) _

lemma box_rank (i : Page t L) : rk (box T i.w i.box) = i.box.val.mass := by
  rw [box, ← Mor.push_top,h.rk_push,Sb.rk_top]
  have e := h.v.rankS i.box i.w
  rw [h.m, one_mul] at e
  exact e

lemma dry_rank (i : Page t L) : rk (⊤ : dry T i) = 1 :=
  RankUnit.rk_top ((h.box_rank i).trans_ne i.box.val.mass_pos.ne')

lemma wet_rank (i : Page t L) (s : Glass t) : rk (⊤ : wet T i s) = 1 := by
  apply RankUnit.rk_top
  rw [h.v.places.rk_sp (Set.mem_univ _), h.box_rank]
  exact mul_ne_zero (ne_of_gt (lt_max_of_lt_left (sub_pos.mpr s.lt))) i.box.val.mass_pos.ne'

lemma rk_wet_push (i : Page t L) (p a b x) : rk ((T.evR p i.box i.w a b).push x) = rk x := by
  rw [Arith.rk_sb,A.deg_push,(h.wet_mono ..).ker,inf_bot_eq,
    ← Arith.rk_sb, ← Arith.rk_sb, Arith.rk_sb_bot, sub_zero]

lemma push_sp (i : Page t L) (p a b x) :
    (T.evR p i.box i.w a b).push (P.sp p a b (T.S i.box i.w) x) =
      P.sp p a b (T.T i.w) ((T.evG i.box i.w).push x) := by
  refine eq_of_le_of_rk_ge
    (h.v.places.push_sp_le (Set.mem_univ _) _ _ (T.ev ..) le_rfl) ?_
  rw [h.rk_wet_push,h.v.places.rk_sp (Set.mem_univ _),
    h.v.places.rk_sp (Set.mem_univ _), h.rk_push]

lemma wet_range (i : Page t L) (p a b) :
    (T.evR p i.box i.w a b).range = P.sp p a b (T.T i.w) (box T i.w i.box) := by
  rw [box, ← Mor.push_top, ← Mor.push_top, ← h.push_sp,
    h.v.places.sp_top (Set.mem_univ _)]

def post (i : Page t L) : BoundedLatticeHom (T.S i.box i.w).Cut (dry T i) where
  toFun x := ⟨(T.evG i.box i.w).push x, by rw [box, ← Mor.push_top]; exact Mor.push_mono _ le_top⟩
  map_sup' _ _ := RankUnit.ext (Mor.push_sup ..)
  map_inf' _ _ := RankUnit.ext ((h.mono i).push_inf ..)
  map_top' := RankUnit.ext (Mor.push_top ..)
  map_bot' := RankUnit.ext (Mor.push_bot ..)

lemma base (B : t.Frame L) : B.val.mass < B.val.age := by
  rw [Box.mass]
  exact mul_lt_of_lt_one_right B.val.pos
    ((B.val.band.len_le.trans h.v.short).trans_lt (by norm_num))

def atlas (t : Terrain) : Atlas T (dry (t:=t) T) where
  post := h.post
  unit := h.dry_rank
  rk_post i x := by
    rw [h.m,one_mul,mul_comm _ i.box.val.mass, ← h.box_rank, ← RankUnit.rk_val]
    exact (h.rk_push ..).symm
  vol i := by rw [h.m,one_mul]; exact i.box.val.mass_pos.le
  base B _ := h.base B

end Office

namespace Letter
variable (x : Letter t T)

def glyph : Glyph t T := fun B w =>
  if b : B.val.mass < w then (T.evG B w).pull (x.g ⟨B,w,b⟩).val else ⊥

/-- Local cut in ambient coordinates (even on empty windows). -/
def localCut (i : Page t L) (p : t.good) (j : ℤ) (a b : ℝ) : Win T i.w p a b :=
  if h : a < b then (x.l i ⟨p,a,b,h⟩ j).val else ⊥

def ink (p : t.good) : Ink t T p := fun j B w a b =>
  if e : B.val.mass < w then
    (T.evR p B w a b).pull (x.localCut ⟨B,w,e⟩ p j a b)
  else ⊥

omit [A.Full] in
lemma push (i : Page t L) :
    (T.evG i.box i.w).push (x.glyph i.box i.w) = (x.g i).val := by
  rw [glyph, dite_eq_left i.broad, Mor.push_pull]
  exact inf_eq_left.mpr (x.g i).le

lemma wet_push (h : Office T) (i : Page t L) (p : t.good) (j a b) :
    (T.evR p i.box i.w a b).push (x.ink p j i.box i.w a b) = x.localCut i p j a b := by
  rw [ink,dite_eq_left i.broad,Mor.push_pull,h.wet_range]
  refine inf_eq_left.mpr ?_
  unfold localCut
  split
  · exact (x.l ..).le
  · exact bot_le

lemma post (h : Office T) (i : Page t L) :
    h.post i (x.glyph i.box i.w) = x.g i :=
  RankUnit.ext (x.push i)

end Letter

namespace Office
variable (h : Office T)
include h

lemma glyph_size {x : Letter t T} {ρ} (s : x.Size ρ) (i : Page t L) :
    rk (x.glyph i.box i.w) = ρ * i.box.val.mass := by
  rw [← h.rk_push i,x.push,RankUnit.rk_val,h.box_rank,s.dry,mul_comm ρ]

/-- Local range. -/
abbrev aperture (T : ETape P L) (i : Page t L) (p : t.good) (a b) :=
  P.sp p a b (T.T i.w) (box T i.w i.box)

lemma win_eq {p : Nat.Primes} {a b} (e : b ≤ a) (M : A.Bundle)
    (x y : Sb (P.reduce p a b M.obj)) : x = y := by
  have : (⊥ : Sb (P.reduce p a b M.obj)) = ⊤ := by
    refine eq_of_le_of_rk_ge bot_le ?_
    rw [h.v.places.rk_top (Set.mem_univ _), Arith.rk_sb_bot,
      Arith.width,max_eq_right (sub_nonpos.mpr e), zero_mul]
  exact le_antisymm (le_top.trans (this.ge.trans bot_le)) (le_top.trans (this.ge.trans bot_le))

end Office

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
