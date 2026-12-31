module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Light
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Calm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact

/-!
# Steady rank laws and purity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L}
variable {t : Terrain} {σ : Roster} {A B : t.Frame L}
variable {p : t.good} {a b c d w : ℝ} {i j : ℤ}

namespace Paint

/-- Generic and local rank of every term proportional across all frames and widths;
also durations and windows at all rebased pitches. -/
structure Steady (g : Paint σ t T) : Prop extends g.Active where
  face {k} (e : PPTerm σ.V k) :
    ∃ r : ℝ, ∀ A w, wt ((g.face A w).term e) = r * A.val.mass
  sheet (p : t.good) {k} (e : PPTerm σ.Local k) :
    ∃ r : ℝ, ∀ i A w a b, a ≤ b →
      wt ((g.sheet p i A w a b).term e) = r * A.val.mass * (b-a)

lemma Active.sheet_zero {g : Paint σ t T} (h : g.Active)
    (p i A w a) {k} (e : PPTerm σ.Local k) :
    wt ((g.sheet p i A w a a).term e) = 0 := by
  rw [h.translate p i A w (le_refl a) (show (0:ℝ)-0 = a-a by simp)]
  have c := g.sheet_clean p i A w 0 0 k
  refine le_antisymm ((c.mono le_top).trans ?_) (c.wt_nonneg _)
  exact ((h.fit k).slot_weight p A w (le_refl 0)).le.trans (zero_mul _).le

end Paint

variable {f : Fixture L} {v : Venue f} {x : Film v σ t}

lemma Still.value {g : Raster t L} (h : Still g) :
    ∃ r, ∀ A d, 0 < d → g A d = r := by
  cases isEmpty_or_nonempty (t.Frame L) with
  | inl _ => exact ⟨0, fun A => isEmptyElim A⟩
  | inr n => exact ⟨_,fun _ _ hy => h _ n.some _ 1 hy one_pos⟩

lemma StillAll.steady [Heating] (h : StillAll x.profile) (hx : x.Hot) : x.g.Steady where
  toActive := hx.active
  face e := by
    obtain ⟨r,m⟩ := (h (.gen e)).value
    refine ⟨r*x.mass,fun A w => ?_⟩
    rw [hx.face e A w 1, m A 1 one_pos, mul_assoc]
  sheet p _ e := by
    obtain ⟨r,m⟩ := (h (.joint p e)).value
    refine ⟨r*x.mass,fun i A w a b ab => ?_⟩
    rcases ab.eq_or_lt with rfl|lt
    · rw [hx.active.sheet_zero, sub_self, mul_zero]
    have pos := sub_pos.mpr lt
    let B := ((canvas A).pitch p i).frame 1
    have k := (h.focus.dawn hx).pitch (A := A) (B := B) p e i rfl pos pos
    rw [hx.active.translate _ _ _ _ ab (sub_zero _), hx.sheet _ _ _ _ _ pos,
      h (.joint p _) A B _ _ pos pos,k,m A _ pos]
    ring

namespace Paint.Steady

variable {g : Paint σ t T} (h : g.Steady)
include h

lemma face_delta (q : Chime σ.V) :
    ∃ r, ∀ A w, q.delta (g.face A w) = r * A.val.mass := by
  obtain ⟨r,e⟩ := h.face q.xy
  obtain ⟨s,f⟩ := h.face q.y
  refine ⟨r-s,fun A w => ?_⟩
  rw [q.delta_eq,e,f,sub_mul]

lemma sheet_delta (p : t.good) (q : Chime σ.Local) :
    ∃ r, ∀ i A w d, 0 ≤ d → g.beat q p i A w d = r * A.val.mass * d := by
  obtain ⟨r,e⟩ := h.sheet p q.xy
  obtain ⟨s,f⟩ := h.sheet p q.y
  refine ⟨r-s,fun i A w d hd => ?_⟩
  rw [beat,q.delta_eq,e _ _ _ _ _ hd,f _ _ _ _ _ hd,sub_mul,sub_mul,sub_zero]

private lemma face_comp (w k) {C : t.Frame L} (hab : A ≤ B) (hbc : B ≤ C) :
    (g.faceRes B A w).app k ≫ₐ (g.faceRes C B w).app k = (g.faceRes C A w).app k := by
  rcases (h.fit k).cases with m|m
  · exact m.res_resG w hbc hab
  · exact (m.slotG A w).onlyFrom

lemma face_pull [Arith.Excess R] [AgeReach P] (le : A ≤ B) (w) {k} (e : PPTerm σ.V k) :
    ((g.faceRes B A w).app k).pull ((g.face B w).term e) = (g.face A w).term e := by
  refine frame_induction (fun A B =>
    ((g.faceRes B A w).app k).pull ((g.face B w).term e) = (g.face A w).term e)
    ?_ (fun s => (h.face_patch s w).pull e) ?_ le
  · intro _ _ _ hab hbc e₁ e₂
    rw [← h.face_comp w k hab hbc, Mor.seq_pull, e₂,e₁]
  · intro I x z hx xz
    apply (h.face_enters (I.mono hx xz) w).pull_all (g.face_clean _ _)
    intro q
    rcases xz.eq_or_lt with rfl|lt
    · exact le_add_of_nonneg_right ((g.face_clean _ _ _).bite_nonneg ..)
    have dz := hx.trans lt
    have pos := sub_pos.mpr lt
    apply le_trans _ (add_le_add le_rfl (h.face_lower I q pos hx (sub_add_cancel ..) w))
    obtain ⟨_,hd⟩ := h.face_delta q
    rw [hd,hd,hd,I.mass hx,I.mass dz,I.mass pos]
    exact le_of_eq (by ring)

private lemma sharp_canvas [AgeReach P] {I J : AgeCanvas t L} {x z}
    {s : g.Stair p i j (I.frame z) (J.frame x)}
    (hs : s.Through h.toActive d) (hd : 0 ≤ d)
    (same : I.band.len = J.band.len) (hx : 0 < x) (xz : x ≤ z)
    (q : Chime σ.Local) (w) :
    g.beat q p i (I.frame z) w d ≤
      g.beat q p j (J.frame x) w d + s.rise q w d := by
  obtain ⟨r,m⟩ := h.sheet_delta p q
  rw [m _ _ _ _ hd,m _ _ _ _ hd,I.mass (hx.trans_le xz),J.mass hx,←same]
  have hn : 0 ≤ s.rise q w d := (g.sheet_clean _ _ _ _ _ _ _).bite_nonneg ..
  rcases xz.eq_or_lt with rfl|lt
  · exact le_add_of_nonneg_right hn
  rcases hd.eq_or_lt with rfl|pos
  · simpa
  have hz := sub_pos.mpr lt
  have hh : r * ((z-x)*I.band.len) * d ≤ s.rise q w d :=
    hs.lower hz hx (sub_add_cancel ..) pos (fun d' he => by
      rw [m _ _ _ _ he.le,I.mass hz])
  linarith only [hh]

private lemma sheet_comp (p i w a b k) {C : t.Frame L} (hab : A ≤ B) (hbc : B ≤ C) :
    (g.sheetRes p i B A w a b).app k ≫ₐ (g.sheetRes p i C B w a b).app k =
      (g.sheetRes p i C A w a b).app k := by
  rcases (h.fit k).cases with m|m
  · exact m.res_resR p w hbc hab a b
  · exact (m.slotR p a b A w).onlyFrom

lemma sheet_pull [AgeReach P] (le : A ≤ B) (p i w) (ab : a ≤ b)
    {k} (e : PPTerm σ.Local k) :
    ((g.sheetRes p i B A w a b).app k).pull ((g.sheet p i B w a b).term e) =
      (g.sheet p i A w a b).term e := by
  refine frame_induction (fun A B =>
    ((g.sheetRes p i B A w a b).app k).pull ((g.sheet p i B w a b).term e) =
      (g.sheet p i A w a b).term e)
    ?_ (fun s => (h.sheet_patch s p i w ab).pull e) ?_ le
  · intro _ _ _ hab hbc e₁ e₂
    rw [← h.sheet_comp p i w a b k hab hbc, Mor.seq_pull, e₂,e₁]
  · intro I x z hx xz
    have hs := h.stairs p i (I.mono hx xz) (b-a)
    exact hs.pull (fun q => h.sharp_canvas hs (sub_nonneg.mpr ab) rfl hx xz q w) ab rfl e

lemma sheet_cross [AgeReach P] (co : Cross p (j-i) A.val B.val a b) (w)
    {k} (e : PPTerm σ.Local k) :
    (((g.cross p i j A B).step w a b).app k).pull ((g.sheet p i A w a b).term e) =
      (g.sheet p j B w a b).term e := by
  apply (h.cross co).pull _ co.le rfl e
  intro q
  rw [←AgeCanvas.recover A,←AgeCanvas.recover B]
  have co' : Cross p (j-i) ((canvas A).frame A.val.age).val
      ((canvas B).frame B.val.age).val a b := by rwa [AgeCanvas.recover,AgeCanvas.recover]
  have len : A.val.band.len = B.val.band.len := by rw [co.band,FBand.shift_len]
  exact h.sharp_canvas (h.cross co') (sub_nonneg.mpr co.le) len B.val.pos co.age.le q w

lemma sheet_duration (p i A w) (ab : a ≤ b) (bc : b ≤ c)
    {k} (e : PPTerm σ.Local k) :
    ((g.slide p i A w a b a c).app k).pull ((g.sheet p i A w a c).term e) =
      (g.sheet p i A w a b).term e ∧
    ((g.slide p i A w a c b c).app k).push ((g.sheet p i A w a c).term e) =
      (g.sheet p i A w b c).term e := by
  exact (h.bar p i A w ab bc).exact_term (g.sheet_clean _ _ _ _ _ _)
    (g.sheet_clean _ _ _ _ _ _) (fun t => by
      obtain ⟨_,m⟩ := h.sheet p t
      rw [m _ _ _ _ _ (ab.trans bc), m _ _ _ _ _ ab, m _ _ _ _ _ bc]
      ring) e

end Paint.Steady

namespace Excess

open Arith

variable (h : P.Valid)
include h

/-- Linear duration for one sum term on specialized generators implies exactness. -/
lemma due [Arith.Excess R] [IsDense R] (p : Nat.Primes)
    (U V : R.Bundle) (m : Mor U.obj V.obj) (u : U.Cut) (v : V.Cut)
    (lin : ∃ r : ℝ, ∀ a b, a ≤ b →
      wt (((P.reduce p a b).map m).push (P.sp p a b U u) ⊔ P.sp p a b V v) = r*(b-a))
    (ab : a ≤ b) :
    P.sp p a b V ((U.map V m).push u ⊔ v) =
      ((P.reduce p a b).map m).push (P.sp p a b U u) ⊔ P.sp p a b V v ∧
    P.sp p a b U (u ⊓ (U.map V m).pull v) =
      P.sp p a b U u ⊓ ((P.reduce p a b).map m).pull (P.sp p a b V v) := by
  let : (P.spec p).Good := h.spec trivial
  obtain ⟨r,hr⟩ := lin
  have w := h.weight (p := p) trivial
  let c := wt ((U.map V m).push u ⊔ v) - r
  have e a b (le : a ≤ b) : (P.spec p).excessMap a b U V m u v = c * (b-a) := by
    rw [(P.spec p).excessMap_eq, Place.len, w, div_one]
    change width a b * wt ((U.map V m).push u ⊔ v) -
      wt (((P.reduce p a b).map m).push (P.sp p a b U u) ⊔ P.sp p a b V v) = _
    rw [hr _ _ le, show width a b = b-a from max_eq_left (sub_nonneg.mpr le)]
    dsimp only [c]
    ring
  have cle : c ≤ 0 := by
    by_contra! pos
    obtain ⟨D,hD⟩ := excessMap_wide (K := {(u,v)}) m isCompact_singleton
      (show 0 < c/2 by positivity)
    let d := max D 1
    have dp : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_right ..)
    have wd : width 0 d = d := by simp [width,dp.le]
    specialize hD (P.spec p) 0 d (by rw [w,one_mul,wd]; exact le_max_left ..) u v rfl
    rw [e _ _ dp.le, sub_zero,wd] at hD
    nlinarith
  have excess : (P.spec p).excessMap a b U V m u v ≤ 0 :=
    (e a b ab).trans_le (mul_nonpos_of_nonpos_of_nonneg cle (sub_nonneg.mpr ab))
  constructor
  · symm
    apply (tidy_deg _).eq
    · exact sup_le ((P.spec p).push_sp_le _ _ _ _ _ le_sup_left)
        ((P.spec p).sp_mono _ _ _ le_sup_right)
    rw [wt_sp h]
    rw [(P.spec p).excessMap_eq,Place.len,w,div_one,sub_nonpos] at excess
    exact excess
  · apply (tidy_deg _).eq
    · exact le_inf ((P.spec p).sp_mono _ _ _ inf_le_left)
        (Mor.push_le_iff.mp ((P.spec p).push_sp_le _ _ _ _ _ (Mor.push_le_iff.mpr inf_le_right)))
    rw [wt_sp h]
    rw [Specialization.excessMap,Place.len,w,div_one,sub_nonpos] at excess
    exact excess

end Excess

namespace Paint.Steady

open Packet

variable {g : Paint σ t T}

/-- Terms in the strong language, read at pitch zero. -/
lemma single [Arith.Excess R] (h : g.Steady) (p : t.good) (A w) {k}
    (e : PPTerm σ.S k) (ab : a ≤ b) :
    P.sp p a b _ (g.gen A w (e.rename σ.sv)) =
      g.joint A w p a b (e.rename fun x => (0,x)) := by
  let := h.dense
  let := h.toActive.good p
  let U := T.S A w
  let G {k} (t : PPTerm σ.S k) : (U.array k).Cut := g.gen A w (t.rename σ.sv)
  let S {k} a b (t : PPTerm σ.S k) :
      Sb (P.reduce p a b (U.array k).obj) := g.joint A w p a b (t.rename fun x => (0,x))
  let D {k} (t : PPTerm σ.S k) :=
    ∀ a b, a ≤ b → P.sp p a b _ (G t) = S a b t
  have pair {i j} (m : Mor i j) (s : PPTerm σ.S i) (t : PPTerm σ.S j)
      (hs : D s) (ht : D t) :
      D (.sup (.map m s) t) ∧ D (.inf s (.pre m t)) := by
    obtain ⟨r,hr⟩ := h.sheet p ((PPTerm.sup (.map m s) t).rename fun x => (0,x))
    have lin a b (le : a ≤ b) : wt (S a b (.sup (.map m s) t)) =
        r * A.val.mass * (b-a) := by
      have eq := hr 0 A w a b le
      rw [Paint.sheet_zero] at eq
      exact eq
    have aux {a b} (le : a ≤ b) := Excess.due (h.fit i).places p
      (U.array i) (U.array j) (U.objArrayMat m) (G s) (G t) ⟨_,fun a b ab => by
        rw [hs a b ab, ht a b ab]
        exact lin a b ab⟩ le
    constructor
    · intro a b le
      have eq := (aux le).1
      rw [hs a b le, ht a b le] at eq
      exact eq
    · intro a b le
      have eq := (aux le).2
      rw [hs a b le, ht a b le] at eq
      exact eq
  have both {i} (s t : PPTerm σ.S i) (hs : D s) (ht : D t) :
      D (.sup s t) ∧ D (.inf s t) := by
    constructor
    · intro a b le
      have eq := (pair (aid i) s t hs ht).1 a b le
      change P.sp p a b _ ((U.genArrays.map (aid i)).push (G s) ⊔ G t) =
        (((P.place p).redArrays a b U).map (aid i)).push (S a b s) ⊔ S a b t at eq
      erw [AF.map_aid,AF.map_aid,Mor.aid_push,Mor.aid_push] at eq
      exact eq
    · intro a b le
      have eq := (pair (aid i) s t hs ht).2 a b le
      change P.sp p a b _ (G s ⊓ (U.genArrays.map (aid i)).pull (G t)) =
        S a b s ⊓ (((P.place p).redArrays a b U).map (aid i)).pull (S a b t) at eq
      erw [AF.map_aid,AF.map_aid,Mor.aid_pull,Mor.aid_pull] at eq
      exact eq
  have top {i} : D (.top (X := i)) := fun _ _ _ => (P.spec p).sp_top ..
  have bot {i} : D (.bot (X := i)) := fun _ _ _ => (P.spec p).sp_bot ..
  suffices D e from this a b ab
  induction e with
  | var x => exact fun _ _ le => ((h.for_ink p x).zero trivial le).symm
  | top => exact top
  | bot => exact bot
  | sup s t hs ht => exact (both s t hs ht).1
  | inf s t hs ht => exact (both s t hs ht).2
  | map m s hs =>
    intro a b le
    have eq := (pair m s .bot hs bot).1 a b le
    change P.sp p a b _ (G (.map m s) ⊔ ⊥) = S a b (.map m s) ⊔ ⊥ at eq
    simpa using eq
  | pre m s hs =>
    intro a b le
    have eq := (pair m .top s top hs).2 a b le
    change P.sp p a b _ (⊤ ⊓ G (.pre m s)) = ⊤ ⊓ S a b (.pre m s) at eq
    simpa using eq

set_option backward.isDefEq.respectTransparency.types false in
private lemma whorl (g : Paint σ t T) (p : t.good) {k} (e : PPTerm σ.Local k) (i A w a b) :
    g.whorl p e i A w a b = (g.sheet p (-i) A w a b).term e := by
  have h : @Roster.up σ i = @Roster.lower σ (-i) := by
    funext k x
    simp [Roster.up, Roster.lower]
  rw [Paint.whorl,h,Paint.sheet_term]

lemma calm [AgeReach P] [Arith.Excess R] (h : g.Steady) : g.Calm where
  toWarm := h.toWarm
  face := h.face
  glyph e := {
    stable := fun q A _ _ _ _ le => h.toWarm.term_flow h.fit A e q le
    restrict := fun _ _ le => h.face_pull le _ e
    split := fun s _ => (h.face_patch s _).weight e
  }
  wheel p _ e := by
    obtain ⟨r,m⟩ := h.sheet p e
    refine ⟨r,fun i A w a b ab => ?_⟩
    rw [← h.toActive.wt_len, whorl]
    exact m _ _ _ _ _ ab
  ink p _ e := {
    away := fun i _ _ _ _ _ _ ne _ _ le ab =>
      h.toWarm.joint_flow h.fit _ p (e.rename (Roster.up i)) ne ab le
    restrict := by
      intro i A B w a b _ _ le ab
      rw [whorl,whorl]
      exact h.sheet_pull le p (-i) w ab e
    cross := by
      intro i A B w a b k _ _ co
      rw [whorl,whorl]
      exact h.sheet_cross (i := -(i+k)) (j := -i)
        (by rwa [show -i - -(i+k) = k by omega]) w e
    pre := by
      intro i A w a b c _ ab bc
      rw [whorl,whorl]
      exact (h.sheet_duration p (-i) A w ab bc e).1
    suf := by
      intro i A w a b c _ ab bc
      rw [whorl,whorl]
      exact (h.sheet_duration p (-i) A w ab bc e).2
  }
  single p _ e B w _ _ le := h.single p B w e le

end Paint.Steady

attribute [local instance] Heating.reach Heating.excess

theorem AgeAPI.proof [Heating] : AgeAPI where
  sparks _ _ := Sparks.proved
  calm hx hy := (hy.steady hx).calm

end OAI.NumberTheory.Langlands.GaloisReciprocity
