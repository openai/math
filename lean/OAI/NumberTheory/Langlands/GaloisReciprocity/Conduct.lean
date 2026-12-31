module

public import OAI.NumberTheory.Langlands.ScreenPP
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Calm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stencil
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact
import OAI.NumberTheory.Langlands.GaloisReciprocity.FrameBasic

/-!
# From calm paint to recital: PP interpretations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Arith Packet

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L}
variable {t : Terrain} {σ : Roster} {g : Paint σ t T} {D : Desk t}

namespace Draft

/- We first build interpretations without the continuity-based parts of
the recital laws. -/

variable {X : t.Frame L}

/-- Generic voice; unit reference frame X. -/
lemma gray [Full R] (H : T.Valid) (hx : T.mult * X.val.mass = 1)
    (h : g.Calm) :
    ∃ (A : Lode σ.V)
      (f : ∀ (B : t.Frame L) w, A.Hom (grayPP (T.S B w))),
      (∀ {k} (e : PPTerm σ.V k), rk (A.term e) = rk (g.gen X 0 e)) ∧
      (∀ (B : t.Frame L) w, Tempo (S := A.toRankPP) (T := grayPP (T.S B.val w)) (f B w) (T.mult * B.val.mass)) ∧
      ∀ (B : t.Frame L) w {k} (x : σ.V k), f B w (A.var x) = g.glyph x B w := by
  obtain ⟨A,r⟩ := Lode.exists_of (grayPP (T.S X 0)) (g.generic X 0)
    (by rw [gray_one,H.rankS,hx])
  change ∀ {k} (e : PPTerm σ.V k), rk (A.term e) = rk (g.gen X 0 e) at r
  have rate (B w) {k} (e : PPTerm σ.V k) :
      rk (g.gen B w e) = rk (A.term e) * (T.mult * B.val.mass) := by
    obtain ⟨c,j⟩ := h.face e
    rw [r,j,j]
    linear_combination - c * B.val.mass * hx
  choose f tempo spec using fun B w =>
    A.interpret (grayPP (T.S B.val w)) (g.generic B w)
      (mul_pos H.mult_pos B.val.mass_pos).le (rate B w)
  exact ⟨A,f,r,tempo,fun B w {_} x => spec B w (.var x)⟩

/-- Wheel voice at one prime. -/
lemma red [Full R] (H : T.Valid) (hx : T.mult * X.val.mass = 1)
    (h : g.Calm) (p : t.good) :
    ∃ (A : Lode σ.Local)
      (f : ∀ (B : t.Frame L) w a b, A.Hom (redPPView (P.place p) a b (T.S B w))),
      (∀ {k} (e : PPTerm σ.Local k), rk (A.term e) = rk (g.joint X 0 p 0 1 e)) ∧
      (∀ (B : t.Frame L) w a b, Tempo (S := A.toRankPP) (T := redPPView (P.place p) a b (T.S B.val w))
        (f B w a b) (width a b * (T.mult * B.val.mass))) ∧
      ∀ (B : t.Frame L) w a b {k} (x : σ.Local k), f B w a b (A.var x) = g.ink p x.2 x.1 B w a b := by
  obtain ⟨A,r⟩ := Lode.exists_of (g.pitched X 0 p 0 1)
    (S := redPPView (P.place p) 0 1 (T.S X 0))
    (by rw [red_one H.places,H.rankS,hx]; simp [width])
  change ∀ {k} (e : PPTerm σ.Local k), rk (A.term e) = rk (g.joint X 0 p 0 1 e) at r
  have rate (B w a b) {k} (e : PPTerm σ.Local k) :
      rk (g.joint B w p a b e) =
        rk (A.term e) * (width a b * (T.mult * B.val.mass)) := by
    rcases le_total b a with l|l
    · rw [red_rank_zero H.places _ l, width, max_eq_right (sub_nonpos.mpr l)]
      ring
    obtain ⟨c,j⟩ := h.wheel p e
    have u := j 0 X 0 0 1 zero_le_one
    have v := j 0 B w a b l
    rw [len_rk H.places,g.whorl_zero] at u v
    rw [r,u,v,width,max_eq_left (sub_nonneg.mpr l)]
    linear_combination - c * B.val.mass * (b-a) * hx
  choose f tempo spec using fun B w a b =>
    A.interpret (redPPView (P.place p) a b (T.S B.val w)) (g.pitched B w p a b)
      (mul_nonneg (le_max_right _ _) (mul_pos H.mult_pos B.val.mass_pos).le)
      (rate B w a b)
  exact ⟨A,f,r,tempo,fun B w a b {_} x => spec B w a b (.var x)⟩

lemma part {V W : Mat → Type} (A : Lode V) (ρ : ∀ {k}, W k → V k) :
    ∃ (B : Lode W) (i : B.Emb A.toRankPP), ∀ {k} (t : PPTerm W k),
      i (B.term t) = A.term (t.rename ρ) := by
  obtain ⟨B,h⟩ := Lode.exists_of A.toRankPP (fun x => A.var (ρ x)) A.toPalette.len_one
  use B
  exact B.embed A ρ (fun t => by rw [h,Lode.term,PPTerm.eval_rename])

variable {A : Lode σ.S} {p : t.good} {K : Lode σ.Local}

lemma shift_rank (H : P.Valid) (h : g.Calm)
    (rwheel : ∀ {k} (e : PPTerm σ.Local k), rk (K.term e) = rk (g.joint X 0 p 0 1 e))
    (i) {k} (e : PPTerm σ.Local k) :
    rk (K.term (e.rename (Roster.up i))) = rk (K.term e) := by
  rw [rwheel,rwheel]
  obtain ⟨c,r⟩ := h.wheel p e
  have b := r 0 X 0 0 1 zero_le_one
  have a := r i X 0 0 1 zero_le_one
  rw [len_rk H] at a
  rw [len_rk H,g.whorl_zero] at b
  exact a.trans b.symm

lemma reading (H : P.Valid) (h : g.Calm)
    (rstrong : ∀ {k} (e : PPTerm σ.S k),
      rk (A.term e) = rk (g.gen X 0 (e.rename σ.sv)))
    (rwheel : ∀ {k} (e : PPTerm σ.Local k), rk (K.term e) = rk (g.joint X 0 p 0 1 e))
    (i) :
    ∃ r : A.Emb K.toRankPP, ∀ {k} (x : σ.S k), r (A.var x) = K.var (i,x) := by
  let pic (j : ℤ) : ∀ {k}, σ.S k → σ.Local k := fun x => (j,x)
  have rank {k} (e : PPTerm σ.S k) :
      rk (K.term (e.rename (pic i))) = rk (A.term e) := by
    have z : (e.rename (pic 0)).rename (Roster.up i) = e.rename (pic i) := by
      rw [PPTerm.rename_rename]
      simp [pic,Roster.up]
    rw [← z,shift_rank H h rwheel,rstrong,rwheel,← len_rk H p,
      ← h.single p e X 0 zero_le_one]
    have := H.spec (Set.mem_univ p.val)
    rw [PrimePlaces.sp,Specialization.len_sp]
    rw [show width 0 1 = 1 by simp [width],one_mul]
    rfl
  obtain ⟨r,q⟩ := A.embed K (pic i) rank
  exact ⟨r,fun x => q (.var x)⟩

lemma paint_ext {g f : Paint σ t T}
    (a : ∀ {k} (x : σ.V k) X w, g.glyph x X w = f.glyph x X w)
    (b : ∀ p {k} (x : σ.S k) i X w l h, g.ink p x i X w l h = f.ink p x i X w l h) :
    g = f := by
  cases g; cases f
  congr 1
  · funext k x X w; exact a x X w
  · funext p k x i X w l h; exact b p x i X w l h

set_option backward.isDefEq.respectTransparency.types false in
lemma draft [Full R] (H : T.Valid) (hx : T.mult * X.val.mass = 1) (h : g.Calm) :
    ∃ (D : Desk t) (s : Recital D T) (d : Spell σ D),
      d.Fills ∧ s.Rhythm ∧ s.bySpell d = g ∧
      ∀ p i u v x, D.Switch p i u v x ↔ IsCompl u v ∧ s.paint.Split .full p i u v x := by
  obtain ⟨F,f,rface,tf,ef⟩ := gray H hx h
  choose W w rwheel tw ew using red H hx h
  obtain ⟨S, sf, q⟩ := part F σ.sv
  obtain ⟨A, hs, r⟩ := part S σ.hs
  have strong {k} (e : PPTerm σ.S k) :
      rk (S.term e) = rk (g.gen X 0 (e.rename σ.sv)) := by
    rw [← sf.rk_app,q,rface]
  choose read rd using fun p => reading H.places h strong (rwheel p)
  choose turn tr using fun p i =>
    (W p).embed (W p) (Roster.up i) (shift_rank H.places h (rwheel p) i)
  have hsvar {k} (x : σ.H k) : hs (A.var x) = S.var (σ.hs x) := r (.var x)
  have inj (p : t.good) {k} :
      Function.Injective (fun x : (W p).pred k => w p X 0 0 1 x) := by
    intro x y e
    have j := (tw p X 0 0 1).dist x y
    dsimp only at e
    rw [e,dist_self,hx,show width 0 1 = 1 by simp [width],mul_one,mul_one] at j
    exact dist_eq_zero.mp j.symm
  have per (p i) : read p (i+t.N) = read p i := by
    apply S.loads.unique
    intro k x
    apply inj p
    dsimp only
    rw [rd,rd,ew,ew]
    exact (h.for_ink p x).periodic i trivial zero_le_one
  have horiz (p i) : (read p i).comp hs = (read p 0).comp hs := by
    apply A.loads.unique
    intro k x
    apply inj p
    simp only [RankPP.Emb.comp_app,hsvar,rd,ew]
    exact h.flat p x i trivial zero_le_one
  have step (p i j) : (turn p i).comp (read p j) = read p (i+j) := by
    apply S.loads.unique
    intro k x
    rw [RankPP.Emb.comp_app,rd,rd,add_comm i]
    exact tr p i (.var (j,x))
  let ink (p : t.good) (x : S.Single) : Ink t (T.array Mat.one) p :=
    fun i X v a b => w p X v a b (read p i x)
  let glyph (x : F.Single) : Glyph t (T.array Mat.one) := fun X v => f X v x
  let D : Desk t := {
    H := A.toPalette
    S := S.toPalette
    F := F.toPalette
    hs := hs
    sf := sf
    wheel p := (W p).toPalette
    read := read
    turn := turn
    periodic p i _ x := by rw [per]
    horizontal p i k x := congrArg (fun u => u.app x) (horiz p i)
    turn_read p i j k x := congrArg (fun u => u.app x) (step p i j)
    Switch p i u v x := IsCompl u v ∧ (ink p u).Splits (ink p v) .full i (glyph x)
    switch_compl h := h.1
  }
  let s : Recital D T := ⟨f,w⟩
  let d : Spell σ D := {
    v := F.var
    s := S.var
    h := A.var
    sv x := (q (.var x)).symm
    hs x := (r (.var x)).symm
  }
  refine ⟨D,s,d,⟨F.loads,S.loads,A.loads,?_⟩,⟨tf,tw⟩,?_,fun _ _ _ _ _ => Iff.rfl⟩
  · intro p
    exact (W p).loads.of_rename _ (fun x => x) (fun x => rd p x.1 x.2)
  apply paint_ext
  · intro k x X v
    exact ef X v x
  · intro p k x i X v a b
    change w p X v a b (read p i (S.var x)) = _
    rw [rd,ew]

end Draft

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Generating a station from a calm paint
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Arith Packet

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L}
variable {t : Terrain} {σ : Roster} {D : Desk t}
variable {s : Recital D T} {d : Spell σ D}

section
variable {A B : R.C} [IsTorsion A] [IsTorsion B] (f : Mor A B)

lemma tor_push (x y : Sb A) : dist (f.push x) (f.push y) ≤ dist x y :=
  add_le_add (R.gap_push f x y) (R.gap_push f y x)

lemma tor_pull (x y : Sb B) : dist (f.pull x) (f.pull y) ≤ dist x y :=
  add_le_add (R.gap_pull f x y) (R.gap_pull f y x)

lemma cont_tor_push : Continuous f.push :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by simpa using tor_push f x y)).continuous

lemma cont_tor_pull : Continuous f.pull :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by simpa using tor_pull f x y)).continuous

end

lemma Recital.bySpell_term (s : Recital D T) (d : Spell σ D)
    {k} (e : PPTerm σ.V k) :
    (s.bySpell d).genericTerm e = s.glyph (d.gen e) := by
  funext X w
  exact s.bySpell_gen ..

lemma Spell.turn (d : Spell σ D) (p i) {k} (e : PPTerm σ.Local k) :
    D.turn p i (d.joint p e) = d.joint p (e.rename (Roster.up i)) := by
  rw [joint,joint,PPTerm.eval_rename,(D.turn p i).toHom.app_eval_term]
  congr 1
  funext a x
  rw [pitched,D.turn_read,add_comm]
  rfl

lemma Recital.bySpell_whorl (s : Recital D T) (d : Spell σ D) (p)
    {k} (e : PPTerm σ.Local k) :
    (s.bySpell d).whorl p e = s.turning p (d.joint p e) := by
  funext i X w a b
  rw [Paint.whorl,s.bySpell_joint,turning,d.turn]

namespace Recital

variable (fr : d.Fills) (h : s.Rhythm) (c : (s.bySpell d).Calm)
include fr h c

lemma Rhythm.turning (p) {k} (x : (D.wheel p).pred k) :
    (s.turning p x).Pure .full := by
  have u (i X w a b) : Continuous
      (fun x : (D.wheel p).pred k => s.turning p x i X w a b) :=
    (h.cont_joint p X w a b).comp (D.turn p i).cont_app
  have j (e : PPTerm σ.Local k) : (s.turning p (d.joint p e)).Pure .full := by
    rw [← bySpell_whorl]
    exact c.ink p e
  constructor
  · intro i q X z w a b n s₁ s₂ l e
    revert x
    refine (fr.wheel p).closed (k := k) ?_ ?_
    · exact isClosed_eq ((cont_tor_push _).comp (u ..)) (u ..)
    · exact fun v => (j v).away i n s₁ s₂ l e
  · intro i X Y w a b r t l e
    revert x
    refine (fr.wheel p).closed (k := k) ?_ ?_
    · exact isClosed_eq ((cont_tor_pull _).comp (u ..)) (u ..)
    · exact fun v => (j v).restrict i r t l e
  · intro i X Y w a b n r t cr
    revert x
    refine (fr.wheel p).closed (k := k) ?_ ?_
    · exact isClosed_eq ((cont_tor_pull _).comp (u ..)) (u ..)
    · exact fun v => (j v).cross i r t cr
  · intro i X w a b z r l e
    revert x
    refine (fr.wheel p).closed (k := k) ?_ ?_
    · exact isClosed_eq ((cont_tor_pull _).comp (u ..)) (u ..)
    · exact fun v => (j v).pre i r l e
  · intro i X w a b z r l e
    revert x
    refine (fr.wheel p).closed (k := k) ?_ ?_
    · exact isClosed_eq ((cont_tor_push _).comp (u ..)) (u ..)
    · exact fun v => (j v).suf i r l e

lemma Rhythm.pure {k} (x : D.F.pred k) : (s.glyph x).Pure .full := by
  have u := h.cont_glyph (k := k)
  have j (e : PPTerm σ.V k) : (s.glyph (d.gen e)).Pure .full := by
    rw [← bySpell_term]
    exact c.glyph _
  constructor
  · intro p X v w a b l
    revert x
    refine fr.v.closed (k := k) ?_ ?_
    · exact isClosed_eq ((Mor.continuous_push _).comp (u ..)) (u ..)
    · exact fun e => (j e).stable p a b l
  · intro X Y w a b l
    revert x
    refine fr.v.closed (k := k) ?_ ?_
    · exact isClosed_eq ((Mor.continuous_pull _).comp (u ..)) (u ..)
    · exact fun e => (j e).restrict a b l
  · intro X Y Z w j _
    have r (X w) : rk (s.glyph x X w) = rk x * (T.mult * X.val.mass) := h.generic X w _
    rw [r,r,r,j.mass]
    ring

lemma Rhythm.spec (H : P.Valid) (p) {k} (x : D.S.pred k) (X w)
    {a b} (l : a ≤ b) :
    s.ink p x 0 X w a b = P.sp p a b _ (s.glyph (D.sf x) X w) := by
  have := H.spec (Set.mem_univ p.val)
  revert x
  refine fr.s.closed (k := k) ?_ ?_
  · exact isClosed_eq ((h.cont_joint p X w a b).comp (D.read p 0).cont_app)
      (((P.spec p).continuous_sp ..).comp ((h.cont_glyph X w).comp D.sf.cont_app))
  · intro e
    have j := c.single p e X w l
    erw [bySpell_gen,bySpell_joint,Spell.gen,Spell.joint,PPTerm.eval_rename,PPTerm.eval_rename] at j
    simp_rw [d.sv] at j
    rw [ink, D.sf.toHom.app_eval_term,(D.read p 0).toHom.app_eval_term]
    exact j.symm

variable [Full R] (H : T.Valid) (G : Fits T)
include H G

lemma Rhythm.funded [ETape.DepthAPI] {k} (x : D.F.pred k) :
    (s.glyph x).Cheap .full T.mult := by
  have cl := Glyph.closed_cheap H.mult_pos.le (h.dist_glyph (k := k))
  refine fr.v.closed cl ?_ x
  intro e
  change (s.glyph (d.gen e)).Cheap _ _
  rw [← bySpell_term]
  exact c.toWarm.cheap_term G H.mult_pos _

omit H in
lemma Rhythm.backed [ETape.RankAPI] (hL : t.L ≤ L) {k} (x : D.H.pred k) :
    (s.glyph (D.hf x)).Backed .full := by
  have u (X w) : Continuous (fun x : D.H.pred k => s.glyph (D.hf x) X w) :=
    (h.cont_glyph X w).comp D.hf.cont_app
  have st : (s.glyph (D.hf x)).Stencil := by
    refine fr.h.closed (Glyph.closed_stencil (G _) (fun x => s.glyph (D.hf x)) u) ?_ x
    intro e
    have j : D.hf (e.eval d.h) = d.gen (e.rename σ.hv) := by
      rw [D.hf.toHom.app_eval_term,Spell.gen,PPTerm.eval_rename]
      simp_rw [Roster.hv,d.sv,d.hs]
      rfl
    rw [j,← bySpell_term]
    exact c.toWarm.stencil G _
  refine st.backed (G _) hL (h.pure fr c _).stable (r := rk (D.hf x) * T.mult)
    (fun X w => ?_)
  rw [mul_assoc]
  exact h.generic X w _

lemma Rhythm.warm [ETape.RankAPI] [ETape.DepthAPI] (hL : t.L ≤ L) :
    s.paint.Warm .full where
  pure x := h.pure fr c x
  cheap x := h.funded fr c H G x
  for_ink p _ x := {
    toPure := by
      change (s.ink p x).Pure .full
      have eq : s.ink p x = s.turning p (D.read p 0 x) := by
        funext i
        rw [ink,Recital.turning,D.turn_read,add_zero]
      rw [eq]
      exact h.turning fr c p _
    zero _ l := h.spec fr c H.places p x _ _ l
    periodic i X w a b _ _ := by
      change s.ink p x _ _ _ _ _ = s.ink p x _ _ _ _ _
      rw [ink,ink,D.periodic]
  }
  flat p _ x := by
    intro i X w a b _ _
    change s.ink p (D.hs x) i X w a b = s.ink p (D.hs x) 0 X w a b
    rw [ink,ink,D.horizontal]
  backed x := h.backed fr c G hL x

end Recital

/-- Realize a calm paint by a strict station, generated by the paint. -/
lemma Paint.Calm.conduct [Full R] [ETape.RankAPI] [ETape.DepthAPI]
    (H : T.Valid) (G : Fits T) (hL : t.L ≤ L)
    {g : Paint σ t T} (c : g.Calm) :
    ∃ (D : Desk t) (s : Recital D T) (d : Spell σ D),
      d.Fills ∧ s.Strict ∧ s.bySpell d = g := by
  obtain ⟨X,e,_⟩ := frame_of_mass hL (inv_pos.mpr H.mult_pos)
  have hx : T.mult * X.val.mass = 1 := by rw [e,mul_inv_cancel₀ H.mult_pos.ne']
  obtain ⟨D,s,d,fr,h,eq,sw⟩ := Draft.draft H hx c
  subst g
  refine ⟨D,s,d,fr,?_,rfl⟩
  exact {
    rank x X w := h.generic X w x
    length p _ x X w _ _ l := h.length H.places p x X w l
    warm := h.warm fr c H G hL
    turning p _ x := h.turning fr c p x
    switch hp := ((sw ..).mp hp).2
    reflect hp he := (sw ..).mpr ⟨hp,he⟩
  }

end OAI.NumberTheory.Langlands.GaloisReciprocity
