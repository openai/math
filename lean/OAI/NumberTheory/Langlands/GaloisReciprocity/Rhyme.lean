module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Harmony
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cymbal
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Playback
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Duet
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Fusion

/-!
# Harmony carried through casting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Blend Arith Filter
open scoped Ac

variable {L : ℝ} {f : Fixture L} {t : Terrain} {s : League f t} {v : Venue f}

/-- Arrangement marks both recitals in the cast. -/
structure Arrangement {D E : s.campus.Kiosk} {m : Map v.B.R v.B.R}
    {b : Broadcast v D.toDesk} {c : Broadcast v E.toDesk} (h : Harmony m b c) where
  σ : Roster
  g : Paint σ t h.T
  w : Venue f
  k : Cast s w σ
  sub : g.record .full ⊆ k.film.Record
  lit : Relights (Film.profile (v := v) ⟨h.T,g,h.valid⟩) k.film.profile
  u : D.roster.Map σ
  z : E.roster.Map σ
  left : D.Push k.K
  right : E.Push k.K
  u_pull : g.pull u = h.left.paint
  z_pull : g.pull z = h.right.paint
  left_dec : left.Decodes (k.d.pull u)
  right_dec : right.Decodes (k.d.pull z)
  left_saves : Campus.Saves D k.K left
  right_saves : Campus.Saves E k.K right

variable {D E : s.campus.Kiosk} {m : Map v.B.R v.B.R}
    {b : Broadcast v D.toDesk} {c : Broadcast v E.toDesk}

lemma Harmony.arrange (h : Harmony m b c) (hs : s.OnAir) (hv : s.Member v)
    (hb : b.Plays D) (hc : c.Plays E) : Nonempty (Arrangement h) := by
  let x : Film v (D.roster.sum E.roster) t :=
    ⟨h.T, h.left.paint.sum h.right.paint, h.valid⟩
  have hx : x.Hot := h.kept_left.laws.warm.sum h.kept_right.laws.warm
  obtain ⟨w, _, hw⟩ := hs.air hv
  obtain ⟨k,sub,lit⟩ := hw x hx
  obtain ⟨l,dl,sl⟩ := cast_decode hs.le D
    (Broadcast.Widens.plays h.widens hb) k Roster.inl (Film.pull_record_sub sub Roster.inl)
  obtain ⟨r,dr,sr⟩ := cast_decode hs.le E
    (Broadcast.Widens.plays h.symm.widens hc) k Roster.inr (Film.pull_record_sub sub Roster.inr)
  exact ⟨⟨_,_,_,k,sub,lit,Roster.inl,Roster.inr,l,r,rfl,rfl,dl,dr,sl,sr⟩⟩

def Arrangement.symm {h : Harmony m b c} (a : Arrangement h) : Arrangement h.symm :=
  ⟨a.σ,a.g,a.w,a.k,a.sub,a.lit,a.z,a.u,a.right,a.left,a.z_pull,a.u_pull,
    a.right_dec,a.left_dec,a.right_saves,a.left_saves⟩

namespace Arrangement

variable {h : Harmony m b c} (a : Arrangement h)

private lemma scalar {x y : ℝ} (h : ∀ w : ℝ, w*x ≤ w*y) : x = y :=
  le_antisymm (by simpa using h 1) (by simpa using h (-1))

lemma generic (hL : t.L ≤ L) {i} (e : PPTerm a.σ.V i) {q : ℝ}
    (k : ∀ X, rk (a.g.gen X 0 e) = q * X.val.mass) : rk (a.k.d.gen e) = q := by
  apply scalar
  intro w
  apply (a.k.b.checkGen a.k.d hL e w (w*q)).mp
  apply a.sub
  intro X _
  rw [Fin.sum_univ_one, h.unit, one_mul]
  exact le_of_eq (by change _ * rk (a.g.gen X 0 e) = _; rw [k, mul_assoc])

lemma joint (hL : t.L ≤ L) (p : t.good) {i} (e : PPTerm a.σ.Local i) {q : ℝ}
    (k : ∀ X l r, l < r →
      (v.B.P.place p).len (a.g.joint X 0 p l r e).obj = q * ((r-l)*X.val.mass)) :
    rk (a.k.d.joint p e) = q := by
  apply scalar
  intro w
  apply (a.k.b.checkJoint a.k.d hL p e w (w*q)).mp
  apply a.sub
  intro X _ l r hl
  rw [Fin.sum_univ_one, h.unit, one_mul]
  exact le_of_eq (by
    change _ * (v.B.P.place p).len (a.g.joint X 0 p l r e).obj = _
    rw [k _ _ _ hl, mul_assoc])

lemma u_glyph {i} (x : D.F.pred i) : a.g.glyph (a.u.v x) = h.left.glyph x :=
  congrArg (·.glyph x) a.u_pull

lemma u_ink (p) {i} (x : D.S.pred i) : a.g.ink p (a.u.s x) = h.left.ink p x :=
  congrArg (·.ink p x) a.u_pull

lemma z_glyph {i} (x : E.F.pred i) : a.g.glyph (a.z.v x) = h.right.glyph x :=
  a.symm.u_glyph x

lemma z_ink (p) {i} (x : E.S.pred i) : a.g.ink p (a.z.s x) = h.right.ink p x :=
  a.symm.u_ink p x

lemma gen_overlap (hL : t.L ≤ L) {i} (x : D.F.pred i) (y : E.F.pred i) {q}
    (k : ∀ X, rk (h.left.glyph x X 0 ⊓ h.right.glyph y X 0) = q * X.val.mass) :
    rk (a.left.f x ⊓ a.right.f y) = q := by
  let e : PPTerm a.σ.V i := .inf (.var (a.u.v x)) (.var (a.z.v y))
  have A : rk (a.k.d.gen e) = q := by
    apply a.generic hL
    intro X
    simp only [Paint.gen, e, PPTerm.eval, Paint.generic]
    rw [u_glyph, z_glyph]
    exact k X
  rw [a.left_dec.v, a.right_dec.v]
  simp only [Spell.gen, e, PPTerm.eval] at A
  exact A

lemma read_overlap (hL : t.L ≤ L) (p i j) (x : D.S.Single) (y : E.S.Single) {q}
    (k : ∀ X l r, l < r →
      (v.B.P.place p.val).len (h.left.ink p x i X 0 l r ⊓ h.right.ink p y j X 0 l r).obj =
        q * ((r-l)*X.val.mass)) :
    rk (a.k.K.read p i (a.left.s x) ⊓ a.k.K.read p j (a.right.s y)) = q := by
  let e : PPTerm a.σ.Local Mat.one := .inf (.var (i,a.u.s x)) (.var (j,a.z.s y))
  have A := a.joint hL p e (by
    intro X l r hl
    simp only [Paint.joint, e, PPTerm.eval, Paint.pitched]
    rw [u_ink, z_ink]
    exact k X l r hl)
  rw [a.left_dec.s,a.right_dec.s]
  simp only [Spell.joint, e, PPTerm.eval] at A
  exact A

end Arrangement

namespace Harmony

variable (h : Harmony m b c)

/-- Equality of overlaps implies split. -/
private lemma split {A : Type} [Lattice A] [BoundedOrder A] [Ranked A]
    (hz : rk (⊥ : A) = 0) (a : A) {x y : A} (hc : IsCompl x y)
    (he : rk (a ⊓ x) + rk (a ⊓ y) = rk a) :
    a ⊓ x ⊔ a ⊓ y = a := by
  have d := hc.disjoint.mono (show a ⊓ x ≤ x from inf_le_right)
    (show a ⊓ y ≤ y from inf_le_right)
  apply eq_of_le_of_rk_ge (sup_le inf_le_left inf_le_left)
  exact le_of_eq (by rw [← he, ← rk_sup_add_rk_inf, d.eq_bot, hz, add_zero])

variable [AgeReach v.B.P] [EvalRank]
open MeasureTheory

lemma crossed (p : t.good) (i : ℤ) (x : E.F.Single) {j k : D.S.Single} (hc : IsCompl j k) :
    (h.left.ink p j).Splits (h.left.ink p k) .full i (h.right.glyph x) := by
  apply Ink.check_splits (T := h.T) h.valid.fit
    (h.solo.reader_for p j).toPure (h.solo.reader_for p k).toPure
    (h.symm.solo.uniform x).stable
  intro X l r hl
  use 0
  have hcomp := ppCompl (T := redPPView (v.B.P.place p) l r (h.T.S X 0))
    ((h.left.localAt p X 0 l r).comp (D.read p i).toHom) hc
  let a := h.right.chalk p x X 0 l r
  let y (u : D.S.Single) : Sb (v.B.P.reduce p l r (h.T.S X 0).obj) := h.left.ink p u i X 0 l r
  change a ⊓ y j ⊔ a ⊓ y k = a
  apply split (by simp) _ hcomp
  change rk (a ⊓ y j) + rk (a ⊓ y k) = rk a
  have := h.valid.places.spec (p := p) trivial
  have A : rk a = (r-l)*(rk x * X.val.mass) := by
    rw [← len_rk h.valid.places p]
    refine ((v.B.P.spec p).len_sp l r _ (h.right.glyph x X 0)).trans ?_
    change _ * rk (h.right.glyph x X 0) = _
    rw [width,max_eq_left (sub_nonneg.mpr hl),h.kept_right.laws.rank,h.unit,one_mul]
  have B (u) : rk (a ⊓ y u) = rk a * rk u := by
    rw [A, ← len_rk h.valid.places p]
    refine (h.flip.switch p x (D.read p i u) (c.white_local p x)
      (b.reader_local p u i) (b.black_flat (.read i u)) X hl).trans ?_
    simp only [integral_const,probReal_univ,one_smul]
    ring
  rw [B,B,← mul_add, ← rk_sup_add_rk_inf, hc.sup_eq_top,hc.inf_eq_bot,
    RankPP.rk_bot,add_zero, show rk (⊤ : D.S.Single) = 1 from D.S.len_one, mul_one]

end Harmony

namespace Arrangement

variable {h : Harmony m b c} (a : Arrangement h)
  [AgeReach v.B.P] [EvalRank]
open MeasureTheory

lemma side (hL : t.L ≤ L) : Desk.FusionSide a.left a.right where
  indep x y := a.gen_overlap hL x y (h.side.generic x y)
  binary x y := a.gen_overlap hL (D.F.prod x x) y (h.side.binary x y)
  indep_read p i j x y := by
    apply a.read_overlap hL p i j x y
    intro X l r hl
    refine (h.side.wheel p (D.read p i x) (E.read p j y)
      (b.reader_local p x i) (c.reader_local p y j) (c.black_flat (.read j y))
      X hl.le).trans ?_
    simp
  switch p i {x x'} hc y := by
    apply a.k.firm.reflect (ppCompl a.left.s.toHom hc)
    rw [a.left_dec.s,a.left_dec.s,a.right_dec.v]
    change Roster.Check.split p i (a.u.s x) (a.u.s x') (a.z.v y) ∈ a.k.film.Record
    apply a.sub
    change (a.g.ink p (a.u.s x)).Splits (a.g.ink p (a.u.s x')) .full i (a.g.glyph (a.z.v y))
    rw [a.u_ink,a.u_ink,a.z_glyph]
    exact h.crossed p i y hc

lemma fusion (hL : t.L ≤ L) : Desk.Fusion a.left a.right :=
  ⟨a.side hL, a.symm.side hL⟩

end Arrangement

theorem League.OnAir.fusion [EvalRank] [HarmonicsAPI] (hs : s.OnAir)
    (reach : ∀ w : Venue f, AgeReach w.B.P) (D E : s.campus.Kiosk) :
    ∃ (J : s.campus.Kiosk) (l : D.Push J) (r : E.Push J),
      Desk.Fusion l r ∧ Campus.Saves D J l ∧ Campus.Saves E J r := by
  obtain ⟨w, hw, k⟩ := hs.simul (fun i : Bool => if i then D else E)
  have := reach w
  obtain ⟨b, hb⟩ := show ∃ b : Broadcast w D.toDesk, b.Plays D from k true
  obtain ⟨c, hc⟩ := show ∃ c : Broadcast w E.toDesk, c.Plays E from k false
  obtain ⟨r⟩ := HarmonicsAPI.exists_harmonics w _ hs.wide
  obtain ⟨h⟩ := r.harmony b c (League.spokes D) (League.spokes E)
  obtain ⟨a⟩ := h.arrange hs hw hb hc
  exact ⟨_,_,_,a.fusion hs.le,a.left_saves,a.right_saves⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
