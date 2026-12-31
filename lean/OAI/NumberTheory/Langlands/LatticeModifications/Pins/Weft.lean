module

public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.Amplifier
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorPP.Spectate

/-!
# Weft of an embedding

The graph of an asymptotic map of PP systems. Witnesses compatible on
representatives for all operations; many witnesses allowed. Gives an
honest embedding in the rank ultraproduct.

Wefts lift to amplifiers on both sides, and preserve additional, literal,
equations (e.g. move compatibility).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins

open scoped Ac
open Filter
open scoped Topology

variable {C : Ac} [Tensor C] {I : Type*}

/-- A representative calculus. Read `link p q` as: `q` certifies the image of `p`. -/
structure Weft (U : UFrame I) (P : WireSys C) (Q : I → WireSys C) where
  link {X} : P.pred X → (∀ i, (Q i).pred X) → Prop
  has {X} (p : P.pred X) : ∃ q, link p q
  top {X} : link (⊤ : P.pred X) (fun _ => ⊤)
  bot {X} : link (⊥ : P.pred X) (fun _ => ⊥)
  inf {X} {p r : P.pred X} {q s} :
    link p q → link r s → link (p ⊓ r) (fun i => q i ⊓ s i)
  sup {X} {p r : P.pred X} {q s} :
    link p q → link r s → link (p ⊔ r) (fun i => q i ⊔ s i)
  map {X Y p q} (f : Mor X Y) : link p q →
    link (P.map f p) (fun i => (Q i).map f (q i))

  pre {X Y p q} (f : Mor X Y) : link p q →
    link (P.pre f p) (fun i => (Q i).pre f (q i))
  cyl {X} {p : P.pred X} {q} (Y) : link p q →
    link (P.ten.cyl Y p) (fun i => (Q i).ten.cyl Y (q i))
  rank {X} {p : P.pred X} {q} : link p q →
    Tendsto (fun i => rk (q i)) U.f (𝓝 (rk p))

namespace Weft

variable {U : UFrame I} {P : WireSys C} {Q : I → WireSys C}
    (w : Weft U P Q) {X Y Z : C}

section Ul

variable {R : WireSys C} (h : WireSys.UL U Q R)

theorem rank_cls {p : P.pred X} {q} (a : w.link p q) :
    rk (h.cls q) = rk p :=
  tendsto_nhds_unique (h.tendsto_rk _) (w.rank a)

theorem cls_eq {p : P.pred X} {q q'} (a : w.link p q) (b : w.link p q') :
    h.cls q = h.cls q' := by
  have l := w.rank_cls h (w.inf a b)
  rw [h.cls_inf, inf_idem] at l
  exact (eq_of_le_of_rk_ge inf_le_left ((w.rank_cls h a).trans l.symm).le).symm.trans
    (eq_of_le_of_rk_ge inf_le_right ((w.rank_cls h b).trans l.symm).le)

def emb : P.Emb R where
  app p := h.cls (w.has p).choose
  app_top := (w.cls_eq h (w.has _).choose_spec w.top).trans h.cls_top
  app_bot := (w.cls_eq h (w.has _).choose_spec w.bot).trans h.cls_bot

  app_inf p r :=
    (w.cls_eq h (w.has _).choose_spec
      (w.inf (w.has p).choose_spec (w.has r).choose_spec)).trans (h.cls_inf ..)
  app_sup p r :=
    (w.cls_eq h (w.has _).choose_spec
      (w.sup (w.has p).choose_spec (w.has r).choose_spec)).trans (h.cls_sup ..)
  app_map f p :=
    (w.cls_eq h (w.has _).choose_spec
      (w.map f (w.has p).choose_spec)).trans (h.cls_map ..)
  app_pre f p :=
    (w.cls_eq h (w.has _).choose_spec
      (w.pre f (w.has p).choose_spec)).trans (h.cls_pre ..)
  app_cyl Y _ p :=
    (w.cls_eq h (w.has _).choose_spec
      (w.cyl Y (w.has p).choose_spec)).trans (h.cls_cyl ..)
  rk_app p := w.rank_cls h (w.has p).choose_spec

theorem emb_eq {p : P.pred X} {q} (a : w.link p q) :
    w.emb h p = h.cls q :=
  w.cls_eq h (w.has p).choose_spec a

end Ul

/-! Amplify -/

theorem lcyl {p : P.pred X} {q} (Y) (a : w.link p q) :
    w.link (P.ten.lcyl Y p) (fun i => (Q i).ten.lcyl Y (q i)) :=
  w.map _ (w.cyl _ a)

theorem cyl12 {p : P.pred (Y ⊗ₒ X)} {q} (Z) (a : w.link p q) :
    w.link (P.ten.cyl12 Z p) (fun i => (Q i).ten.cyl12 Z (q i)) :=
  w.map _ (w.cyl _ a)

variable {S : Store} {B : ChartBook S} {K : PackOn B C}
    {P' : WireSys C} {Q' : I → WireSys C}
    (A : P.Amplifier K P') (L : ∀ i, (Q i).Amplifier K (Q' i))

/-- The relation on amplified systems. -/
def Lift (p : P'.pred X) (q : ∀ i, (Q' i).pred X) : Prop :=
  ∃ t p' q', w.link p' q' ∧ A.close t p' = p ∧ (fun i => (L i).close t (q' i)) = q


theorem lift_large {p : P'.pred X} {q} (a : w.Lift A L p q) :
    ∀ᶠ t in B.tails, ∃ p' q', w.link p' q' ∧ A.close t p' = p ∧
      (fun i => (L i).close t (q' i)) = q := by
  obtain ⟨s,p',q',a,rfl,rfl⟩ := a
  filter_upwards [B.eventually_le s] with t h
  obtain ⟨u,e⟩ := B.exists_prefix h
  exact ⟨K.install P e p', fun i => K.install (Q i) e (q' i),
    w.map _ (w.lcyl _ a), A.close_install .., funext fun i => (L i).close_install ..⟩

def amp (full : A.Full) : Weft U P' Q' where
  link := w.Lift A L
  has p := by
    obtain ⟨t,p,rfl⟩ := full p
    obtain ⟨q,a⟩ := w.has p
    exact ⟨_, t,p,q,a,rfl,rfl⟩
  top := ⟨B.empty, _, _, w.top, A.close_top _, funext fun i => (L i).close_top _⟩
  bot := ⟨B.empty, _, _, w.bot, A.close_bot _, funext fun i => (L i).close_bot _⟩
  inf := by
    intro X p r q s a' b'
    obtain ⟨t, ⟨_,_,a,rfl,rfl⟩, _,_,b,rfl,rfl⟩ :=
      ((w.lift_large A L a').and (w.lift_large A L b')).exists
    exact ⟨t, _, _, w.inf a b, A.close_inf .., funext fun i => (L i).close_inf ..⟩
  sup := by
    intro X p r q s a' b'
    obtain ⟨t, ⟨_,_,a,rfl,rfl⟩, _,_,b,rfl,rfl⟩ :=
      ((w.lift_large A L a').and (w.lift_large A L b')).exists
    exact ⟨t, _, _, w.sup a b, A.close_sup .., funext fun i => (L i).close_sup ..⟩
  map f := by
    rintro ⟨t,_,_,a,rfl,rfl⟩
    exact ⟨t, _, _, w.map (_ ◁ₐ f) a, A.close_map .., funext fun i => (L i).close_map ..⟩
  pre f := by
    rintro ⟨t,_,_,a,rfl,rfl⟩
    exact ⟨t, _, _, w.pre (_ ◁ₐ f) a, A.close_pre .., funext fun i => (L i).close_pre ..⟩
  cyl f := by
    rintro ⟨t,_,_,a,rfl,rfl⟩
    exact ⟨t, _, _, w.cyl12 f a, A.close_cyl12 .., funext fun i => (L i).close_cyl12 ..⟩
  rank := by
    rintro X _ _ ⟨t,_,_,a,rfl,rfl⟩
    simpa only [WireSys.Amplifier.rk_close] using w.rank a

variable (full : A.Full)

theorem amp_close (t) {p : P.pred (K.bat t ⊗ₒ X)} {q} (a : w.link p q) :
    (w.amp A L full).link (A.close t p) (fun i => (L i).close t (q i)) :=
  ⟨t,p,q,a,rfl,rfl⟩

theorem amp_base {p : P.pred X} {q} (a : w.link p q) :
    (w.amp A L full).link (A.base p) (fun i => (L i).base (q i)) := by
  simpa using w.amp_close A L full B.empty (w.lcyl _ a)

end Weft

/-! Close a cofinal family of charts by another ultrafilter. -/

variable {D : Type*} (V : UFrame D) {U : UFrame I}
    {P : D → WireSys C} {Q : D → I → WireSys C} {P' : WireSys C}
    (f : ∀ d, (P d).Emb P') (w : ∀ d, Weft U (P d) (Q d))

def roll (h : ∀ {X} (p : P'.pred X), ∀ᶠ d in V.f, ∃ x, f d x = p) :
    Weft (V.prod U) P' (fun di => Q di.1 di.2) where
  link p q := ∀ᶠ d in V.f, ∃ x, f d x = p ∧ (w d).link x (fun i => q (d,i))
  has {X} p := by
    have : ∀ᶠ d in V.f, ∃ y, ∃ x, f d x = p ∧ (w d).link x y := (h p).mono fun d e => by
      obtain ⟨x, rfl⟩ := e
      obtain ⟨y, hy⟩ := (w d).has x
      exact ⟨y, x, rfl, hy⟩
    obtain ⟨q,hq⟩ := V.eventually_exists.mp this
    exact ⟨fun a => q a.1 a.2, hq⟩
  top := Eventually.of_forall fun d => ⟨_, (f d).app_top, (w d).top⟩
  bot := Eventually.of_forall fun d => ⟨_, (f d).app_bot, (w d).bot⟩
  inf a b := (a.and b).mono fun d ⟨⟨_,e,i⟩, _,l,j⟩ =>
    ⟨_, by rw [RawPP.Hom.app_inf, e, l], (w d).inf i j⟩
  sup a b := (a.and b).mono fun d ⟨⟨_,e,i⟩, _,l,j⟩ =>
    ⟨_, by rw [RawPP.Hom.app_sup, e, l], (w d).sup i j⟩
  map l a := a.mono fun d ⟨_,e,i⟩ =>
    ⟨_, by rw [(f d).app_map, e], (w d).map l i⟩
  pre l a := a.mono fun d ⟨_,e,i⟩ =>
    ⟨_, by rw [(f d).app_pre, e], (w d).pre l i⟩
  cyl l a := a.mono fun d ⟨_,e,i⟩ =>
    ⟨_, by rw [(f d).app_cyl, e], (w d).cyl l i⟩
  rank := by
    intro X p q a s hs
    apply V.eventually_prod.mpr
    refine a.mono fun d e => ?_
    obtain ⟨x,hx,i⟩ := e
    rw [← hx, WireSys.Emb.rk_app] at hs
    exact (w d).rank i hs

end OAI.NumberTheory.Langlands.LatticeModifications.Pins
