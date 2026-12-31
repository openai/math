module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ETransportAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Factor
import OAI.NumberTheory.Langlands.AF.SubVia
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Slot fusion cut laws from span laws

Strict-frame comparisons suffice for product equalities because, when the right
test pulls back exactly by restrictions, the pullback through a strict span
equals the slot's actual foreign cut; hence has the expected rank and the error
in the overlap inequality vanishes. No moving-frame continuity argument.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {t : Terrain} {L : ℝ}
  {A B : ETape P L} {m : Map R R} {I J : R.Bundle}
  {g : Span t m I J A B} {f : Swap P m t I J A B}

private lemma home_rank {X : Box L} (x : (A.S X 0).Cut) :
    rk (home P m J A X 0 x) = J.rank * rk x := by
  have r := R.rank_iso (m.exactG.leftExact.objComp_isIso x).iso
  have h := R.rank_iso ((R.exact_leftG J.gen).leftExact.objComp_isIso (m.g.sub x)).iso
  change R.rank ((tLeft J.gen).sub _).obj = _
  rw [← h]
  change R.rank (J.gen ⊗ₒ (m.g.sub x).obj) = _
  rw [R.rank_tensor, ← r, m.rank_eq]
  rfl

private lemma coeff_rank {X : Box L} (z : J.Cut) :
    rk (coeff P m J A X 0 z) = rk z * (A.S X 0).rank := by
  have h := R.rank_iso
    ((TensorExact.tRight_exact (m.g (A.S X 0).gen)).leftExact.objComp_isIso z).iso
  change R.rank ((tRight _).sub z).obj = _
  rw [← h]
  change R.rank (z.obj ⊗ₒ m.g (A.S X 0).gen) = _
  rw [R.rank_tensor, m.rank_eq]
  rfl

private lemma spot_len {p a b X} (hp : ∀ p, m.place (P.place p) = P.place p)
    (x : Sb (P.reduce p a b (A.S X 0).obj)) :
    (P.place p).len (spot P m J A X 0 p a b x).obj = J.rank * (P.place p).len x.obj := by
  unfold spot
  rw [Place.len_rgt, ← m.reduceIso_hom (hp p)]
  unfold Place.len
  rw [R.deg_push_of_monic (IsoA.hom_monic _),
    ← R.deg_iso (m.exactC.leftExact.objComp_isIso x).iso, m.deg_eq]

variable {X Y : t.Frame L}

private lemma foreign_rank (f : Swap P m t I J A B) (y : ((B.S X 0)).Cut) :
    rk (f.foreign X y) = I.rank * rk y := by
  let e := ((plus P m J A).S X 0).mapIso ((plus P m I B).S X 0) (f X)
  rw [← home_rank (m:=m)]
  change rk (e.hom.pull _) = _
  rw [e.pull_eq_push]
  exact (len R.G).sb_push_monic e.inv_monic _

private lemma far_len {p a b} (f : Swap P m t I J A B)
    (hp : ∀ p, m.place (P.place p) = P.place p)
    (y : Sb (P.reduce p a b (B.S X 0).obj)) :
    (P.place p).len (f.far X p a b y).obj = I.rank * (P.place p).len y.obj := by
  let e := (P.reduce p a b).iso (f X)
  rw [← spot_len hp]
  change (P.place p).len (e.hom.pull _).obj = _
  rw [e.pull_eq_push]
  unfold Place.len
  rw [R.deg_push_of_monic e.inv_monic]

private lemma read_eq (hf : Factors g (fun X => (f X).hom)) (h : Inside X Y)
    {y : Glyph t B} (hy : y.Pure .full) :
    g.read X Y (y Y 0) = f.foreign X (y X 0) := by
  unfold Span.read Swap.foreign
  rw [← hf h, Bundle.map_seq _ ((plus P m I B).S X 0), Mor.seq_pull]
  have hb : ((plus P m I B).resG Y X 0).pull (home P m I B Y 0 (y Y 0)) =
      home P m I B X 0 (y X 0) := by
    rw [ETape.resG_amplify, ETape.resG_map]
    unfold home
    rw [← hy.restrict trivial trivial h.le, m.exactG.sub_pull,
      (R.exact_leftG I.gen).sub_pull]; rfl
  rw [hb]

private lemma spot_res {p a b} (hp : m.place (P.place p) = P.place p)
    (y : Sb (P.reduce p a b (B.S Y 0).obj)) :
    ((P.reduce p a b).map ((plus P m I B).res Y X 0)).pull
      (spot P m I B Y 0 p a b y) =
    spot P m I B X 0 p a b (((P.reduce p a b).map (B.res Y X 0)).pull y) := by
  have hc : m.c.Carries (m.reduceIso hp a b _) (m.reduceIso hp a b _)
      ((P.reduce p a b).map (B.res Y X 0))
      ((P.reduce p a b).map (m.c.map (B.res Y X 0))) := m.reduceHom_nat hp a b _
  let f : Mor (m.bundle (B.S X 0)).obj (m.bundle (B.S Y 0)).obj :=
    m.c.map (B.res Y X 0)
  have hz := (P.place p).rgtMap_pull I (m.bundle (B.S X 0)) (m.bundle (B.S Y 0))
    (((P.place p).reduce a b).map f) (m.c.subVia (m.reduceIso hp a b _) y)
  rw [Place.rgtMap_reduce, ← hc.subVia_pull m.exactC] at hz
  exact hz

private lemma view_eq (hf : Factors g (fun X => (f X).hom)) (h : Inside X Y)
    {p} (hp : m.place (P.place p) = P.place p)
    {y : Test t B p} (hy : Flat y) {a b} (hle : a ≤ b) :
    g.view X Y p a b (y Y 0 a b) = f.far X p a b (y X 0 a b) := by
  unfold Span.view Swap.far
  rw [← hf h, AF.map_seq, Mor.seq_pull, spot_res hp, hy.res _ h.le hle]

open MeasureTheory

private lemma close_balance {a b c x y t w z : ℝ}
    (h : Balance (1-a-b+c) (1-b) t z y)
    (hmod : z + w = x + y) (hx : x = a * t) (hy : y = b * t) :
    w = c * t := by
  rcases h with ⟨lo,hi⟩
  linarith

private lemma compl_balance {v : R.Place} {a b : v.Eval → ℝ}
    {t x y : ℝ}
    (h : Balance (∫ e, (1-a e)*(1-b e) ∂v.law) (∫ e, 1-b e ∂v.law) t x y)
    (ha : Continuous a) (hb : Continuous b) :
    Balance (1 - (∫ e, a e ∂v.law) - (∫ e, b e ∂v.law) +
      (∫ e, a e * b e ∂v.law)) (1 - (∫ e, b e ∂v.law)) t x y := by
  have hi {f : v.Eval → ℝ} (hf : Continuous f) : Integrable f v.law :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu := integrable_const (μ := v.law) (1 : ℝ)
  have ha' : Integrable (fun e => 1-a e) v.law := hu.sub (hi ha)
  have hab : Integrable (fun e => 1-a e-b e) v.law := ha'.sub (hi hb)
  have hp : Integrable (fun e => a e * b e) v.law := hi (ha.mul hb)
  rw [show (fun e => (1-a e)*(1-b e)) = (fun e => 1-a e-b e+a e*b e) by funext; ring,
    integral_add hab hp,
    integral_sub ha' (hi hb), integral_sub hu (hi ha),
    integral_sub hu (hi hb), integral_const, probReal_univ, one_smul] at h
  exact h

private lemma local_len {p} {α} {x : Test t A p} (hx : Local x α)
    (X : t.Frame L) {a b} (hle : a ≤ b) :
    (P.place p).len (x X 0 a b).obj = (∫ e, α e ∂(P.place p).law) *
      ((b-a) * (A.mult * X.val.mass)) := by
  rw [← Place.integral_len, funext (fun e => hx.eval e X 0 hle), integral_mul_const]
  exact ((P.place p).isLocal_reduce ..).of_monic (x X 0 a b).incl_monic

private lemma len_mod (v : R.Place) {X : R.C} (x y : Sb X) :
    v.len (x ⊔ y).obj + v.len (x ⊓ y).obj = v.len x.obj + v.len y.obj := by
  unfold Place.len
  rw [← add_div, R.deg_sup_add_deg_inf, add_div]

theorem Factors.laws (hL : 2 * t.L ≤ L)
    (hf : Factors g (fun X => (f X).hom))
    (hp : ∀ p, m.place (P.place p) = P.place p)
    (hA : A.Valid) (hB : (plus P m I B).Valid)
    (hi : I.rank = A.mult) (hj : J.rank = B.mult)
    (hg : g.Good) :
    f.Laws where
  res he := hf.res hL hB hg he
  cross he := hf.cross hL hB hg he
  fixed y hy X := by
    obtain ⟨Y,h⟩ := exists_expansion hL X
    rw [← read_eq hf h hy]
    exact hg.fixed hy h
  backed y hy hy' := by
    obtain ⟨ρ,c,hc⟩ := hy'
    obtain ⟨z,hz,hr,he⟩ := hg.backed hy hc
    refine ⟨z,hz,fun X => eq_of_le_of_rk_ge ?_ ?_⟩
    · obtain ⟨Y,h⟩ := exists_expansion hL X
      rw [← read_eq hf h hy]
      exact he h
    · rw [foreign_rank, coeff_rank, hr, hA.rankS, hi, hc.slot trivial]
      exact le_of_eq (by ring)
  product {x y α β} hx hy X := by
    obtain ⟨Y,h⟩ := exists_expansion hL X
    have hz := hg.product hx hy h
    dsimp only at hz
    rw [read_eq hf h hy.toPure, show (1-α)*(1-β) = 1-α-β+α*β by ring] at hz
    refine close_balance hz (rk_sup_add_rk_inf _ _) ?_ ?_
    · rw [home_rank, hx.rank, hj]; ring
    · rw [foreign_rank, hy.rank, hi]; ring
  local_product {p x y α β} hx hy hy' X {a b} hle := by
    obtain ⟨Y,h⟩ := exists_expansion hL X
    have hz := compl_balance (hg.window hx hy hy' h hle) hx.continuous hy.continuous
    rw [view_eq hf h (hp p) hy' hle] at hz
    refine close_balance hz (len_mod _ _ _) ?_ ?_
    · rw [spot_len hp, local_len hx _ hle, hj]; ring
    · rw [far_len _ hp, local_len hy _ hle, hi]; ring

private lemma flip_square {C : Ac} {X Y X' Y' : C} {e : IsoA X Y} {e' : IsoA X' Y'}
    {u : Mor X X'} {v : Mor Y Y'}
    (h : e.inv ≫ₐ u = v ≫ₐ e'.inv) : e.hom ≫ₐ v = u ≫ₐ e'.hom := by
  rw [← Mor.seq_aid v, ← e'.inv_hom, ← Mor.seq_assoc v, ← h,
    ← Mor.seq_assoc, ← Mor.seq_assoc, e.hom_inv, Mor.aid_seq]

theorem Evidence.system [Coherent R] [NeutralTensor R] [ETape.TransportAPI]
    (hL : 2 * t.L ≤ L) (h : Evidence t P L) :
    ∃ s : System t P P L, s.Laws := by
  obtain ⟨m,N,g,g',hm,hp,hN,hg,hg',hc⟩ := h
  have hv {A B : ETape P L} (hA : ETape.Valid A) (hB : ETape.Valid B) :
      (plus P m (N B) A).Valid := by
    refine ⟨(hA.map hm hp).amplify (hN hB).1 ?_, hA.places⟩
    rw [(hN hB).2]
    exact hB.mult_pos
  have hw {A B} (hA : ETape.Valid A) (hB : ETape.Valid B) :
      (plus P m (N B) A).mult = (plus P m (N A) B).mult := by
    change (N B).rank * A.mult = (N A).rank * B.mult
    rw [(hN hB).2, (hN hA).2, mul_comm]
  choose f hf hf' using fun {A B} (hA : ETape.Valid A) (hB : ETape.Valid B) =>
    Span.exists_swap hL (hv hA hB) (hv hB hA) (hw hA hB)
      (hg.good hA hB) (hg'.good hB hA) (hc hA hB)
  refine ⟨⟨m,N,f⟩, hm, hp, fun hA => (hN hA).1, fun hA => (hN hA).2, ?_, ?_, ?_, ?_⟩
  · intro A B hA hB
    exact Factors.laws hL (hf hA hB) hp hA (hv hB hA)
      (hN hA).2 (hN hB).2 (hg.good hA hB)
  · intro A B hA hB
    exact Factors.laws (f := (f hA hB).symm) hL (hf' hA hB) hp hB (hv hA hB)
      (hN hB).2 (hN hA).2 (hg'.good hB hA)
  · intro A A' hA hA' F
    obtain ⟨k, hk⟩ := hg.natural hA hA' F
    exact ⟨k, fun hB X => Factors.natural hL (hv hB hA') (hf hA hB) (hf hA' hB)
      k X _ (hk hB)⟩
  · intro B B' hB hB' F
    obtain ⟨k, hk⟩ := hg'.natural hB hB' F
    exact ⟨k, fun hA X => flip_square (Factors.natural hL (hv hA hB') (hf' hA hB) (hf' hA hB')
      k X _ (hk hA))⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
