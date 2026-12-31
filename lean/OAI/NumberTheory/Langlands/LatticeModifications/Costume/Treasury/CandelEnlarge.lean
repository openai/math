module

public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Candel
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorCurrency

/-!
# Candel enlargement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Costume.Treasury

open scoped Ac
open Supply PIT Emission Filter

open Dust

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script} {x : Costume E S} {r : x.Treasury}

private lemma reemit {X X' : K} (e : X = X') {Y Y' : x.B.N}
    {f : Mor (x.wire X) Y} {g : Mor (x.wire X') Y'}
    (h : ArrowEq f g) {v : Spigot X} (hv : v.Rotor E.rank) :
    ∃ v' : Spigot X', v'.Rotor E.rank ∧
      ArrowEq ((v.map x.wire.toSTFun).post f).val ((v'.map x.wire.toSTFun).post g).val := by
  subst X'
  have := h.tgt
  subst Y'
  rw [h.eq]
  exact ⟨_,hv,.rfl⟩

private def cut (v : x.View) (c : ℚ) (k : Bool) {X Y : x.B.N} (f : Mor X Y) :=
  if k then ⊥ else if c = 0 then ⊤ else ((x.eye v).eval.map f).range

private lemma agrees (v : x.View) (c k) {X Y X' Y' : x.B.N}
    {f : Mor X Y} {g : Mor X' Y'} (e : ArrowEq f g) :
    HEq (cut v c k f) (cut v c k g) := by cases e; rfl

variable [ChartKit] (hr : r.Sound) (hx : x.Ready) {a b : S.Record}
include hr hx

lemma Sound.agrees (ha : a.Sound) (hb : b.Sound) (e : b.Enlarges a)
    (c) {A : Tokens} (h : A ⊆ a.tray.kit.tokens) (p : A.Plain) :
    ArrowEq (r.award a c A) (r.award b c A) :=
  (hr.guard hb.names e.sub _ h p c).seq (hx.bill_agrees ha hb e h p)

lemma Sound.aligns (v : x.View) (ha : a.Sound) (hb : b.Sound) (e : b.Enlarges a) (F) :
    (r.torch v).Aligns F a b where
  reissue := by
    rintro c A h _ p _ ⟨-,w,t,rfl⟩
    obtain ⟨z,u,q⟩ := reemit (hx.currency ha hb e h) (hr.agrees hx ha hb e c h p) t
    exact ⟨_,q,p,_,u,rfl⟩
  heq c k A h _ p := Treasury.agrees v c k (hr.agrees hx ha hb e c h p)

lemma Sound.coupon_zero (v : x.View) (ha : a.Sound)
    {A : Tokens} (h : A ⊆ a.tray.kit.tokens) (p : A.Plain) :
    r.coupon v a 0 A = ⊤ := by
  rw [coupon,award,hr.free,Mor.aid_seq]
  obtain ⟨s,t⟩ := hx.bill_split ha h p
  refine (Mor.Epic.of_seq (f := (x.eye v).eval.map s) ?_).range
  rw [← AF.map_seq, t, AF.map_aid]
  exact (Mor.IsIso.aid _).epic

lemma Sound.high_eq (v : x.View) (ha : a.Sound) (c)
    {A : Tokens} (h : A ⊆ a.tray.kit.tokens) (p : A.Plain) :
    (r.torch v).cut a c false A = r.coupon v a c A := by
  by_cases t : c = 0
  · subst c; rw [hr.coupon_zero hx v ha h p]; rfl
  · exact ite_eq_right t

end OAI.NumberTheory.Langlands.LatticeModifications.Costume.Treasury
