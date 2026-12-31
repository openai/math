module

public import OAI.NumberTheory.Langlands.LatticeModifications.VendorCurrency
import OAI.NumberTheory.Langlands.LatticeModifications.Safe
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Year stocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust Emission

private theorem zeroArrowEq {C : Ac} {X Y X' Y' : C}
    {f : Mor X Y} {g : Mor X' Y'} (s : X = X') (t : Y = Y')
    (h : IsZeroA X ∨ IsZeroA Y) : ArrowEq f g := by
  subst X' Y'
  rcases h with h|h
  · exact .ofEq ((h.eq_from f).trans (h.eq_from g).symm)
  · exact .ofEq ((h.eq_to f).trans (h.eq_to g).symm)

namespace Graded
variable {N : Ac.{0}} [Tensor N] {α : Type} [DecidableEq α]
  {r r' : Graded N (α → ℤ)} {B B' : Finset α}

theorem covers_of_focused (h : r.Focused B) (h' : r'.Focused B')
    (s : B ⊆ B') (a : Book.Agrees B r.book r'.book) : r.Covers r' B := by
  have obj {x} (hx : Housed B x) : r.v x = r'.v x := by
    by_cases d : IsDeg B x
    · obtain ⟨w,hw,rfl⟩ := d
      exact a.obj hw
    · rw [h _ d, h' _ ((hx.word_iff s).not.mp d)]
  have unit (z : Graded N (α → ℤ)) : ArrowEq z.book.unit z.unit.hom := by
    dsimp [book]
    apply castArrow_arrowEq
  refine ⟨obj, (unit r).symm.trans (a.unit.trans (unit r')), ?_⟩
  intro x y z eq hx hy
  have hz : Housed B z := eq ▸ hx.add hy
  have es := congrArg₂ (· ⊗ₒ ·) (obj hx) (obj hy)
  have et := obj hz
  have zero {w} (nw : ¬IsDeg B w) : IsZeroA (r.v w) := by rw [h _ nw]; exact .zero N
  by_cases dx : IsDeg B x
  case neg => exact zeroArrowEq es et (.inl ((tRight _).map_isZero (zero dx)))
  by_cases dy : IsDeg B y
  case neg => exact zeroArrowEq es et (.inl ((tLeft _).map_isZero (zero dy)))
  by_cases dz : IsDeg B z
  case neg => exact zeroArrowEq es et (.inr (zero dz))
  obtain ⟨_,_,rfl⟩ := dx
  obtain ⟨_,_,rfl⟩ := dy
  obtain ⟨_,ha,rfl⟩ := dz
  simpa only [book, dite_eq_left eq] using a.mul (deg_cat eq) ha

end Graded

namespace Costume.Ready
variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} (r : x.Ready) {a b : S.Record}

include r

lemma covers [ChartKit] (s : a.Sound) (t : b.Sound) (e : b.Enlarges a) :
    (x.gear a).Covers (x.gear b) a.tray.kit.tokens := by
  have sub := Tray.tokens_mono e.sub
  have books := Tray.weaveBook_agrees t.names e.sub
    ((ChartKit.law _ _).agrees (r.agrees s t e))
  exact Graded.covers_of_focused (r.safe s).focused (r.safe t).focused sub
    (((r.safe s).agrees.trans books).trans ((r.safe t).agrees.symm.mono sub))

omit r in
private lemma reemit {X X' : K} (eq : X = X') {Y Y' : x.B.N}
    {f : Mor (x.wire X) Y} {g : Mor (x.wire X') Y'}
    (h : ArrowEq f g) {v : Spigot X} (hv : v.Rotor E.rank) :
    ∃ v' : Spigot X', v'.Rotor E.rank ∧
      ArrowEq ((v.map x.wire.toSTFun).post f).val ((v'.map x.wire.toSTFun).post g).val := by
  subst X'
  have := h.tgt
  subst Y'
  rw [h.eq]
  exact ⟨_,hv,.rfl⟩

lemma stocks [ChartKit] (e : E.On) (v : x.View) :
    (x.year v).Stocks (x.buttons v) where
  stock a _ A _ p := ⟨_, p.plain, _, e.rotor _, rfl⟩
  rank a _ A _ _ := by
    rintro ⟨-,w,hw,rfl⟩
    exact (r.rank w.carrier).trans hw.rank
  covers _ _ := r.covers
  replicate _ _ s t u := by
    rintro A h _ ⟨p,w,hw,rfl⟩
    obtain ⟨z,hz,q⟩ := reemit (r.currency s t u h) (r.bill_agrees s t u h p) hw
    exact ⟨_,q,p,_,hz,rfl⟩

end Costume.Ready
end OAI.NumberTheory.Langlands.LatticeModifications
