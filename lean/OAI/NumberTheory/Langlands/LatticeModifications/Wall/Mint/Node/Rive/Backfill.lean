module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive.Furnish
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
# Extensions of ink from vertical loci

* `Yard.extend_whole`: lift a special-fibre K-class to ink on the total
  space, reaching the reduced special locus.
* `Yard.touch_eq`: two inks agreeing on the reduced stamp agree on a
  sufficiently thin stamp. We allow a different cap (support constraint)
  on the second ink, provided readings on that stamp can still be made
  with the original cap.
* `CutOut.look_eq`: a way of checking that two such inks agree on a
  reduced stamp, by readings on special fibre.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node

open _root_.CategoryTheory AG Space Filter

set_option autoImplicit false

namespace Rive

variable {k : Type} [Field k] {X Y Z : Node k}
variable {u : Map Y X}
variable {s t : EStamp X.gd}

structure CutOut (u : Map Y X) : Prop where
  strict : u.Strict
  cart : u.map.Cart
  closed : ClosedImm u.f

private lemma extMap {a b : Map Y X} (e : a.f = b.f) (f : a.map.arr = b.map.arr) : a = b := by
  rcases a with ⟨a, ⟨a', _⟩, _⟩
  rcases b with ⟨b, ⟨b', _⟩, _⟩
  cases e
  cases f
  rfl

lemma CutOut.cancel (h : CutOut u) {a b : Map Z Y} (e : a.trans u = b.trans u) : a = b :=
  have := h.closed.mono
  have := h.cart.sq.mono_fst_of_mono
  extMap
    ((cancel_mono u.f).mp (congrArg Map.f e))
    ((cancel_mono u.map.arr).mp (congrArg (·.map.arr) e))

lemma CutOut.factor (h : CutOut u) (r : Reduced Z.space) (v : Map Z X)
    (hv : Set.range (ptMap v.f) ⊆ Set.range (ptMap u.f)) :
    ∃ a, Map.trans a u = v := by
  have := h.closed.mono
  obtain ⟨a, e⟩ := h.closed.exists_lift r v.f hv
  obtain ⟨b, f⟩ := h.cart.factor v.map a e
  refine ⟨⟨a, b, ?_⟩, extMap e f⟩
  rw [← show _ = _ from h.strict]
  intro z hz
  apply v.sub
  rwa [Set.mem_preimage, ← e, ptMap_comp]

lemma CutOut.visit (h : CutOut u) (hs : s.supp ⊆ Set.range (ptMap u.f)) :
    ∃ a, Map.trans a u = Rive.visit (plot s) ∧
      ∀ z, ptMap a.f z ∈ (s.pull u.map).supp := by
  obtain ⟨a, e⟩ := h.factor (plot s).reduced (Rive.visit (plot s))
    ((plot s).range.subset.trans hs)
  refine ⟨a, e, fun z => ?_⟩
  rw [EStamp.pull_supp, Set.mem_preimage, ← ptMap_comp]
  change ptMap (a.trans u).f z ∈ _
  rw [e]
  exact (plot s).mem z

abbrev land (r : Reduced Y.space) {t : X.gd.Pixel}
    (hv : ∀ z, ptMap u.f z ∈ t.set) : Map Y (lot t) :=
  via u (t.lift r hv) rfl

lemma Ink.val_congr (i : Ink X) {v : Map Y X} {a b : _} (e : u = v) :
    i.val u a = i.val v b := by cases e; rfl

lemma Ink.wide_pull {i : Ink X} (h : s.supp ⊆ i.lining.supp) (u : Map Y X) :
    (s.pull u.map).supp ⊆ (i.pull u).lining.supp := by
  change _ ⊆ (i.lining.pull _).supp
  rw [EStamp.pull_supp, EStamp.pull_supp]
  exact Set.preimage_mono h

lemma Ink.val_via (i : Ink X) {t : X.gd.Pixel} (h : t.set ⊆ i.lining.supp)
    (r : Reduced Y.space) (hv : ∀ z, ptMap u.f z ∈ t.set)
    (b : _) : i.val u b = (land r hv).kPull (i.read h) :=
  (i.nat (visit t) (blank_visit h) (land r hv)).symm

section

variable [ChartedAPI k] [WK.TowerAPI k]
  (x : Yard X) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

include x p in
lemma Yard.extend_whole (h : CutOut u) (hs : Set.range (ptMap u.f) = s.supp)
    (r : Reduced Y.space) (y : Y.K) :
    ∃ oil : Ink X, s.supp ⊆ oil.lining.supp ∧ ∃ b, oil.val u b = y := by
  obtain ⟨a, e, _⟩ := h.visit hs.symm.subset
  obtain ⟨oil, wide, o⟩ := x.ink_up p (a.kPull y)
  have hv (z) : ptMap u.f z ∈ (plot s).set := hs.subset (Set.mem_range_self _)
  have inv : (land r hv).trans a = .refl Y := by
    apply h.cancel
    change (land r hv).trans (a.trans u) = u
    rw [e]
    rfl
  refine ⟨oil, wide, blank_image r (hs.subset.trans wide), ?_⟩
  rw [oil.val_via wide r hv, o, ← Map.kPull_trans, inv, Map.kPull_refl]

end

/-! ### Change of cap -/

abbrev rehat (X : Node k) (q : X.gd.Pixel) : Node k :=
  ⟨X.space, X.gd, q.set, q.closed, q.stable⟩

lemma Yard.hat (x : Yard X) (q : X.gd.Pixel) : Yard (rehat X q) :=
  ⟨x.chart, x.airy, x.flat⟩

abbrev toHat (u : Map Y X) (q : X.gd.Pixel)
    (h : ptMap u.f ⁻¹' q.set ⊆ Y.cap) : Map Y (rehat X q) :=
  ⟨u.f, u.map, h⟩

abbrev inHat (u : Map Y X) (q : X.gd.Pixel) :
    Map (rehat Y (q.pull u.map)) (rehat X q) :=
  ⟨u.f, u.map, .rfl⟩

lemma CutOut.hat (h : CutOut u) (q : X.gd.Pixel) : CutOut (inHat u q) :=
  ⟨rfl, h.cart, h.closed⟩

variable {q : X.gd.Pixel}

abbrev look (h : s.supp ∩ q.set ⊆ X.cap) : Map (lot (plot s)) (rehat X q) :=
  toHat (visit _) q (lot_pre h)
abbrev touch (h : s.supp ∩ q.set ⊆ X.cap) : Map (slice s) (rehat X q) :=
  toHat (slit _) q (slit_pre h)

abbrev Ink.look (i : Ink (rehat X q)) (h : s.supp ∩ q.set ⊆ X.cap)
    (b : s.supp ⊆ i.lining.supp) : (lot (plot s)).K :=
  i.val (Rive.look h) (blank_visit (t := plot s) b)

abbrev Ink.touch (i : Ink (rehat X q)) (h : s.supp ∩ q.set ⊆ X.cap)
    (b : i.lining.ideal ≤ s.ideal) : (slice s).K :=
  i.val (Rive.touch h) (fun _ x => bot_unique ((b _).trans x.property.le))

lemma Ink.shrink_touch (i : Ink (rehat X q)) (h : s.supp ∩ q.set ⊆ X.cap)
    (g : t.supp ∩ q.set ⊆ X.cap)
    (e : t.ideal ≤ s.ideal) (b : i.lining.ideal ≤ t.ideal) :
    (Ink.shrink e).kPull (i.touch g b) = i.touch h (b.trans e) :=
  i.nat _ _ _

open Splash

/-- Equality on the reduced stamp upgrades to equality on thin stamps,
even when comparing with an ink on a different cap. -/
lemma Yard.touch_eq [ChartedAPI k] [WK.TowerAPI k]
    (x : Yard X) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {i : Ink X} {j : Ink (rehat X q)}
    {h : s.supp ∩ q.set ⊆ X.cap}
    {a : s.supp ⊆ i.lining.supp} {b : s.supp ⊆ j.lining.supp}
    (e : i.read (t := plot s) a = j.look h b) :
    ∀ᶠ n in atTop,
      ∃ h' a' b', i.take (s := x.drop p s n) a' = j.touch h' b' := by
  have u (n) : (x.drop p s n).supp ∩ q.set ⊆ X.cap := by rw [x.range]; exact h
  obtain ⟨t, a', b'⟩ := ((x.swallow p s a).and (x.swallow p s b)).exists
  let z := i.take a' - j.touch (u t) b'
  have zb : (proj x p s t).kPull z = 0 := by
    dsimp only [z]
    erw [map_sub, sub_eq_zero, Ink.take, i.nat, Ink.touch, j.nat]
    exact e
  obtain ⟨m, r, k⟩ := kernel x p s z zb
  dsimp only [z] at k
  rw [map_sub, sub_eq_zero, i.shrink_take, j.shrink_touch (u m)] at k
  filter_upwards [eventually_ge_atTop m] with n l
  have l' := congrArg (face x p s l).kPull k
  rw [i.shrink_take, j.shrink_touch (u n)] at l'
  exact ⟨_, _, _, l'⟩

lemma meet_pre (u : Map Y X) (h : s.supp ∩ q.set ⊆ X.cap) :
    (s.pull u.map).supp ∩ (q.pull u.map).set ⊆ Y.cap := by
  rw [EStamp.pull_supp]
  exact fun _ a => u.sub (h a)

/-- Agreement on a vertical locus may be checked after reducing to special fibre. -/
lemma CutOut.look_eq (c : CutOut u) (vert : s.supp ⊆ Set.range (ptMap u.f))
    {i : Ink X} {j : Ink (rehat X q)} {h : s.supp ∩ q.set ⊆ X.cap}
    {a : s.supp ⊆ i.lining.supp} {b : s.supp ⊆ j.lining.supp}
    {z : _}
    (e : (i.pull u).read (t := plot (s.pull u.map)) (Ink.wide_pull a u) =
      (look (meet_pre u h)).kPull (j.val (inHat u q) z)) :
    i.read (t := plot s) a = j.look h b := by
  rw [j.nat] at e
  obtain ⟨v, w, hv⟩ := c.visit vert
  let l := land (t := plot (s.pull u.map)) (plot s).reduced hv
  have rel : l.trans ((look (meet_pre u h)).trans (inHat u q)) = look h :=
    have a := congrArg Map.f w
    have b := congrArg (·.map.arr) w
    extMap a b
  have f := congrArg l.kPull e
  erw [Ink.read, (i.pull u).nat, j.nat] at f
  exact ((i.val_congr w.symm).trans f).trans (j.val_congr rel)

end Rive
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
