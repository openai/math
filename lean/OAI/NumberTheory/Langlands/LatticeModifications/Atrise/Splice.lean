module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Buy a single sticker on synchronized slots

Pearls splice (hence one joint-buoy voucher suffices).
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Atrise
open Emission Stereo Supply PIT Cuisine Pair.Illum Hold Filter
open scoped Ac

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}
  {A B C : Face}

abbrev Interlaced (C : Face) (x : Pearl f U m A) (y : Pearl f U m B) :=
  Wave _ U m C (x.slate.box.mul y.slate.box) (x.fare+y.fare) (x.year+y.year) 1

variable (x : Pearl f U m A) (y : Pearl f U m B)

abbrev splice (C : Face) (x : Pearl f U m A) (y : Pearl f U m B) :
    Tide.Buoy I f.K :=
  ⟨⟨fun i => x.bag i ∪ y.bag i, m.mark C, x.fare+y.fare⟩, fun i => x.aux i ⊗ₒ y.aux i⟩

theorem splice_text (g : A.Graft B C) :
    ∀ᶠ i in U.f, CatWords (x.bag i) (y.bag i) ((splice C x y).bag i) := by
  filter_upwards [x.valid.focal.allowed.fits, y.valid.focal.allowed.fits] with i a b
  exact ⟨g.apart a b,rfl⟩

theorem splice_focal (g : A.Graft B C) (w : Interlaced C x y) :
    (splice C x y).toSticker.Focal (m.station U C) := by
  let z := splice C x y
  let p := x.slate.box.mul y.slate.box
  have wx : ∀ᶠ i in U.f, word ((p i).term ((),())) = z.bag i :=
    (splice_text x y g).mono fun i h => by
      change undeg (deg (x.bag i) + deg (y.bag i)) = _
      rw [h.add, undeg_deg]
  have sub : ∀ᶠ i in U.f, z.bag i ⊆ p.use i :=
    wx.mono fun i e => e ▸ p.subset_use i ((),())
  have e : ∀ᶠ i in U.f, (x.year + y.year) i = (z.bag i).width :=
    (splice_text x y g).mono fun _ h => (Tokens.width_union h.disj).symm
  have a := x.valid.focal; have b := y.valid.focal
  refine {
    white := w.white
    width := Near.from_approach (w.marked.approaches.congr e) le_rfl
    allowed := w.marked.allowed.mono sub
    marked := (w.marked.badge.and wx).mono fun i ⟨t,e⟩ => ⟨e ▸ t.1 ((),()), t.2.1.1⟩
    gate := w.marked.badge.mono fun _ h => h.2.2
    trim := w.marked.regular.spare.mono sub
    roleSpare := w.marked.regular.spare.mono sub
    forMark := w.marked.badge.mono fun _ h => h.2.1
    plain := (a.plain.and b.plain).mono fun _ h t ht F k =>
      (Finset.mem_union.mp ht).elim (fun i => h.1 t i F k) (fun i => h.2 t i F k)
    strip := ?_
    same := ?_ }
  · filter_upwards [a.strip,b.strip] with i l r k hk
    obtain ⟨h,n⟩ := Finset.mem_sdiff.mp hk
    change k ∉ (m.mark C i).word at n
    have e : (m.mark C i).word = (x.mark i).word ∪ (y.mark i).word := by
      rw [x.marked,y.marked]; exact (g.lane_word _).symm
    rw [e, Finset.mem_union, not_or] at n
    rcases Finset.mem_union.mp h with h|h
    · exact l _ (Finset.mem_sdiff.mpr ⟨h,n.1⟩)
    · exact r _ (Finset.mem_sdiff.mpr ⟨h,n.2⟩)
  · filter_upwards [a.same,b.same] with i l r t ht
    rw [x.marked] at l; rw [y.marked] at r
    exact (Finset.mem_union.mp ht).elim (l t) (r t)

variable {u : (f.years I).Buttons} {s : ℕ → ℕ}

theorem spliced (g : A.Graft B C) (w : Interlaced C x y) (a : Tide.Primed U u s C m) :
    let z := splice C x y
    z.Valid (f.harbor U m C) ∧
    Wave _ U m C (z.batch (f.harbor U m C)) z.fare (fun i => (z.bag i).width) 1 := by
  intro z
  refine Tide.buoy_valid (a := z) a (splice_focal x y g w) (w.mass.congr fun i => ?_)
  refine congrArg (· * _) ?_
  rw [weight_mul]
  let t := (f.years I) i
  let M := f.press m
  have rank (F) (b : Pearl f U m F) :
      weight M b.slate.box i = t.rank (b.aux i) :=
    weight_word M b.bag (fun j => ((f.years I) j).wires (b.aux j)) i
  rw [rank,rank]
  exact ((M.bench i).rank_tensor _ _).symm.trans ((M.bench i).rank_eq
    ((M.bench i).F.iso (t.wires.mul (x.aux i) (y.aux i))))

/-- Pearl on the joint text. -/
abbrev joint (g : A.Graft B C) (w : Interlaced C x y) (a : Tide.Primed U u s C m) :
    Pearl f U m C :=
  ⟨splice C x y,rfl,(spliced x y g w a).1,(spliced x y g w a).2⟩

theorem joint_year (g : A.Graft B C) (w : Interlaced C x y) (a : Tide.Primed U u s C m) :
    (joint x y g w a).year =ᶠ[U.f] x.year + y.year :=
  (splice_text x y g).mono fun _ h => Tokens.width_union h.disj

end OAI.NumberTheory.Langlands.LatticeModifications.Atrise
