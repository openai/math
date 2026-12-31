module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.RimLaw.Rim
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Iris
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Focus.Shutter
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Orb.Ext
import OAI.NumberTheory.Langlands.Price.Distance
import OAI.NumberTheory.Langlands.TriCat.TriShift
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.BenchFare

/-!
# Through the prism

Orb assembly proof given lower laws. Internal steps:

* `shimmer`: stereoscope readings on a pair of tokens make a
  flared patch with common ambient-wire target.
* `twinkle`: along an edge at a plate point, this gives TwinReads
  after passing through cohomology and reading the passive wall arrow.
* `lights`: applied to the whole single-axis pencil, the projected
  raster supports these comparisons on each tile.
* `issue`: bill the shared tab through credit.
* `glint`: choose the common boundary prism for given scopes.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

set_option backward.isDefEq.lazyProjDelta false

open Emission Supply PIT Lab DG
open scoped Ac

namespace Orb
open _root_.CategoryTheory Probe Oriel

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I} {F : Face} {m : f.records I}
  {c : Seal.Mode} {t : XP.Narrow (f.years I)} {a : ℚ}
local notation "X₀" => f.bare U F m c
local notation "X₁" => f.paid U F m c t a

local notation "M" => Oriel.tab t U F a m c

variable (A : StarFinder f U F m c) (B : MoonFinder f U F m c t a)
  (r : Lens B.focus)
  (left : (f.bare U F m c).Scope)
  (right : (f.paid U F m c t a).Scope)

def Waxing : Prop :=
  ∀ {q} (v : Valuable (m.station U F) (XP.head F a) q),
    q.tag.yaw = 0 → (B.glass.v.ι v).IsIso

abbrev mirror (w : Waxing B) : Oriel.Monocle t U F a m :=
  ⟨B.glass.v,w⟩

lemma waxing [MonocleAPI] {p s} (hb : t.Backed U F a m p s) : Waxing B := by
  obtain ⟨v⟩ := MonocleAPI.get hb
  intro q h z
  have epi : (B.glass.v.ι h).Epic := by
    apply Mor.epic_iff_range.mpr
    erw [B.glass.v.room h, ← v.room h]
    exact Mor.epic_iff_range.mp (v.whole h z).epic
  exact Mor.Monic.isIso (B.glass.v.monic h) epi

variable (G : (f.bare U F m c).venue.C ⟶ (tab t U F a m c).C)
local notation "J" => pour t U F a m c
local notation "Y" => A.focus.gauge.Y

abbrev seat (V : Voucher G) : IsoA (acFunctor G.h (X₀).seed)
    (acFunctor (J).h (X₁).seed) :=
  acIso (Graph.Rep.isoAt V (X₀).root)

lemma shimmer
    {σ : Type} [Fintype σ] {d : σ → ℕ}
    (k : Stereoscope t U F a m d)
    {i : Line ℚ d} {w : Waxing B} {V : Voucher G}
    {R : (M).C.Obj ⥤ (silver (Y).metal).C.Obj} [R.Additive]
    (s : Iris (t := t) (U := U) (F := F) (m := m)
      («Y» := (Y)) k (mirror B w) A.ready.chart B.ready.chart V i R)
    {x : (X₀).Token} {x' : (X₁).Token}
    (e : x = k.point i) (e' : x' = k.point' i)
    (l : (X₀).fol.roll.live (X₀).root x) (l' : (X₁).fol.roll.live (X₁).root x')
    (eq : (Y).rise (B.focus.exit _ _ l') = (Y).rise (A.focus.exit _ _ l)) :
    Flared (acFunctor G.h) (acFunctor (J).h) (seat G V)
      (acFunctor (silverIn (Y).metal).h) (acFunctor R)
      (A.focus.eye x) (B.focus.eye x') (A.focus.wink _ _ l)
      (eq ▸ B.focus.wink _ _ l') := by
  subst x; subst x'
  refine ⟨⟨fun Z => acIso (s.toBare.app Z),fun f => s.toBare.hom.naturality f⟩,
    ⟨fun Z => acIso (s.toPaid.app Z),fun f => s.toPaid.hom.naturality f⟩,?_⟩
  obtain ⟨_,_,hz⟩ := s.square _ l
  exact hz

variable {A B r left right} (g : Glint A B r left right)

abbrev tie (n : g.plate.Point) :=
  (A.lens.read (g.tile n)).symm.trans (((f.see U).iso (g.δ n)).trans (r.read (g.tile' n)))

lemma tie_wink (n) :
    (tie g n).inv ≫ₐ A.focus.col (g.tile n) = B.focus.col (g.tile' n) := by
  apply (r.read (g.tile' n)).hom_isIso.cancel_left.mp
  erw [r.via]
  change _ ≫ₐ
    (((r.read (g.tile' n)).inv ≫ₐ (f.see U).map (g.δ n).inv) ≫ₐ (A.lens.read (g.tile n)).hom) ≫ₐ _ =
      (f.see U).map (g.duet.wall A B r g.safe g.safe' n)
  rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.hom_inv_seq, Lens.via, g.inverse]
  erw [AF.map_aid, Mor.seq_aid]

lemma twinkle (n : g.plate.Point)
    {R : (M).C.Obj ⥤ (silver (Y).metal).C.Obj} [R.Additive]
    {σ : Type} [Fintype σ] {d : σ → ℕ}
    (k : Stereoscope t U F a m d)
    {i : Line ℚ d} {w : Waxing B} {V : Voucher G}
    (s : Iris (t := t) (U := U) (F := F) (m := m)
      («Y» := (Y)) k (mirror B w) A.ready.chart B.ready.chart V i R)
    (e : k.point i = (g.tile n).p) (e' : k.point' i = (g.tile' n).p)
    {E' : Ac.{0}} {H : AF (silver (Y).metal).C.triCat.ac E'}
    {ext : AF (f.E U) E'}
    (cmp : AI ((acFunctor (silverIn (Y).metal).h).seq H) ((Y).H0.seq ext)) :
    TwinReads (acFunctor G.h) (acFunctor (J).h) (seat G V)
      ext ((acFunctor R).seq H)
      (A.focus.Γ (g.tile n).p) (B.focus.Γ (g.tile' n).p) (tie g n) := by
  have h := shimmer A B G k s e.symm e'.symm (g.tile n).live (g.tile' n).live rfl
  have j := (h.post cmp).push (A.ready.tails.settle.app _).hom
  erw [A.focus.wink_frame, B.focus.wink_frame] at j
  exact j.reads _ (A.snapIso ..).hom_isIso (tie_wink g n)

lemma lights [PricingAPI] [PackLaw] [MonocleAPI] [IrisAPI]
    (V : Voucher G) (billed : Billed G)
    {p s} (backed : t.Backed U F a m p s)
    (fits : g.Fits) :
    ∃ (E' : Ac.{0}) (_ : Abel E') (_ : Measured E')
      (ext : AF (f.E U) E'),
      ext.Scales 1 ∧
      TwinLights (A.lens.album left) (r.album right) g.tile g.tile'
        (acFunctor G.h) (acFunctor (J).h) ext g.plate.budget ((M).P.price g.z)
        (fun n => (f.see U).iso (g.δ n)) := by
  obtain ⟨cheap, ⟨h, pos, ready, eq⟩, _⟩ := fits
  rw [eq] at cheap ⊢
  have hw : pt (Plate.z h) ∈ Probe.upper := by
    intro _
    change 0 < (Plate.z h).im
    rw [Plate.z_im]; exact_mod_cast pos

  let j := g.duet.prism rfl
  let := Fintype.ofFinite j.σ
  let k : Stereoscope t U F a m j.dim :=
    ⟨j.ruler,j.tag,j.width,j.zero,j.s,j.s',j.spine,j.enters,j.covers,j.cal,j.cal'⟩
  let tint := mirror B (waxing B backed)
  obtain ⟨u,shine,lit⟩ := IrisAPI.focus
    k tint A.ready.chart B.ready.chart V backed A.ready.tails.toGood billed
    g.duet.paid.pencil j.route ⟨_, Stencil.soft hw cheap⟩

  have sterling : (silver (Y).metal).Good :=
    Metal.pack_good (fun _ => A.ready.tails.metal)
  obtain ⟨E', _, _, ext, H, scale, zero, ⟨cmp⟩⟩ :=
    read_diag _ A.ready.tails sterling (g := silverIn _)
      (DMap.shows_one.mp A.ready.tails.metal.shows_pack)

  have d := DMap.shows_one.mp ((shine hw cheap).shows sterling)
  refine ⟨_, inferInstance, inferInstance, ext, scale,
    g.plate.draw d.exact H, seat G V, ?_, ?_⟩
  · exact ready.projects zero d ((Price.Close.refl _).mono (by norm_num)) (Raster.agrees_refl _)
  · intro n
    obtain ⟨i, e, e'⟩ := j.here (g.plate.grade n)
    let q := ln g.d (g.plate.grade n)
    obtain ⟨v⟩ := lit q i e'.symm
    have : (u.trace q).Additive :=
      (d.exact.comp (eval_exact _ _ _ (pt (g.plate.grade n)))).additive
    exact twinkle G g n k v e e' cmp

omit [Serre.Available] [Db.Law] in
private lemma steps {C D : DGCat.{0}} [Stable C] [Stable D]
    (L : C ⟶ D) : Shift (acFunctor L.h) :=
  fun X n => (L.exact.shift X n).map acIso

lemma issue [PricingAPI] [PackLaw] [MonocleAPI] [IrisAPI]
    [XP.Service] [BookLaw] [SealLaw] [Price.InitialAPI]
    {p s} (backed : t.Backed U F a m p s)
    (fits : g.Fits) :
    ∃ o : Orb A B r left right, o.toGlint = g ∧ o.Good := by
  have v := backed.valid c c
  obtain ⟨G, hg⟩ := v.sold
  change (X₀).venue.C ⟶ (M).C at G
  refine ⟨⟨g,(M).C.triCat,(M).P.price g.z,acFunctor G.h,acFunctor (J).h⟩,
    rfl, fits, steps G, steps J, lights G g hg.gen.some hg backed fits, ?_⟩
  rintro w k χ ⟨q,cq,bq,tq,rq⟩
  have ok := bq.through cq
  obtain ⟨chg,L,hL⟩ := v.license.late_at (F.cone.tube_subset_ctube fits.tube)
    (ok.inland v.license (F.cone.tube_subset_ctube F.cone.base_mem) fits.tube)
  let μ := (t.venue U F a m c).late F.cone (XP.railPath F) q
  refine ⟨fun Z => (μ Z).re, ⟨fun _ _ _ h => congrArg Complex.re (chg h), L, ?_⟩, ?_, ?_⟩
  · intro Z
    have h := hL Z
    rw [v.license.staffed.bench.fare_eq fits.tube] at h
    exact (Complex.abs_re_le_norm _).trans h
  · have e := tq.via v.ready v.license ok hg
    erw [DMap.collect_one] at e
    exact fun Z => congrArg Complex.re (congrFun e Z)
  · have e := v.license.collect ok
    rw [DMap.collect_one] at e
    exact fun Z => congrArg Complex.re ((congrFun e Z).trans (rq Z))

variable (A B r)

omit [Db.Law] in
private lemma shared (ha : 0 < a) (l : left.Open) (q : right.Open)
    (n : ∃ x, right.Allows x 0) :
    ∃ x, left.Allows x 0 ∧ right.Allows x 0 := by
  obtain ⟨x,u,hx⟩ := l.some
  obtain ⟨y,hy⟩ := n
  have wx : XP.Live F a x 0 := XP.live_zero ha hx.live
  have wy : XP.Live F a y 0 := hy.live
  have w := wx.add wy
  rw [add_zero] at w
  refine ⟨x+y, ⟨w.white, ?_⟩, ⟨w, ?_⟩⟩
  · rw [← add_neg_cancel u]
    exact l.add hx wy.white
  · rw [add_comm, ← add_zero (0 : (X₁).D)]
    exact q.add hy wx

private abbrev ray (F : Face) : Qty := F.extend 1

omit [Serre.Available] [Db.Law] in
private lemma white : F.White (ray F) :=
  F.plainHead_valid.live_of_pos (x := ray F) (a := 0)
    (F.supports_extend _) (by
      change ∀ i, 0 < qr (F.pack (F.extend 1)) i
      rw [F.pack_extend]
      intro i
      simp)

omit [Db.Law] in
private lemma tube {d x} (j : Track X₀ d x 0 (ray F) 0)
    {h} (pos : 0 < h) :
    j.price h ∈ F.cone.tube := by
  have w : j.s.dir () = 1 :=
    j.dir.trans (F.pack_extend 1)
  change ∀ i, 0 < im (j.s.route (pt (Plate.z h))) i
  have h' : im (pt (Plate.z h)) = (h : ℝ) • qr (Euler.axis ()) := by
    funext i
    change (Plate.z h).im = (_ • qr _ : Unit → ℝ) ()
    simp [Euler.axis_eq_single]
  rw [j.s.im_route,h',map_smul]
  simp [w,pos]

private lemma glint [CoreLaw] [GridAPI]
    (fuel : f.W.Inert) {p s} (backed : t.Backed U F a m p s)
    (l : left.Open) (q : right.Open) (n : ∃ x, right.Allows x 0) :
    ∃ g : Glint A B r left right, g.Fits := by
  have day := CoreLaw.day fuel backed.choose_spec.age c
  have night := CoreLaw.night fuel backed c
  have ha := backed.choose_spec.lit.pos
  obtain ⟨x,hx,hx'⟩ := shared ha l q n
  obtain ⟨j⟩ := night.duet (show F.White x from hx.live).supports white 0
  obtain ⟨pl,ready⟩ := (Plate.here (F.light s)).get
  have pos := Plate.height_pos (F.light s)
  have hz := tube j.bare pos
  have safe := (j.bare.safe day.routes l hx white).on pl
  have safe' := (j.paid.safe night.routes q hx' (XP.live_zero ha white)).on pl
  refine ⟨⟨_,_,_,j,pl,safe,safe',
    fun i => (j.wall_iso A B r safe safe' rfl (night.wax B) i).iso.symm, fun _ => rfl,
    j.bare.price (Plate.height _)⟩, hz, ⟨_,pos,ready,rfl⟩, ?_⟩
  exact (day.movie A).fits j.bare.toBeamlet A.lens safe
    ⟨_,pos,ready,hz,(Price.Close.refl _).mono (by norm_num)⟩

omit [Serre.Available] [Db.Law] in
public theorem orbAPI [CoreLaw] [GridAPI] [PricingAPI] [PackLaw] [MonocleAPI] [IrisAPI]
    [XP.Service] [BookLaw] [SealLaw] [Price.InitialAPI] : OrbAPI where
  get A' B' r' _ _ _ _ fuel backed l q n := by
    obtain ⟨g,fits⟩ := glint A' B' r' fuel backed l q n
    obtain ⟨o,_,ho⟩ := issue g backed fits
    exact ⟨o,ho⟩

omit [Serre.Available] [Db.Law] in
public theorem rimLaw [PricingAPI] [PackLaw] [MonocleAPI] [IrisAPI]
    [XP.Service] [BookLaw] [SealLaw] [Price.InitialAPI] : RimLaw where
  issue g := issue g

end Orb
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

