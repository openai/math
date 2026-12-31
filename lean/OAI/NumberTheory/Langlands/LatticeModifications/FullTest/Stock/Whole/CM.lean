module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Rebound
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Resolution
import OAI.NumberTheory.Langlands.LatticeModifications.Test.CM
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Stairwell
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastVenue
import OAI.NumberTheory.Langlands.DG.LayerSb
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Saturation via CM clearing on cheap contexts (adapted from Upper)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG cpx Filter

variable [Serre.Available.{0}]

structure Whole (S : Stock M) : Prop extends S.Safe where
  depot : S.Depot
  ready : Littoral.Ready S.w S.v
  mask (i) : Subsingleton (M.Mask i)

namespace Whole

variable (w : S.Whole) (s : S.Word)

include w in
lemma port [Littoral.Diode] : S.Harbor :=
  ⟨w.basic, w.ideal, w.depot, Littoral.Diode.press w.ready⟩

def Beyond (s : S.Word) (p : S.Packet) := s.tag.width ≤ p.val.tag.width

structure Trial (s : S.Word) where
  x : Context M Idle
  cheap : S.Cheap x
  spot : S.spot x s.pkt

omit [Serre.Available.{0}] in
lemma Trial.spot_of (b : Trial s) {p} (h : Beyond s p)
    (u : b.x.Use S.s (tokens p)) :
    S.spot b.x p :=
  ⟨u, wide_white b.spot.white
    ((broad p).meter b.cheap.toOK u).approaches.supports
    (fun i => add_le_add le_rfl (h i))⟩

abbrev page {s} (b : Trial s) := w.scan.read b.cheap.toOK

def tests : Filter (Trial s) where
  sets := {P | ∃ A, S.Used A ∧ ∀ b, b.x.Use S.s A → b ∈ P}
  univ_sets := ⟨_,.empty,fun _ _ => Set.mem_univ _⟩
  sets_of_superset := fun ⟨_,a,h⟩ g => ⟨_,a,fun _ k => g (h _ k)⟩
  inter_sets := fun ⟨_,a,h⟩ ⟨_,b,k⟩ => ⟨_,a.union b, fun _ u =>
    ⟨h _ (u.mono (In.left ..)), k _ (u.mono (In.right ..))⟩⟩

lemma domain {p} (h : Beyond s p) : ∀ᶠ b in tests s, (w.page b).dom p :=
  ⟨_,(holds p).used, fun b => Trial.spot_of s b h⟩

lemma covered {X} (d : Cover X (Beyond s)) :
    ∀ᶠ b in tests s, Cover X (page w b).dom :=
  eventually_all.mpr fun i => domain w s (d i)

def Cert (X) (k) := ∀ᶠ b in tests s, (page w b).reads X k

lemma cert_packet {p} (h : Beyond s p) {n} (k : n ≠ 0) :
    Cert w s ((cpx.ι _).obj p) n :=
  (domain w s h).mono fun b d => (page w b).reads_of_gap (fun _ => d) (fun _ => k.symm)

lemma noBad {X} (z : S.Floats X) :
    ∀ᶠ b in tests s, ¬ (page w b).Bad X := by
  obtain ⟨_,a,t⟩ := z
  exact ⟨_,a, fun b u => t _ b.cheap u _⟩
lemma cert_null {X} (z : S.Floats X) (d : Cover X (Beyond s)) (n) :
    Cert w s X n := by
  unfold Cert
  filter_upwards [covered w s d,noBad w s z] with b f u
  have ac : Acyclic ((page w b).apply X f) := by_contra fun k => u ⟨f,k⟩
  exact ⟨f,ac n⟩

private lemma isCert [RoofLaw] : S.test.IsCert (Beyond s) (Cert w s) where
  shift n x := x.mono fun b => ((page w b).reads_shift n).mpr
  move {X Y n} f x d i := by
    obtain ⟨Z,z,g,t⟩ := S.book.test.witness_unit f i
    unfold Cert at x ⊢
    filter_upwards [x,covered w s d,noBad w s (w.floats z)] with b xb yb u
    have h := (g _).mpr ⟨(page w b).cover xb,yb⟩
    exact (t (page w b) h (by_contra fun j => u ⟨h,j⟩) n).mp xb

open Cue

private lemma solve {X : S.test.Tw.Obj} (b : Trial s) {f} (h : Cycle X 0 s.pkt f)
    (k : (page w b).reads X 0) : Littoral.Solved S.s S.v (cue X s f) b.x := by
  obtain ⟨D,a⟩ := k
  have p := w.scan.page _ b.cheap.toOK
  have ds := b.spot
  have j (p) (d : S.spot b.x p) : Littoral.Seen S.s S.v (b.x.sheet * p.val) :=
    w.scan.fit (p := p) b.cheap.toOK d
  refine ⟨j s.pkt ds, fun i => j (X.cell (cell X 1 i)) (D _),
    fun i => j (X.cell (cell X 0 i)) (D _), ?_⟩
  let Y := (page w b).apply X D
  have en (n) : Enumerates Y n (cell X n) :=
    let w := enumeration X n
    ⟨w.inj,w.shift,w.all⟩
  let v (i) : (s.pkt ⟶ X.cell i) →+ (S.image b.x.sheet s.pkt ⟶ Y.cell i) :=
    .mk' (S.arrow b.x.sheet) (fun _ _ => p.add ds (D i) _ _)
  have c : Cycle Y 0 _ (fun i => v i (f i)) := by
    constructor
    · intro i w
      rw [h.zero i w, map_zero]
    · intro j
      rw [← map_zero (v j), ← h.sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => (p.comp ds (D i) (D j) (f i) (X.d i j)).symm
  have focus : Focus Y 0 (fun i => v i (f i)) := c.zero
  exact (focus.efface_block (en 1) (en 0)).mp (eff_iff.mp a _ _ c)

omit [Serre.Available.{0}] in
private lemma cheap (m : S.Ideal) {t : TestCase M Idle} (h : t.Ready S.s S.w.roles)
    (k : S.policy t.caster.text) : S.Cheap t.ctx :=
  ⟨h.context,
   ⟨.ofParcel h.pre.packParcel, show S.policy (t.pre.sheet M).box.use by
      rw [Term.sheet_use]; exact m.mono k (In.right ..)⟩, h.usage, m.mono k (In.left ..)⟩

variable [Littoral.Diode] [RoofLaw]

include w

private lemma clears : S.test.ClearsColumns (Beyond s) (Cert w s) s.pkt := by
  intro X gap c f h
  refine S.test.eq_zero_of_pass h (rebound w.port w.mask gap h ?_)
  intro A u
  obtain ⟨B,v,t⟩ := c
  obtain ⟨a,r,p⟩ := w.depot _ ((u.union v).union s.ok.usage)
  have r' := r.mono (In.left ..)
  obtain ⟨d,n,k⟩ := Littoral.Diode.clears w.ready
  refine ⟨a, r'.mono (In.left ..), p, k _ _ ⟨s.ok,
    fun j => uses (S.book.go_rep (f (cell X 0 j))),
    fun i j => uses (S.book.go_rep (X.d (cell X 1 i) (cell X 0 j))), r.mono (In.right ..), ?_⟩⟩
  filter_upwards [n.live s.tag s.ok.approaches.supports] with i j g
  have spot : S.spot (a.sample (d s.tag i)).ctx s.pkt :=
    ⟨show Context.Use _ _ (tokens s.pkt) by
       rw [s.tokens_pkt]; exact (r.start _ g).mono (In.right ..),
     by change S.F.White ((a.sample (d s.tag i)).ctx.sheet.tag + s.tag).width
        rw [Context.tag]; exact j⟩
  let b : Trial s := ⟨_, cheap w.ideal (r.trial _ g) (p _ g), spot⟩
  exact solve w s b h (t b ((r'.start _ g).mono (In.right ..)))

omit [Littoral.Diode] [RoofLaw] [Serre.Available.{0}] w in
lemma beyond (p) (g : S.test.cone.Pos (label p - label s.pkt)) : Beyond s p := by
  intro i
  by_cases hi : i ∈ S.F
  · exact_mod_cast (show (s.tag.width i : ℝ) ≤ (p.val.tag.width i : ℝ)
        from (sub_pos.mp (g ⟨i,hi⟩)).le)
  rw [s.ok.approaches.supports i hi, (broad p).approaches.supports i hi]

omit [Littoral.Diode] in
lemma serves : S.test.ResolvesOn (Beyond s) :=
  w.toSafe.resolves _ ⟨_, beyond s⟩

lemma vanish {Y n} (p : S.Packet) (d : S.test.label s.pkt = S.test.label p)
    {X} (g : Y ≅ S.test.q.ob X) (x : Cert w s X (-n)) :
    Subsingleton (val p ⟶ S.test.T.triCat.shift Y n) := by
  have h := w.port.ranked.vanish_of_rank_pos _ d
    (show 0 < rk s.pkt by rw [s.rank]; exact zero_lt_one)
    ((clears w s).vanish (isCert w s) (serves w s) x)
  let i := (TriCat.shift_iso (C := S.test.T.triCat) g n).some
  exact ⟨fun _ _ => (cancel_mono i.hom).mp (h.allEq _ _)⟩

theorem good : S.test.Good where
  toRanked := w.port.ranked
  resolves := w.toSafe.resolves
  concentrated p q g n hn := by
    obtain ⟨s,d,_⟩ := draw_lab w.depot (S.test.label p) .empty
    exact vanish w s p d (.refl _) (cert_packet w s (beyond s q (by unfold label; rwa [d]))
      (neg_ne_zero.mpr hn))

theorem detects : S.Detects where
  toScans := w.scan
  resolution := w.resolution
  floats X := by
    refine ⟨fun fl => S.test.null_of_orth (fun p n => ?_), fun z => w.floats z⟩
    obtain ⟨s,d,_⟩ := draw_lab w.depot (S.test.label p) .empty
    obtain ⟨Y,g,f,i⟩ := serves w s X
    exact vanish w s p d (asIso (S.test.q.h.map f)) (cert_null w s (w.move f i fl) g _)

end Whole
end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
