module

public import OAI.NumberTheory.Langlands.LatticeModifications.Eden
public import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Surgery
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.YStamp
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet

/-!
# Movement between Year stations at a fixed face

Use at a `Sew` replacing the gears. Left and right Years *differ*, but
the bill on the left agrees with a bill of the new Year
(at old records). To avoid casts downstream,
parametrize by a left gear. All Year data used at the left
for billing at chosen records will match by defeq.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Markhouse

open _root_.CategoryTheory DG PIT Supply Emission Bonus

variable {I : Type} {T : Theme I} {K : Ac.{0}} [Tensor K]

/-- A Station. Right Year basis; left gear assigned.
`m` is old records; `n` new. -/
structure Span (K : Ac.{0}) [Tensor K] (T : Theme I) where
  U : UFrame I
  F : Face
  m : T.Records
  y : Years K T
  n : T.Records
  z : ∀ i, Graded (y i).bench.N Grade

namespace Span

variable (P : Span K T)

abbrev left : Port K T :=
  ⟨Patchwork.replace P.y (fun i _ => P.z i),P.U,P.F,P.m⟩

abbrev right : Port K T :=
  ⟨P.y,P.U,P.F,P.n⟩

variable [Serre.Available.{0}]

/-- These two stations are presenting one and the same category and prices,
up to this specific price-preserving equivalence. And it even respects
the placement of generators. -/
structure Angle (c : Seal.Mode) where
  incl : Hedge.Includes (M := P.left.M) (R := P.right.M.R) P.left.H P.right.H
  φ : (P.left.A.sec c).C ≅ (P.right.A.sec c).C
  shows ⦃z⦄ : z ∈ P.F.cone.tube →
    φ.hom.Shows ((P.left.A.sec c).P.price z) ((P.right.A.sec c).P.price z) 1
  ferry : (P.left.A.gen c).post φ.hom.h ≅ (P.right.A.gen c).pre (incl.seeds P.F.plainHead.eff)
  reach : P.right.H.Refuge (P.right.A.gen c) incl.graph

namespace Angle

variable {P} {c : Seal.Mode} (a : P.Angle c)

abbrev j := a.incl.seeds P.F.plainHead.eff

abbrev ferries (i) :
    a.φ.hom.h.obj ((P.left.A.gen c).obj i) ≅ (P.right.A.gen c).obj (a.j.obj i) :=
  Graph.Rep.isoAt a.ferry i

include a in
/-- All native packets on the left are also native on the right. -/
lemma ok (p : P.left.bill.test.Packet) :
    P.right.bill.edict.program.ok p.val := by
  have h := P.left.bill.edict.ok_iff.mp p.ok
  let e := P.right.bill.edict
  have u : Usage e.st.U e.st.K e.st.F e.roles p.val.box.use :=
    h.usage.enlarge a.incl.kit a.incl.face (.of_forall fun _ => Set.Subset.rfl)
  exact e.ok_iff.mpr ⟨⟨h.approaches,u.toAllowed,h.term⟩,u,h.bound⟩

abbrev here (p : P.left.bill.test.Packet) : P.right.bill.test.Packet :=
  ⟨_,a.ok p⟩

lemma live (p) (i) :
    P.left.bill.roll.live i p →
    P.right.bill.roll.live (a.j.obj i) (a.here p) := by
  let R := P.F.plainHead.Live (0 + (i.1.val.sheet i.2).tag + p.val.tag)
  exact fun h : R => h

open Filter ULPlan

abbrev L (P : Span K T) (c) (Y : Mint P.left.heart) (p) :=
  P.left.bill.studio.seen P.F.cone c Y p

abbrev R (Y : Mint P.left.heart) (p) :=
  P.right.bill.studio.seen P.F.cone c Y (a.here p)

structure Spark (Y : Mint P.left.heart)
    (s : P.left.bill.studio.Sightline P.F.cone c Y)
    (t : P.right.bill.studio.Sightline P.F.cone c Y)
    (p : P.left.bill.test.Packet) where
  iso : a.φ.hom.h ⋙ a.R Y p ≅ L P c Y p
  gel : ((Pair.Illum.Gear.ofMap a.φ.hom).seq (Pair.Illum.Gear.studio
      P.right.bill.studio P.F.cone c Y (a.here p))).Gel
    (Pair.Illum.Gear.studio P.left.bill.studio P.F.cone c Y p) iso
  pinned v : ∃ ae : ∀ᶠ k in P.U.f,
      P.right.x.yearSight P.U P.F P.n (a.j.obj v) (a.here p) k =
      P.left.x.yearSight P.U P.F P.m v p k,
    ∀ h h',
      iso.hom.app ((P.left.A.gen c).obj v) ≫ (s.iso v p h).hom =
      (a.R Y p).map (a.ferry.hom.app v) ≫ (t.iso (a.j.obj v) (a.here p) h').hom ≫
        Y.up.map (jumpIso (rankedJump ae)).hom

/-- Wage identification through native measurement appointments, over the
equivalence. All rank-one packets, all frames. -/
def Square : Prop :=
  ∀ (Y : Mint P.left.heart), Y.Good 1 →
  ∀ s t p, P.left.bill.test.rank p = 1 → Nonempty (a.Spark Y s t p)

end Angle

set_option backward.isDefEq.lazyProjDelta false in
lemma angle [DayLaw] [Lab.BookLaw] [SealLaw] [EdenLaw] [YStampLaw]
    (z : P.z = fun i => (P.y i).gear (P.m i)) {p s d d'}
    (src : P.y.Age P.U p s d P.F P.m) (tgt : P.y.Age P.U p s d' P.F P.n)
    (aug : Theme.Records.Augment P.U P.F P.m P.F P.n 1)
    (sub : d ⊆ d') (cf : ∃ t ∈ d, ∀ u ∈ d', u.tempo ≤ t.tempo)
    (stamp : P.y.StampAE P.U P.F P.m P.n) (c) :
    ∃ a : P.Angle c, a.Square := by
  rcases P with ⟨U,F,m,y,n,z₀⟩
  dsimp only at *
  subst z₀
  let P : Span K T := ⟨U,F,m,y,n,fun i => (y i).gear (m i)⟩
  have h := (src.sale c tgt aug).admit
  obtain ⟨w⟩ := h.gen
  have i : IsIso (y.next U c F m F n) := src.incl_iso c tgt aug sub cf
  let φ := asIso (y.next U c F m F n)
  let a : P.Angle c :=
    ⟨h.includes,φ,h.at_here.shows,w,src.refuge tgt sub cf h.includes c⟩
  refine ⟨a,fun Y g l r q b => ?_⟩
  obtain ⟨i,dg,e⟩ := YStampLaw.square src tgt aug stamp h.includes c w Y 1 g l r ⟨q,a.ok q⟩ b
  exact ⟨⟨i,dg,e⟩⟩


end Span
end OAI.NumberTheory.Langlands.LatticeModifications.Markhouse
