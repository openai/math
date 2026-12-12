module

import OAI.NumberTheory.Transcendence.Deep.Artin.IntegralProof
public import OAI.NumberTheory.Transcendence.Deep.Lisse.ArchPath
public import OAI.NumberTheory.Transcendence.Deep.Lisse.EtTransport
public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellMatrices
import OAI.NumberTheory.Transcendence.MumfordTate.M.WalkProbe
import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong

/-!
# Relative comparison and paths

For a proper cell over a locally finite type ℚ-base, étale to Betti
on a fiber respects monodromy as soon as both sides are known
to have canonical transport (lisse and stiff respectively).
We prove compatibility directly by comparing classes spread to
an étale neighborhood.

Then apply this to the measuring line.
* `EB_walk`, `tr_BET` identify transport with the walk on the measuring plane.
* `exists_agree`: the integral basis at a prepared anchor gives
  an adelic frame.
* `Agree.archComp`, `Agree.rho_arch`: the frame matches Betti
  data on the fibers.
* `Agree.seed`: finite-coefficient version for a single class.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Curves TopologicalSpace

/-! Local-to-global on paths. -/

open scoped unitInterval

private theorem extend_paths {X : Type} [TopologicalSpace X] {x y : X}
    (Q : ∀ z, πpath x z → Prop)
    (hr : Q x (.refl x))
    (hl : ∀ z p, ∃ U : Opens X, z ∈ U ∧
      ∀ w (g : Path z w), (∀ t, g t ∈ U) → (Q z p ↔ Q w (p.trans (.mk g))))
    (p : πpath x y) : Q y p := by
  induction p using Path.Homotopic.Quotient.ind with | mk g =>
  obtain ⟨g,rfl,rfl⟩ := g
  have : ContractibleSpace I := (convex_Icc ..).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  have : SimplyConnectedSpace I := inferInstance
  have : LocallyPathConnectedSpace I := (convex_Icc ..).locallyPathConnectedSpace
  let r (t : I) : Path 0 t := PathConnectedSpace.somePath _ _
  let p (t : I) : πpath (g 0) (g t) := .mk ((r t).map g.continuous)
  have ep (t : I) (s : Path 0 t) : p t = .mk (s.map g.continuous) :=
    congrArg (fun b : πpath (0 : I) t => b.map g)
      (Subsingleton.elim (.mk (r t) : πpath _ _) (.mk s))
  have lc : IsLocallyConstant (fun t => Q _ (p t)) := by
    refine (IsLocallyConstant.iff_exists_open _).mpr fun t => ?_
    obtain ⟨U, ht, h⟩ := hl _ (p t)
    refine ⟨_, (U.isOpen.preimage g.continuous).pathComponentIn t,
      mem_pathComponentIn_self ht, ?_⟩
    rintro u ⟨q,hq⟩
    have e : (p t).trans (.mk (q.map g.continuous)) = p u := by
      rw [ep u ((r t).trans q), Path.map_trans]
      rfl
    exact propext (e ▸ (h _ (q.map g.continuous) hq)).symm
  have eq : Q _ (p 0) = Q _ (p 1) := lc.apply_eq_of_preconnectedSpace ..
  rw [ep 0 (.refl _), ep 1 ⟨.id I, rfl, rfl⟩] at eq
  exact eq.mp hr

namespace Cell

variable {S T : Scheme.{0}} {A : Cell (SFT S)} {B : Cell (SFT T)}
  {R : Type} [Ring R] {i : ℤ}

local notation "idC" => Sp.pt (RingHom.id ℂ)

attribute [local implicit_reducible] Along.IsCart.germHet
attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx
  Along.pullHet

theorem pt_idC (s : S.pt ℂ) : s.hom.pt idC = s :=
  Scheme.pt.ext (show Sp.map _ ≫ s.hom = _ by rw [Sp.map_id, Category.id_comp])

variable (A R i) in
/-- Étale to Betti on a fiber, using the relative sheaf stalk. -/
def relEB (s : S.pt ℂ) (a : A.relHet R i (Arch.toGeomPt s)) : A.HB s R i :=
  (Equiv.ofBijective _ ((A.isCart_bc _).bijective_pullB R i (pt_idC s))).symm
    ((A.bch _).EB idC R i a)

theorem relEB_eq {s : S.pt ℂ} (a b) :
    A.relEB R i s a = b ↔
      (A.bch s.hom).EB idC R i a = (A.bc s.hom).pullB R i (pt_idC s) b :=
  Equiv.symm_apply_eq _

variable [ZigComparison]

theorem Along.IsCart.relEB_germ {u : T ⟶ S} {f : Along B A u} (hf : f.IsCart)
    {s : S.pt ℂ} (l : (Arch.toGeomPt s).Lift u)
    {t : T.pt ℂ} (ht : l.hom.pt idC = t) (hu : u.pt t = s) (b) :
    f.pullB R i hu (A.relEB R i s (hf.germHet R i l b)) = B.EB t R i b := by
  apply ((hf.isCart_lift (A.isCart_bc _) _ l.fac).bijective_pullB R i ht).injective
  rw [← Along.EB_pullHet, ← Along.pullB_comp' _ _ _ _ _ l.fac, lift_comp']
  exact ((relEB_eq ..).mp rfl).symm

theorem Along.IsCart.relEB_stalk {s : S.pt ℂ}
    {C : Cell (SFT (Sp ℂ))} {f : Along C A (Arch.toGeomPt s).hom}
    (hf : f.IsCart) (a) :
    f.pullB R i (pt_idC s) (A.relEB R i s (hf.stalkHet R i a)) =
      C.EB idC R i a :=
  hf.relEB_germ (s := s) ⟨𝟙 _, Category.id_comp _⟩
    (Scheme.pt.pt_id _) (pt_idC s) a

variable {P : Type} [TopologicalSpace P]

omit [ZigComparison] in
open Betti.SpaceOver in
theorem exists_constant_evB (P : Type) [TopologicalSpace P] (s : S.pt ℂ) (a : A.HB s R i) :
    ∃ b : A.probeB (.const P s) R i,
      ∀ p, A.evB R i (.const P s) p rfl b = a := by
  let D := SFT.anOver S
  have h : ∀ p, (ContinuousMap.const P s) p ∈ ({s} : Set _) := fun _ => rfl
  refine ⟨A.natS R i (Functor.whiskerLeft D (probeOnSet _ h)) a, fun p =>
    (A.evS_onSet D R i _ h p rfl a).trans ?_⟩
  exact DFunLike.congr_fun (A.natS_id R i) a

/-- Fiberwise Betti readings of a single étale class come from a single class on the probe. -/
theorem exists_probe_EB (u : S ⟶ T) [IsSFT u] (e : C(P, S.pt ℂ))
    (t : T.pt ℂ) (ht : ∀ p, u.pt (e p) = t) (a : A.Het R i) :
    ∃ b : A.probeB e R i, ∀ p,
      A.evB R i e p rfl b = A.EB (e p) R i a := by
  have sur : Function.Surjective ((A.toPost u).pullHet R i) := by
    simp_rw [Function.Surjective, Along.pullHet_toPost]
    exact (A.mapEX (SFT.postFunctor u) (SFT.forget _) R i).surjective
  obtain ⟨a, rfl⟩ := sur a
  obtain ⟨b,hb⟩ := exists_constant_evB P t (EB _ t R i a)
  exact ⟨_, fun p => ((A.toPost u).evB_probePull R i (d := .const _ t) ht p rfl rfl (ht p) b).trans
    (by rw [hb]; exact ((A.toPost u).EB_pullHet _ _ (ht p) _).symm)⟩

variable [EtaleAnFacts] [EtCellPBC.{0}]
  [IsAffine T] (q : S ⟶ T) [LocallyOfFiniteType q]
  (e : C(P, S.pt ℂ)) (t : T.pt ℂ) (ht : ∀ p, q.pt (e p) = t)

abbrev inclOpen (U : Opens P) : C(U, P) := ⟨_, continuous_subtype_val⟩

include ht

/-- Local comparison of sections. -/
theorem EtProper.exists_local_relEB (h : A.EtProper R)
    (p : P) (a : A.relHet R i (Arch.via e p)) :
    ∃ (U : Opens P) (hp : p ∈ U) (s : (TopSite P).Fam
      (fun z => A.relHet R i (Arch.via e z)) U),
      ((Arch.via e).pullSheets (h.sheets i)).Good s ∧ s p ⟨hp⟩ = a ∧
      ∃ b : A.probeB (e.comp (inclOpen U)) R i,
        ∀ z : U, A.evB R i (e.comp (inclOpen U)) z rfl b =
          A.relEB R i (e z) (s z ⟨z.prop⟩) := by
  obtain ⟨D, _, g, _, y, hy, v, hv⟩ :=
    EtCellPBC.spread (A.isCart_bc (Arch.via e p).hom) h.proper h.torsion a
  let V : S.EtChart := .of g
  obtain ⟨U, hp, l, hl, eq⟩ := ((Arch.via e).over V).exists_good (p := p) ⟨y, hy⟩
  refine ⟨U, hp.down, _, (Arch.via e).pull_good hl (h.chart_good V v), ?_, ?_⟩
  · exact (congrArg _ eq).trans hv
  · let d : C(U, (Sp D).pt ℂ) := ⟨_, Arch.via_good.mp hl⟩
    have ov (z) : g.pt (d z) = (e.comp (inclOpen U)) z :=
      Scheme.pt.ext (l z ⟨z.prop⟩).fac
    have : IsSFT (g ≫ q) := .mk
    obtain ⟨w, hw⟩ := exists_probe_EB (g ≫ q) d t
      (fun z => by rw [Scheme.pt.pt_comp, ov]; exact ht z) v
    obtain ⟨b, rfl⟩ := ((A.isCart_bc g).bijective_probePull R i ov).2 w
    refine ⟨b, fun z => ((A.isCart_bc g).bijective_pullB R i (ov z)).1 ?_⟩
    exact ((A.bc g).evB_probePull R i ov z rfl rfl (ov z) b).symm.trans
      ((hw z).trans ((A.isCart_bc g).relEB_germ (l z ⟨z.prop⟩) (pt_idC (d z)) (ov z) v).symm)

variable {x y : P} (h : A.EtReady R i) (b : A.Stiff (SFT.anOver S) e)

/-- Path compatibility. -/
theorem EtReady.relEB_tr (p : πpath x y) (a) :
    A.relEB R i (e y) ((Arch.path e p).tr h.lisse a) =
      b.tr R i p (A.relEB R i (e x) a) := by
  rw [Arch.path_tr]
  let loc := (h.lisse.pull (Arch.via e)).isLocal
  refine extend_paths (fun z w => A.relEB R i (e z) (loc.tr w a) =
    b.tr R i w (A.relEB R i (e x) a)) (by simp) ?_ p
  intro z w
  obtain ⟨U, hz, s, hs, hw, v, hv⟩ := h.exists_local_relEB q e t ht z (loc.tr w a)
  refine ⟨U, hz, fun z' g hg => ?_⟩
  let u : U := ⟨z, hz⟩
  let u' : U := ⟨z', g.target ▸ hg 1⟩
  have step : b.tr R i (.mk g) (A.relEB R i (e u) (s _ ⟨hz⟩)) =
      A.relEB R i (e u') (s _ ⟨u'.prop⟩) := by
    rw [← hv u, ← hv u']
    exact b.tr_ev R i g _ ⟨_, g.continuous.subtype_mk hg⟩
      (fun _ => rfl) (Subtype.ext g.source) (Subtype.ext g.target) _
  rw [loc.tr_trans, Equiv.trans_apply, Stiff.tr_trans_apply, ← hw,
    loc.tr_good hs g hg _ ⟨u'.prop⟩]
  exact ((b.tr R i (.mk g)).injective.eq_iff.symm).trans
    (iff_of_eq (congrArg (· = _) step))

end Cell

/-! ### The measuring line -/

namespace MeasureET
open MumfordTate.M ArithKit Cell

attribute [local implicit_reducible] Line.basePlane TracePt.evHom Sp.pt
attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx Along.pullHet

variable [ArtinKit] [Betti.StiffGeometry] [EtCellPBC.{0}]

section
variable (S : Stage) {z w : S.base.plane}
  {R : Type} [Ring R] (h : S.atOrdinary.EtReady R S.r)

local notation "legC" => (fun z => leg S (cx S.base z))

set_option maxHeartbeats 600000 in
theorem EB_tr_cx (p : πpath z w) (a) :
    (S.atPt (w : ℂ)).EB (Sp.pt (.id ℂ)) R S.r
        (h.trHet (legC z) (legC w) (anPath S.base p) a) =
      S.trip R (s := .id ℂ) (t := .id ℂ) rfl rfl p
        ((S.atPt (z : ℂ)).EB (Sp.pt (.id ℂ)) R S.r a) := by
  let l := legC z
  let m := legC w
  let g := anPath S.base p
  have ez := l.cart.relEB_stalk (s := S.ordProbe z) (R := R) (i := S.r) a
  have ew := m.cart.relEB_stalk (s := S.ordProbe w) (R := R) (i := S.r) (h.trHet l m g a)
  have ht := h.tr_stalk l m g a
  have : LocallyOfFiniteType (Sp.map (algebraMap ℚ S.R)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have ho (x : S.base.plane) :
      (Sp.map (algebraMap ℚ S.R)).pt (S.ordProbe x) = Sp.pt (algebraMap ℚ ℂ) := by
    rw [Sp.map_pt]
    exact congrArg Sp.pt (Subsingleton.elim ..)
  have hb := h.relEB_tr (Sp.map (algebraMap ℚ _)) S.ordProbe (Sp.pt (algebraMap ℚ ℂ))
    ho (S.stiffOrd _) p (l.stalk R S.r a)
  have hs := S.trip_ord R (s := .id ℂ) (t := .id ℂ) rfl rfl
    (S.on_complex z) (S.on_complex w) p (S.atOrdinary.relEB R S.r (S.ordProbe z) (l.stalk R S.r a))
  exact ew.symm.trans
    ((congrArg _ ((congrArg _ ht.symm).trans hb)).trans (hs.symm.trans (congrArg _ ez)))

variable {y : TracePt S.base.line}

theorem EB_walk_iff_cx (f : y.Hom (cx S.base z))
    (p : πpath S.base.anchor z) (v : S.hereB R) (a) :
    (S.atPt y.x).EB (Sp.pt f.f) R S.r a = S.walk R _ _ f.map_x p v ↔
      (S.atPt (z : ℂ)).EB (Sp.pt (.id ℂ)) R S.r
          (h.trHet (leg S y) (legC z) f.embedding.path a) =
        S.walk R (.id ℂ) z rfl p v := by
  have ht : (Sp.map f.f).pt (Sp.pt (.id ℂ)) = Sp.pt f.f := pt_idC (Sp.pt f.f)
  rw [trHet_change, Along.EB_pullHet _ _ _ ht,
    ← ((S.isCart_change f.f f.map_x).bijective_pullB R S.r ht).1.eq_iff,
    S.change_walk R _ (t := .id ℂ) rfl]

local notation "qC" => algebraMap qbar ℂ
local notation "legQ" => leg S (base S.base)

omit [ArtinKit] [Betti.StiffGeometry] [EtCellPBC] in
theorem anchorCx : qC (base S.base).x = (S.base.anchor : ℂ) :=
  (kit S.base).complex.map_x

theorem EB_walk (p : πpath S.base.anchor z) (v : S.hereB R)
    (a) (ha : (legQ).cell.EB (Sp.pt qC) R S.r a = S.walk R _ _ (anchorCx S) (.refl _) v) :
    (S.atPt (z : ℂ)).EB (Sp.pt (.id ℂ)) R S.r
        (h.trHet legQ (legC z) (walk S.base p) a) =
      S.walk R (.id ℂ) z rfl p v := by
  rw [walk, startC_path, h.trHet_trans_apply _ (legC S.base.anchor), EB_tr_cx,
    (EB_walk_iff_cx S h (z := S.base.anchor) (y := base S.base) (kit S.base).complex (.refl _) v a).mp ha,
    ← LinearEquiv.trans_apply, ← Stage.walk_trans,
    Path.Homotopic.Quotient.refl_trans]

variable {s : y.Ω →+* ℂ}
  (hx : s y.x = (z : ℂ)) (p : πpath S.base.anchor z)
  (g : (kit S.base).Arrow y)

omit [EtCellPBC] [Betti.StiffGeometry] in
def Crosses : Prop :=
  (kit S.base).changePt (z := cx S.base z) ⟨s, hx⟩ g = walk S.base p

omit [EtCellPBC] [Betti.StiffGeometry] in
theorem exists_crosses : ∃ g, Crosses S hx p g ∧
    ∀ t, s ((kit S.base).inc g t) = qC t := by
  let f : y.Hom (cx S.base z) := ⟨s, hx⟩
  obtain ⟨k, hk⟩ := ((kit S.base).bijective_change f).2 (walk S.base p)
  refine ⟨k, hk, fun t => ((kit S.base).inc_change f k t).symm.trans ?_⟩
  rw [hk]
  exact DFunLike.congr_fun (inc_walk S.base p) _

omit [EtCellPBC] [Betti.StiffGeometry] in
theorem arch_crosses (p : S.base.Loop) :
    Crosses S (y := base S.base) (anchorCx S) p (arch S.base p) := by
  have := arch_startC S.base p
  rw [startC_path] at this
  exact this

variable {hx p g} (k : Crosses S hx p g)

include k in
theorem EB_tr (v : S.hereB R) (a)
    (ha : (legQ).cell.EB (Sp.pt qC) R S.r a = S.walk R _ _ (anchorCx S) (.refl _) v) :
    (S.atPt y.x).EB (Sp.pt s) R S.r (h.trHet legQ (leg S y) g a) =
      S.walk R _ _ hx p v := by
  let f : y.Hom (cx S.base z) := ⟨s, hx⟩
  apply (EB_walk_iff_cx S h f p v _).mpr
  rw [← EtReady.trHet_trans_apply]
  rw [show Site.FPath.trans g f.embedding.path = _ from k]
  exact EB_walk S h p v a ha

omit [ArtinKit] [EtCellPBC] in
theorem cast_walk {R : Type} [CommRing R] (v : S.hereB ℤ) :
    (S.atPt y.x).castB (Sp.pt s) S.r ℤ R (S.walk ℤ _ _ hx p v) =
      S.walk R _ _ hx p ((S.atPt S.a).castB _ _ ℤ R v) :=
  S.postS_walk _ hx p v

variable (ℓ : ℕ) [Fact ℓ.Prime] (b : S.atOrdinary.AdicReady ℓ S.r)
include k

theorem tr_BETZ (v : S.hereB ℤ) :
    b.trETZ legQ (leg S y) g
        ((legQ).cell.BETZ (Sp.pt qC) ℓ S.r (S.walk ℤ _ _ (anchorCx S) (.refl _) v)) =
      (S.atPt y.x).BETZ (Sp.pt s) ℓ S.r (S.walk ℤ _ _ hx p v) := by
  symm
  rw [Cell.BETZ_eq]
  intro n
  rw [cast_walk, AdicReady.trETZ_apply]
  apply EB_tr S _ k
  rw [Cell.EB_BETZ, cast_walk (y := base S.base)]

theorem tr_BET (v : S.hereB ℚ) :
    b.trET legQ (leg S y) g
        ((legQ).cell.BET (Sp.pt qC) ℓ S.r (S.walk ℚ _ _ (anchorCx S) (.refl _) v)) =
      (S.atPt y.x).BET (Sp.pt s) ℓ S.r (S.walk ℚ _ _ hx p v) := by
  induction v using ((S.atPt S.a).isBaseChange_castB (Sp.pt (algebraMap ℚ ℂ)) S.r ℤ ℚ).inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul _ _ ih => simp only [map_smul, map_rat_smul, ih]
  | tmul v =>
    rw [← cast_walk (y := base S.base), ← cast_walk,
      Cell.BET_castB, Cell.BET_castB, AdicReady.trET_toRat, tr_BETZ S k]
end

open Module Matrix

variable (S : Setup) (P : S.Prepared) (F : Frame S.toStage S.indices)

local notation "ptQ" => base S.base
local notation "Xq" => S.atPt (TracePt.x ptQ)
local notation "sC" => Sp.pt (algebraMap qbar ℂ)
local notation "ac" => anchorCx S.toStage

/-- Frame agrees with the preparation at the anchor. -/
def Agree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (i),
    F.b p i = (Xq).BET sC p S.r (S.atBasis _ _ ac (.refl _) i)

include P in
theorem exists_agree [SmoothGeneric] : ∃ F, Agree S F := by
  let b := S.atBasis _ _ ac (.refl _)
  let d (p : ℕ) [Fact p.Prime] :=
    (b.baseChange ℚ_[p]).map ((Xq).isBaseChange_BET sC p S.r).equiv
  have eq (p : ℕ) [Fact p.Prime] (i) :
      d p i = (Xq).BET sC p S.r (b i) := by
    unfold d
    rw [Basis.map_apply, Basis.baseChange_apply,
      IsBaseChange.equiv_tmul, one_smul]
  refine ⟨{
    toFullReady := ordinary_ready S.toStage ptQ ?_
    b := d
    int := fun p _ => IntegralBasis.transport (P.integral_atBasis ac (.refl _))
      _ (((Xq).BET sC p S.r).restrictScalars ℤ)
      (fun x => ((Xq).BET_castB sC p S.r x).symm) ?_ (eq p)
    strict := fun p _ => (ArtinKit.integral_and_strict (Xq) sC p S.r).2
  }, eq⟩

  · intro n _
    have : Finite ((Xq).HB sC (ZMod n) S.r) := Module.finite_of_finite (ZMod n)
    exact Finite.of_injective _ (ArtinKit.EB (Xq) sC n S.r).1
  · rw [eq_top_iff]
    rintro x -
    induction x using ((Xq).isBaseChange_BETZ sC p S.r).inductionOn with
    | tmul y => exact Submodule.subset_span (Set.mem_range_self y)
    | add _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul _ _ hx => exact Submodule.smul_mem _ _ hx

namespace Agree

variable {S F} (h : Agree S F)

include h

theorem archComp : ArchComp S F.transport where
  basis_start _ p _ i := by
    rw [F.basis_start]; exact h p i
  basis_walk y s _ hx γ := by
    obtain ⟨g, k, inc⟩ := exists_crosses S.toStage hx γ
    refine ⟨g, inc, fun p _ i => ?_⟩
    rw [show F.transport.basis p g i = _ from F.basis_apply p (leg S.toStage y) g i,
      h p i, Setup.atBasis_apply, Setup.atBasis_apply,
      tr_BET S.toStage k]

include P

theorem coords (p : ℕ) [Fact p.Prime] (v : S.hereB ℤ) :
    (F.int p).coords ((Xq).BETZ sC p S.r (S.walk ℤ _ _ ac (.refl _) v)) =
      algebraMap ℤ ℤ_[p] ∘ P.integral.coords v := by
  rw [← P.coords_walk ac (.refl _) v]
  exact (P.integral_atBasis ac (.refl _)).coords_map (F.int p)
    _ (((Xq).BET sC p S.r).restrictScalars ℤ)
    (fun x => ((Xq).BET_castB sC p S.r x).symm) (h p) _

theorem rho_arch (γ : S.base.Loop) :
    F.rho (arch S.base γ) =
      GeneralLinearGroup.map (algebraMap ℤ ZHat) (S.P.mon γ) := by
  ext i j p
  obtain ⟨p,hp⟩ := p
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,hv⟩ := P.integral.coords_surjective (Pi.single j 1)
  have eq := F.coords_loop p (arch S.base γ)
    ((Xq).BETZ sC p S.r (S.walk ℤ _ _ ac (.refl _) v))
  have ewalk := S.walk_loop ℤ ac (.refl _) γ v
  rw [Path.Homotopic.Quotient.trans_refl] at ewalk
  rw [tr_BETZ S.toStage (arch_crosses S.toStage γ), ewalk,
    h.coords P, h.coords P, P.coords_mon, hv] at eq
  have s : algebraMap ℤ ℤ_[p] ∘ Pi.single j 1 = Pi.single j 1 := by
    ext k : 1
    by_cases j = k <;> simp [*, eq_comm]
  rw [s] at eq
  change ZHat.proj ⟨p, hp⟩ ((F.rho (arch S.base γ)).val i j) = ((S.P.mon γ).val i j : ℤ_[p])
  simpa [ZHat.proj] using congrFun eq.symm i

theorem label {m : ℕ} [NeZero m] (v : S.hereB ℤ)
    (a : (Xq).Het (ZMod m) S.r)
    (ha : (Xq).EB sC (ZMod m) S.r a =
      (Xq).castB sC S.r ℤ (ZMod m) (S.walk ℤ _ _ ac (.refl _) v)) :
    F.label a = algebraMap ℤ (ZMod m) ∘ P.integral.coords v := by
  apply F.label_eq
  intro p _ k _ d
  refine ⟨(Xq).BETZ sC p S.r (S.walk ℤ _ _ ac (.refl _) v), ?_, ?_⟩
  · apply (ArtinKit.EB (Xq) sC _ S.r).1
    rw [Cell.EB_post, ha, Cell.EB_BETZ, Cell.castB_apply, Cell.castB_apply,
      ← Cell.postS_comp_apply]
    congr 2
    ext; simp
    exact map_one (ZMod.castHom d (ZMod (p^k)))
  · rw [h.coords P]
    funext i
    simp

theorem seed (m : ℕ) [NeZero m] (v : S.hereB ℤ) :
    ∃ a : (Xq).Het (ZMod m) S.r,
      F.label a = algebraMap ℤ (ZMod m) ∘ P.integral.coords v ∧
      ∀ (z : S.base.plane) (γ : πpath S.base.anchor z),
        (S.atPt (z : ℂ)).EB (Sp.pt (.id ℂ)) (ZMod m) S.r
            ((F.ready m).trHet (leg S.toStage ptQ) (leg S.toStage (cx S.base z))
              (walk S.base γ) a) =
          (S.atPt (z : ℂ)).castB _ _ ℤ (ZMod m) (S.walk ℤ (.id ℂ) z rfl γ v) := by
  obtain ⟨a,ha⟩ := (ArtinKit.EB (Xq) sC m S.r).2
    ((Xq).castB _ _ ℤ (ZMod m) (S.walk ℤ _ _ ac (.refl _) v))
  refine ⟨a, h.label P v a ha, fun z γ => ?_⟩
  rw [cast_walk S.toStage (y := ptQ)] at ha
  rw [cast_walk S.toStage (y := cx S.base z)]
  exact EB_walk S.toStage (F.ready m) γ _ _ ha

end Agree
end MeasureET
end OAI.NumberTheory.Transcendence
