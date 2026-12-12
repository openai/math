module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellEt
public import OAI.NumberTheory.Transcendence.Deep.Lisse.Basic
public import OAI.NumberTheory.Transcendence.Deep.Et.Gen
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.SmoothSpec
public import Mathlib.AlgebraicGeometry.Noetherian
import OAI.NumberTheory.Transcendence.Deep.Et.EtGen
import OAI.NumberTheory.Transcendence.Deep.PBC.AIC
import OAI.NumberTheory.Transcendence.Deep.Lisse.Near
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Smooth proper families give finite local systems

If every component is proper smooth, and coefficients are `ZMod n` with
`n` invertible on the base, then:

* every generization map is bijective. Besides proper base change we
  use `SmoothGeneric`, comparison over a valuation ring in the smooth case.
* On a locally Noetherian base, finiteness at one point of each connected
  component therefore suffices for the relative sheaf to be a finite local system.

The lisse criterion is given for arbitrary sheaves with bijective
generization maps.
-/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

namespace EtSite

open TopologicalSpace Site

private theorem closed_specializations
    {X : Type*} [TopologicalSpace X] [QuasiSober X] [NoetherianSpace X]
    (P : X → Prop) (h : ∀ x y, x ⤳ y → (P x ↔ P y)) :
    IsClosed {x | P x} := by
  obtain ⟨S, fin, cl, irr, hS⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (α := X) isClosed_univ
  have : {x | P x} = ⋃ t ∈ {t ∈ S | ∀ x ∈ t, P x}, t := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_iUnion, exists_prop]
    refine ⟨fun hx => ?_, by rintro ⟨_, ⟨-, ht⟩, h⟩; exact ht _ h⟩
    obtain ⟨t, ht, hxt⟩ := (hS.subset (Set.mem_univ x))
    have g := (irr t ht).isGenericPoint_genericPoint (cl t ht)
    exact ⟨t, ⟨ht, fun y hy =>
      (h _ _ (g.specializes hy)).mp ((h _ _ (g.specializes hxt)).mpr hx)⟩, hxt⟩
  rw [this]
  exact (fin.sep _).isClosed_biUnion (fun t ht => cl t ht.1)

variable {X : Scheme.{0}} [IsLocallyNoetherian X]

private theorem open_specializations (P : X → Prop) (h : ∀ x y, x ⤳ y → (P x ↔ P y)) :
    IsOpen {x | P x} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨i, y, rfl⟩ := X.affineCover.exists_eq x
  let f := X.affineCover.f i
  have : AlgebraicGeometry.IsNoetherian (X.affineCover.X i) := ⟨⟩
  have op : IsOpen (f ⁻¹' {x | P x}) := isClosed_compl_iff.mp
    (closed_specializations (fun x => ¬ P (f x))
      (fun _ _ s => not_congr (h _ _ (s.map f.continuous))))
  exact ⟨_, Set.image_preimage_subset _ _, f.isOpenMap _ op, y, hx, rfl⟩

/-- A property of geometric points preserved in both directions along generizations
is given by a clopen. -/
public theorem clopen_of_gen (P : X.GeomPt → Prop)
    (h : ∀ x y, (EtSite X).Gen x y → (P x ↔ P y)) :
    ∃ U : Set X, IsClopen U ∧ ∀ x, x.center ∈ U ↔ P x := by
  choose g e using (OverPoint.center_surjective (X := X))
  have k (x y : X.GeomPt) (s : y.center ⤳ x.center) :=
    h x y ((Gen.nonempty_et ..).mpr s).some
  have w x y (s : x ⤳ y) : P (g x) ↔ P (g y) := (k _ _ (by rwa [e, e])).symm
  exact ⟨{x | P (g x)}, ⟨isOpen_compl_iff.mp
    (open_specializations _ (fun x y s => not_congr (w x y s))), open_specializations _ w⟩,
    fun x => k _ _ (by rw [e])⟩

open Function

variable {A : (EtSite X).pt → Type*} {a : Sheets A}
  (h : ∀ ⦃x y⦄ (g : (EtSite X).Gen x y), Bijective (g.act a))

include h

private theorem locus {I : Type*} (U : X.EtChart) (s : I → (EtSite X).Fam A U)
    (hs : ∀ i, a.Good (s i)) :
    ∃ V : Set U.left, IsClopen V ∧ ∀ (x : X.GeomPt) (t : x.Lift U.hom),
      t.up.center ∈ V ↔ Bijective (fun i => s i x t) := by
  have := LocallyOfFiniteType.isLocallyNoetherian U.hom
  obtain ⟨V, hV, e⟩ := clopen_of_gen (X := U.left)
    (fun x => Bijective (fun i => s i (x.push U.hom) (x.taut U.hom))) (by
      intro x y g
      let k : (EtSite X).Gen (x.push U.hom) (y.push U.hom) := g.push (EtSite.map U.hom)
      rw [← (h k).of_comp_iff']
      have ht : k.on (x.taut U.hom) = y.taut U.hom := g.act_global (OverSite.taut_global U)
      have : k.act a ∘ (fun i => s i _ (x.taut U.hom)) = (fun i => s i _ (y.taut U.hom)) :=
        funext fun i => by rw [comp_apply, k.act_good (hs i), ht]
      rw [this])
  refine ⟨V, hV, fun x t => ?_⟩
  induction x, t using OverPoint.Lift.induction with
  | taut y => exact e y

omit h [IsLocallyNoetherian X] in
private theorem center_map (U W : X.EtChart) (g : W ⟶ U) (y : X.GeomPt)
    (v : y.Lift W.hom) :
    ((EtSite X).map g y v).up.center = g.left v.up.center := by
  rw [← OverPoint.center_push]; rfl

attribute [local irreducible] OverPoint.Lift.res

set_option backward.isDefEq.respectTransparency.types false in
/-- If one stalk is finite, there is a local frame there. -/
public theorem frame_of_gen (x : X.GeomPt) (fx : Finite (A x)) :
    ∃ (W : X.EtChart) (_ : x.Lift W.hom), Nonempty (a.Frame W (A x)) := by
  choose Z t r hr e using fun i : A x => a.exists_good i
  obtain ⟨U, u, f, hf⟩ := (EtSite X).refine_family t
  let s : A x → (EtSite X).Fam A U :=
    fun i y v => r i y ((EtSite X).map (f i) y v)
  have hs i : a.Good (s i) := (hr i).res _
  obtain ⟨V, hV, l⟩ := locus h U s hs
  have us : (fun i => s i x u) = id :=
    funext fun i => (congrArg (r i x) (hf i)).trans (e i)
  have mem : u.up.center ∈ V := (l x u).mpr (us.symm ▸ bijective_id)
  let O : U.left.Opens := ⟨V, hV.isOpen⟩
  obtain ⟨W, g, ⟨p, hp⟩, hW⟩ :
      ∃ (W : X.EtChart) (g : W ⟶ U), u.up.center ∈ Set.range g.left ∧ ∀ q, g.left q ∈ V :=
    ⟨_, U.joinHom (Scheme.EtChart.of O.ι), ⟨⟨_, mem⟩, rfl⟩, fun q => q.2⟩
  obtain ⟨w⟩ := (x.nonempty_lift_iff W.hom).mpr
    ⟨p, by rw [← g.w, Scheme.Hom.comp_apply, hp]; exact u.apply_center_up⟩
  have bij y (v : y.Lift W.hom) : Bijective (fun i => s i y ((EtSite X).map g y v)) :=
    (l y ((EtSite X).map g y v)).mp (by rw [center_map]; exact hW _)
  exact ⟨W, w, ⟨⟨fun y v => Equiv.ofBijective _ (bij y v), fun i => (hs i).res g⟩⟩⟩

/-- Lisse criterion over a locally Noetherian scheme.
For the finiteness test, it suffices that in each nonempty clopen
some stalk is finite. -/
public theorem lisse_of_gen
    (fin : ∀ U : Set X, IsClopen U → U.Nonempty → ∃ x : X.GeomPt, x.center ∈ U ∧ Finite (A x)) :
    a.Lisse := by
  obtain ⟨V, hV, k⟩ := clopen_of_gen (fun x => Finite (A x))
    (fun x y g => (Equiv.ofBijective _ (h g)).finite_iff)
  have f (x : X.GeomPt) : Finite (A x) := by
    refine (k x).mp ?_
    by_contra e
    obtain ⟨y, ny, fy⟩ := fin _ hV.compl ⟨_, e⟩
    exact ny ((k y).mpr fy)
  refine ⟨.of_frames fun x => ?_, f⟩
  obtain ⟨W, w, e⟩ := frame_of_gen h x (f x)
  exact ⟨W, w, _, e⟩

end EtSite

namespace Cell

open Deep Site Function

attribute [local irreducible] Et.pull Et.post CxSh.sectionCx CxSh.god

variable [SmoothGeneric] [EtCellPBC.{0}]

omit [SmoothGeneric] [EtCellPBC.{0}] in
private theorem valuation_strict {K : Type} [Field K] [IsAlgClosed K] (V : ValuationSubring K) :
    StrictHenselian V := by
  -- As in Deep.Primitive.ValEt, here with fewer imports.
  have h : IsAIC V := IsAIC.of_isIntegrallyClosedIn
    ((IsAIC.iff_isAlgClosed K).mpr inferInstance)
  have := h.henselianLocalRing
  exact ⟨by have := h.residueField; infer_instance⟩

omit [EtCellPBC.{0}] in
public theorem Along.IsCart.generic
    {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    {A : Cell (SFT (Sp R))} {B : Cell (SFT (Sp K))}
    {f : Along B A (Sp.map (algebraMap R K))} (hf : f.IsCart)
    (h : ∀ j, Smooth (A.X j).π) (n : ℕ) (hn : IsUnit (n : R)) :
    (f.pullCet (ZMod n)).Qiso := by
  refine (hf.qiso_pull_iff (Et.bc _ _)).mpr (A.qiso_cohNat fun j => ?_)
  have := h j
  have r := SmoothGeneric.qiso ((A.X j).cart (Sp.map (algebraMap R K))).pb hn
  exact r

/-- Comparison from strictly local base to any geometric fiber,
not necessarily closed, in the proper smooth case. -/
public theorem Along.IsCart.smoothFiber
    {R : Type} [CommRing R] [StrictHenselian R]
    {K : Type} [Field K] [IsAlgClosed K] {u : Sp K ⟶ Sp R}
    {A : Cell (SFT (Sp R))} {B : Cell (SFT (Sp K))}
    {f : Along B A u} (hf : f.IsCart) (hp : ∀ j, IsProper (A.X j).π)
    (h : ∀ j, Smooth (A.X j).π) (n : ℕ) [NeZero n] (hn : IsUnit (n : R)) :
    (f.pullCet (ZMod n)).Qiso := by
  obtain ⟨V, e, he⟩ := IsLocalRing.exists_factor_valuationRing (Sp.pre u)
  let j : R →+* V := (Sp.pre u).codRestrict _ e
  have : IsLocalHom j := he
  have := valuation_strict V
  have c : Sp.map (algebraMap V K) ≫ Sp.map j = u := by
    rw [← Sp.map_comp]
    exact Sp.map_pre u
  have bc := A.isCart_bc (Sp.map j)
  rw [← bc.lift_comp' f _ c, pullCet_comp']
  refine Cx.Hom.Qiso.comp ((bc.isCart_lift hf _ c).generic (fun k => ?_) n
      (by simpa using hn.map j))
    (EtCellPBC.local_qiso bc hp (M := ZMod n) isOfFinAddOrder_of_finite)
  exact MorphismProperty.of_isPullback ((A.X k).cart (Sp.map j)).pb (h k)

namespace EtProper

variable {S : Scheme.{0}} {A : Cell (SFT S)} {n : ℕ} [NeZero n]
  (hp : A.EtProper (ZMod n)) (hs : ∀ j, Smooth (A.X j).π)
  (hn : IsUnit (n : Γ(S, ⊤)))

include hp hs hn

/-- Smooth + proper + invertible coefficients: all generization maps are bijective. -/
public theorem bijective_gen (i : ℤ) ⦃x y : (EtSite S).pt⦄ (g : (EtSite S).Gen x y) :
    Bijective (g.act (hp.sheets i)) := by
  have bc := A.isCart_bc x.locMap
  have b {z : S.GeomPt} (t : z.Lift x.locMap) : Bijective (bc.germHet (ZMod n) i t) := by
    have n' : IsUnit (n : x.O) := by
      simpa using (hn.map x.locMap.appTop.hom).map Sp.global.symm
    exact (bc.isCart_lift (A.isCart_bc _) t.hom t.fac).smoothFiber (hp.bch _).proper
      (fun j => MorphismProperty.of_isPullback ((A.X j).cart x.locMap).pb (hs j)) n n' i
  suffices g.act (hp.sheets i) ∘ bc.germHet _ i x.locLift =
      ⇑(bc.germHet _ i g.liftLoc) by
    rw [← (b x.locLift).of_comp_iff, this]
    exact b _

  funext c
  obtain ⟨U, t, a, he⟩ := hp.germ_surj (bc.germHet (ZMod n) i x.locLift c)
  rw [Function.comp_apply, ← he, g.act_good (hp.chart_good U a)]
  let k := (A.isCart_bc U.hom).lift (A.bc x.locMap) t.span t.span_fac
  have ca : c = k.pullHet _ _ a := by
    apply (b x.locLift).injective
    exact he.symm.trans ((A.isCart_bc U.hom).germHet_step _ _ bc k
      (by simp [k]) x.locLift t t.locPt_span a).symm
  rw [ca]
  exact ((A.isCart_bc U.hom).germHet_step _ _ bc k (by simp [k]) g.liftLoc (g.on t)
    (g.hom_on t).symm a).symm

variable [IsLocallyNoetherian S]

public theorem lisse (i : ℤ)
    (fin : ∀ U : Set S, IsClopen U → U.Nonempty →
      ∃ x : S.GeomPt, x.center ∈ U ∧ Finite (A.relHet (ZMod n) i x)) :
    (hp.sheets i).Lisse :=
  EtSite.lisse_of_gen (hp.bijective_gen hs hn i) fin

public theorem lisse_of_one [PreconnectedSpace S] (i : ℤ)
    (x : S.GeomPt) (fin : Finite (A.relHet (ZMod n) i x)) :
    (hp.sheets i).Lisse :=
  hp.lisse hs hn i (fun _ hu e => ⟨x, (hu.eq_univ e).symm ▸ Set.mem_univ _, fin⟩)

end EtProper
end Cell
end OAI.NumberTheory.Transcendence
