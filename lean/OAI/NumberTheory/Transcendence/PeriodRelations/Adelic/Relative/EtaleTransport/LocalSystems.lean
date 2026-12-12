module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport.Density
public import OAI.NumberTheory.Transcendence.Deep.Lisse.ArchPath
import OAI.NumberTheory.Transcendence.Deep.Lisse.Near
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# A criterion for a sheaf to be lisse with given walk action

On a smooth K-scheme (countable K admitting complex embedding), let an étale sheaf be given with

* finite stalks at complex points,
* a candidate Betti path transport,
* enough **parallel** sections on étale charts — i.e., sections whose
  analytic-continuation readings are parallel.

Then the sheaf is lisse, with the prescribed path transport.

Idea: pick finitely many sections enumerating a stalk; upgrade to a frame.
The argument is like Deep/Lisse/CellEtLisse for generization-bijectivity;
instead we can walk to generic points of a chart.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport

open AlgebraicGeometry CategoryTheory
open Arch Curves Function Topology Filter TopologicalSpace Site

variable {S : Scheme.{0}}

lemma centers_eq (x : S.pt ℂ) : (toGeomPt x).center = x.support :=
  congrArg x.hom (Subsingleton.elim (α := Sp ℂ) _ _)

variable {K : Type} [Field K] [Countable K] [Nonempty (K →+* ℂ)]

-- As Groups/MatrixModels/Test
open Cardinal in
lemma centers (f : S ⟶ Sp K) [LocallyOfFiniteType f] (x : S) :
    ∃ y : S.pt ℂ, (toGeomPt y).center = x := by
  let := (Classical.ofNonempty (α := K →+* ℂ)).toAlgebra
  let := (f.pt (S.ptRes x)).toRingHom.toAlgebra
  have h := f.height_lt_top x
  rw [f.height_eq_trdeg] at h
  have t : Algebra.trdeg K (S.residueField x) < ℵ₀ := toENat_ne_top.mp h.ne
  have c : ℵ₀ ≤ Algebra.trdeg K ℂ := by
    have : Uncountable ℂ := Complex.ofReal_injective.uncountable
    obtain ⟨_,h⟩ := exists_isTranscendenceBasis K ℂ
    rw [← h.cardinalMk_eq_trdeg,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ h
        (by simp) aleph0_lt_mk]
    exact aleph0_lt_mk.le
  obtain ⟨g⟩ := Fields.algHom_trdeg (lift_le.mpr (t.le.trans c))
  refine ⟨(S.ptRes x).map g.toRingHom, ?_⟩
  rw [centers_eq]
  exact (Scheme.pt.support_map ..).trans (Scheme.pt.support_ptRes _)

omit [Countable K] [Nonempty (K →+* ℂ)] in
lemma refinePt (f : S ⟶ Sp K) [Smooth f]
    (U : S.EtChart) {x : S.GeomPt} (t : x.Lift U.hom) :
    ∃ (V : S.EtChart) (_ : IsAffine V.left) (_ : IrreducibleSpace V.left)
      (l : x.Lift V.hom) (g : V ⟶ U), (EtSite S).map g x l = t := by
  induction x,t using OverPoint.Lift.induction with | taut y =>
  let O : U.left.Opens := ⟨irreducibleComponent y.center,
    ((U.hom ≫ f).isClopen_component_of_smooth
      (irreducibleComponent_mem_irreducibleComponents y.center)).isOpen⟩
  obtain ⟨B,ha,hb,sub⟩ := exists_isAffineOpen_mem_and_subset
    (show y.center ∈ O from mem_irreducibleComponent)
  have hir : IsIrreducible (B : Set U.left) :=
    ⟨⟨_,hb⟩, (show IsIrreducible (O : Set U.left) from isIrreducible_irreducibleComponent).2.open_subset
      B.isOpen sub⟩
  obtain ⟨t⟩ := (y.nonempty_lift_iff B.ι).mpr ⟨⟨_,hb⟩,rfl⟩
  have he : MorphismProperty.IsMultiplicative @Etale.{0} :=
    HasRingHomProperty.isMultiplicative RingHom.Etale.stableUnderComposition
      RingHom.Etale.containsIdentities
  have : MorphismProperty.IsStableUnderComposition @Etale.{0} := he.toIsStableUnderComposition
  refine ⟨U.join (Scheme.EtChart.of B.ι), ha, isIrreducible_iff_irreducibleSpace.mp hir,
    ⟨t.hom, ?_⟩, U.joinHom (Scheme.EtChart.of B.ι), OverPoint.Lift.ext t.fac⟩
  exact (Category.assoc ..).symm.trans (congrArg (· ≫ _) t.fac)

lemma propagate (f : S ⟶ Sp K) [Smooth f] [IsSeparated f] [IrreducibleSpace S]
    (P : S.GeomPt → Prop)
    (cent : ∀ x y, x.center = y.center → (P x ↔ P y))
    (walk : ∀ x y : S.pt ℂ, Joined x y → (P (toGeomPt x) ↔ P (toGeomPt y)))
    (x y : S.GeomPt) : P x ↔ P y := by
  obtain ⟨g,hg⟩ := centers f (genericPoint S)
  have h (z : S.GeomPt) : P z ↔ P (toGeomPt g) := by
    obtain ⟨t,ht⟩ := centers f z.center
    obtain ⟨s,j,e⟩ := joinedGeneric f (s := f.pt t) ⟨t,rfl⟩
    exact (cent _ _ ht.symm).trans
      ((walk t s (j.map continuous_subtype_val)).trans
        (cent _ _ ((centers_eq _).trans (e.trans hg.symm))))
  exact (h x).trans (h y).symm

variable {G : (EtSite S).pt → Type*} {a : Sheets G}
variable (tr : ∀ {x y : S.pt ℂ}, πpath x y → G (toGeomPt x) ≃ G (toGeomPt y))

/-- Parallel: along an analytic path on the chart,
this family moves by `tr`. We allow factoring through `T`
to reduce endpoint casts. -/
def Parallel {U : S.EtChart} (s : (EtSite S).Fam G U) : Prop :=
  ∀ {T : Type} [TopologicalSpace T] (e : C(T, S.pt ℂ))
    (l : ∀ t, (toGeomPt (e t)).Lift U.hom),
    Continuous (fun t => (⟨(l t).hom⟩ : U.left.pt ℂ)) →
    ∀ x y (p : πpath x y), tr (p.map e) (s _ (l x)) = s _ (l y)

structure Tracks (a : Sheets G) : Prop where
  trans {x y z} (p : πpath x y) (q : πpath y z) :
    tr (p.trans q) = (tr p).trans (tr q)
  fin (x : S.pt ℂ) : Finite (G (toGeomPt x))
  through {x} (v : G x) :
    ∃ (U : S.EtChart) (l : x.Lift U.hom) (s : (EtSite S).Fam G U),
      a.Good s ∧ Parallel tr s ∧ s x l = v

variable {tr}

lemma Parallel.res {U V : S.EtChart} {s : (EtSite S).Fam G U} (hs : Parallel tr s)
    (g : V ⟶ U) :
    Parallel tr (fun x l => s x ((EtSite S).map g x l)) :=
  fun e _ hl => hs e _ (g.left.continuous_pt.comp hl)

lemma frame_iff (f : S ⟶ Sp K) [Smooth f]
    (U : S.EtChart) [IsAffine U.left] [IrreducibleSpace U.left]
    {ι : Type*} (s : ι → (EtSite S).Fam G U)
    (hs : ∀ i, a.Good (s i)) (hp : ∀ i, Parallel tr (s i))
    {x y : S.GeomPt} (t : x.Lift U.hom) (u : y.Lift U.hom) :
    Bijective (fun i => s i x t) ↔ Bijective (fun i => s i y u) := by
  induction x,t using OverPoint.Lift.induction with | taut x =>
  induction y,u using OverPoint.Lift.induction with | taut y =>
  apply propagate (U.hom ≫ f) (fun z => Bijective (fun i => s i _ (z.taut U.hom))) _ _ x y
  · intro z w e
    obtain ⟨g⟩ := (Gen.nonempty_et z w).mpr (by rw [e])
    let k := g.push (EtSite.map U.hom)
    have bij : Bijective (k.act a) :=
      (((g.isIso_iff_center).mpr e).push _).act_bijective _
    have ht : k.on (z.taut U.hom) = w.taut U.hom := g.act_global (OverSite.taut_global U)
    refine (bij.of_comp_iff' _).symm.trans (iff_of_eq (congrArg Bijective (funext fun i => ?_)))
    exact (k.act_good (hs i) _).trans (congrArg _ ht)
  · rintro z w ⟨p⟩
    let e : C(U.left.pt ℂ, S.pt ℂ) := ⟨_,U.hom.continuous_pt⟩
    let q : πpath z w := .mk p
    refine ((tr (q.map e)).bijective.of_comp_iff' _).symm.trans
      (iff_of_eq (congrArg Bijective (funext fun i =>
        hp i e (fun v => (toGeomPt v).taut U.hom) continuous_id z w q)))

namespace Tracks

variable (h : Tracks tr a) (f : S ⟶ Sp K) [Smooth f]
include h f

lemma finite (x : S.GeomPt) : Finite (G x) := by
  obtain ⟨y,e⟩ := centers f x.center
  obtain ⟨g⟩ := (Gen.nonempty_et (toGeomPt y) x).mpr (by rw [e])
  have := h.fin y
  exact Finite.of_surjective _ (((g.isIso_iff_center).mpr e).act_bijective a).surjective

lemma frame (x : S.GeomPt) :
    ∃ (V : S.EtChart) (_ : x.Lift V.hom) (b : a.Frame V (G x)),
      ∀ i, Parallel tr (fun y l => b y l i) := by
  have := h.finite f x
  choose W t s hs hp he using h.through (x := x)
  obtain ⟨U,l,g,hg⟩ := (EtSite S).refine_family t
  obtain ⟨V,_,_,u,k,rfl⟩ := refinePt f U l
  let r : G x → (EtSite S).Fam G V := fun i y v => s i y ((EtSite S).map (k ≫ g i) y v)
  have hr i : a.Good (r i) := (hs i).res _
  have pr i : Parallel tr (r i) := Parallel.res (hp i) _
  have ru : (fun i => r i x u) = id := by
    funext i
    unfold r
    rw [Site.map_comp, hg, he]
    rfl
  have bij y (v : y.Lift V.hom) : Bijective (fun i => r i y v) :=
    (frame_iff f V r hr pr u v).mp (by rw [ru]; exact bijective_id)
  exact ⟨V,u,⟨fun y v => .ofBijective _ (bij y v),hr⟩,pr⟩

lemma lisse : a.Lisse := by
  refine ⟨?_,h.finite f⟩
  intro x
  obtain ⟨V,t,b,_⟩ := h.frame f x
  exact ⟨V,t,b,b.good⟩

variable [EtaleAnFacts]

lemma walk (x y : S.pt ℂ) (p : πpath x y) :
    (Arch.path (.id _) p).tr (h.lisse f) = tr p := by
  induction x,y,p using path_induction with
  | trans x y z p q h₁ h₂ => rw [path_trans, FPath.tr_trans, h₁, h₂, h.trans]; rfl
  | loc x =>
    let id : C(S.pt ℂ, S.pt ℂ) := .id _
    obtain ⟨U,t,b,hb⟩ := h.frame f (toGeomPt x)
    obtain ⟨V,hx,l,hl,_⟩ := ((via id).over U).exists_good (p := x) t
    refine ⟨V,V.isOpen.mem_nhds hx.down,fun y z p m => ?_⟩
    let j : C(V,S.pt ℂ) := ⟨_, continuous_subtype_val⟩
    have inV v := m (Set.mem_range_self v)
    let Y : V := ⟨y,p.source ▸ inV 0⟩
    let Z : V := ⟨z,p.target ▸ inV 1⟩
    let q : πpath Y Z := .mk
      ⟨⟨_,p.continuous.subtype_mk inV⟩, Subtype.ext p.source, Subtype.ext p.target⟩
    rw [path_tr]
    refine Equiv.ext ((b _ (l y ⟨Y.prop⟩)).surjective.forall.mpr fun i => ?_)
    exact (((h.lisse f).pull (via id)).isLocal.tr_good
      ((via id).pull_good hl (b.good i)) p inV ⟨Y.prop⟩ ⟨Z.prop⟩).trans
        (hb i j (fun v => l _ ⟨v.prop⟩) (via_good.mp hl) Y Z q).symm

end Tracks

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport
