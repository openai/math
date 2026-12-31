module

public import OAI.NumberTheory.Langlands.FRep.CliffordInd
public import OAI.NumberTheory.Langlands.FRep.OpenKer
import Mathlib.Topology.Algebra.ClopenNhdofOne
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import OAI.NumberTheory.Langlands.FRep.CliffordMultiplicity
import OAI.NumberTheory.Langlands.FRep.FRepInductionBasic

/-!
# A type and its extensions

Stabilize a Clifford type by taking the span of a normal subgroup's
action as small as possible. Treat extension of that type to its
stabilizer as given (after refining the finite quotient); see separately
for the projective obstruction and its killing. Here show the
multiplicity properties resulting from the extension: in the profinite setting
we get a multiplicity-space representation through a finite quotient,
and induction of twists by open-kernel characters is simple
with multiplicity-free deep restriction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Constituent
open scoped _root_.OAI.GroupTheory.Langlands

open FRep

variable {k G : Type} [Field k] [Group G]

/-! ### Stabilization lemma for restriction -/

open scoped MonoidAlgebra

section
variable {H : Type} [Group H]

/-- If when restricting from G to H we don't lose anything in the image
algebra on V, then embedded simple constituents stay simple and inequivalent. -/
private theorem full_of_span [IsAlgClosed k] (V : FRep k G)
    (f : H →* G)
    (h : Submodule.span k (Set.range V.ρ) ≤
      Submodule.span k (Set.range (V.comp f).ρ)) :
    ∀ S : FRep k G, S.Embeds V →
      (S.Simple → (S.comp f).Simple) ∧
      ∀ R : FRep k G, R.Embeds V → ((R.comp f).Iso (S.comp f) ↔ R.Iso S) := by
  have le : Submodule.span k (Set.range (V.comp f).ρ) ≤
      LinearMap.range (V.comp f).ρ.asAlgebraHom.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact ⟨_, Representation.asAlgebraHom_of _ g⟩
  have op (g : G) :
      ∃ a : k[H], ∀ S : FRep k G, S.Embeds V → S.ρ g = (S.comp f).ρ.asAlgebraHom a := by
    obtain ⟨a, ha⟩ := le (h (Submodule.subset_span (Set.mem_range_self g)))
    change (V.comp f).ρ.asAlgebraHom a = _ at ha
    refine ⟨a, ?_⟩
    rintro S ⟨i, hi⟩
    ext x
    apply hi
    calc
      _ = V.ρ g (i x) := i.comm g x
      _ = _ := by rw [← ha]; exact ((i.restrict f).comm_alg a x).symm
  intro S hs
  constructor
  · intro hS
    apply simple_of_span_range
    · exact hS.dim_pos
    apply top_unique
    rw [← hS.span_range, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    obtain ⟨a, ha⟩ := op g
    rw [ha S hs]
    exact (S.comp f).alg_mem_span a
  · intro R hr
    apply iso_comp_iff_of_full
    intro t
    refine ⟨Hom.mk' _ _ t.toLinearMap ?_, rfl⟩
    intro g x
    obtain ⟨a, ha⟩ := op g
    rw [ha R hr, ha S hs]
    exact t.comm_alg a x

end

section Stabilize

variable [TopologicalSpace G]

/-- A stationary type: on all smaller normal open subgroups it's still
simple, with the same inertia group (i.e., stabilizer of the type). -/
def Stationary {N : Subgroup G} [N.Normal] (i : Irr k N) : Prop :=
  ∀ (M : Subgroup G) [M.Normal] (h : M ≤ N), IsOpen (M : Set G) →
    ∃ j : Irr k M, (i.out.comp (Subgroup.inclusion h)).Iso j.out ∧ i.inertia = j.inertia

variable [IsTopologicalGroup G] {X : FRep k G}

private theorem stabilizeSpan (X : FRep k G) :
    ∃ (N : Subgroup G) (_ : N.Normal), IsOpen (N : Set G) ∧ X.ρ.ker ≤ N ∧
      ∀ (M : Subgroup G), M.Normal → M ≤ N → IsOpen (M : Set G) →
        Submodule.span k (Set.range (X.comp N.subtype).ρ) ≤
        Submodule.span k (Set.range (X.comp M.subtype).ρ) := by
  let sub (N : Subgroup G) := Submodule.span k (Set.range (X.comp N.subtype).ρ)
  let s : Set (Submodule k (Module.End k X)) :=
    {u | ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ sub N = u}
  have hs : s.Nonempty := ⟨_, ⊤, inferInstance, isOpen_univ, rfl⟩
  let : WellFoundedLT (Submodule k (Module.End k X)) :=
    (measure (fun U : Submodule k (Module.End k X) => Module.finrank k U)).wf.mono
      fun _ _ h => Submodule.finrank_lt_finrank_of_lt h
  obtain ⟨K, kn, ko, hk⟩ := wellFounded_lt.min_mem s hs
  let N := K ⊔ X.ρ.ker
  refine ⟨N, inferInstance, Subgroup.isOpen_mono le_sup_left ko, le_sup_right, ?_⟩
  have hn : sub N ≤ sub K := by
    apply Submodule.span_mono
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    change X.ρ b = 1 at hb
    exact ⟨⟨a, ha⟩, show X.ρ a = X.ρ (a * b) by rw [map_mul, hb, mul_one]⟩
  intro M mn l mo
  have hm : sub M ≤ sub N := Submodule.span_mono (by
    rintro _ ⟨g, rfl⟩; exact ⟨Subgroup.inclusion l g, rfl⟩)
  refine hn.trans ?_
  by_contra h
  have : sub M < sub K := lt_of_le_not_ge (hm.trans hn) h
  rw [hk] at this
  exact wellFounded_lt.not_lt_min s ⟨M, mn, mo, rfl⟩ this

theorem stationary_type [IsAlgClosed k] (hx : X.Simple) :
    ∃ (N : Subgroup G) (_ : N.Normal) (i : Irr k N),
      IsOpen (N : Set G) ∧ X.ρ.ker ≤ N ∧ i ∈ (X.comp N.subtype).factors ∧ Stationary i := by
  obtain ⟨N, n, no, kn, span⟩ := stabilizeSpan X
  let V := X.comp N.subtype
  obtain ⟨S, hs⟩ := V.exists_simple_sub hx.dim_pos
  let i := (V.sub S).irr hs
  have e : i.out.Iso (V.sub S) := (V.sub S).out_cl
  have hi : i.out.Embeds V := e.embeds.trans (V.embeds_sub S)
  refine ⟨N, n, i, no, kn, ((hx.semisimple_normal N).mem_factors_iff i).mpr hi, ?_⟩
  intro M mn l mo
  let f := Subgroup.inclusion l
  obtain ⟨sim, full⟩ := full_of_span V f (span M mn l mo) i.out hi
  let j := (i.out.comp f).irr (sim i.simple_out)
  have ej : (i.out.comp f).Iso j.out := (i.out.comp f).out_cl.symm
  refine ⟨j, ej, ?_⟩
  ext g
  have h : (i.out.conjugate g).Embeds V :=
    (hi.comp _).trans (X.conjugate_res N g).embeds
  rw [i.mem_inertia, i.smul_eq_iff, j.mem_inertia, j.smul_eq_iff, ← full _ h]
  have eg : ((i.out.conjugate g).comp f).Iso (j.out.conjugate g) := ej.conjugate g
  exact ⟨fun e => eg.symm.trans (e.trans ej), fun e => eg.trans (e.trans ej.symm)⟩

end Stabilize

/-! ### After extending the type -/

variable {N M : Subgroup G} [N.Normal] {i : Irr k N}

/-- Extends a stationary type after shrinking the normal subgroup. -/
structure Extends [TopologicalSpace G] (l : M ≤ N) (T : FRep k i.inertia) : Prop where
  stable : Stationary i
  isOpen : IsOpen (M : Set G)
  agreement : (T.comp (Subgroup.inclusion (l.trans i.le_inertia))).Iso
    (i.out.comp (Subgroup.inclusion l))

variable [IsAlgClosed k]

theorem Extends.split [TopologicalSpace G] [M.Normal] [i.inertia.FiniteIndex]
    {l : M ≤ N} {T : FRep k i.inertia} (h : Extends l T)
    {X : FRep k G} (hx : X.Simple) (occ : i ∈ (X.comp N.subtype).factors) :
    T.Simple ∧ ∃ W : FRep k i.inertia, M.subgroupOf i.inertia ≤ W.ρ.ker ∧
      X.Iso ((T.tensor W).ind i.inertia.subtype) := by
  let U := M.subgroupOf i.inertia
  let Y := X.clifford i
  let e := Subgroup.subgroupOfEquivOfLe (l.trans i.le_inertia)
  obtain ⟨j, ij, -⟩ := h.stable M l h.isOpen
  have t : (T.comp U.subtype).Simple :=
    ((h.agreement.trans ij).simple.mpr j.simple_out).comp_of_surjective
      (f := e.toMonoidHom) e.surjective
  have into : (T.comp U.subtype).Embeds (Y.comp U.subtype) := by
    have b := (X.clifford_isotypic i).embeds (show 0 < Y.dim from hx.dim_clifford_pos occ)
    exact (h.agreement.embeds.trans (b.comp (Subgroup.inclusion l))).comp e.toMonoidHom

  let W := (T.normalHom Y U).comp (QuotientGroup.mk' U)
  have step : (T.tensor W).Iso Y :=
    (T.tensor_comm _).trans ((hx.clifford occ).tensor_normalHom t into)
  exact ⟨simple_of_comp t, W, fun g hg => ρ_comp_mk_mem U _ g hg,
    ((step.ind _).trans (hx.ind_clifford occ)).symm⟩

private theorem simple_and_unique {H : Subgroup G} [H.FiniteIndex]
    (h : N ≤ H) (eqn : H = i.inertia) {D : FRep k H}
    (e : (D.comp (Subgroup.inclusion h)).Iso i.out) :
    (D.ind H.subtype).Simple ∧
      ∀ S : FRep k N, S.Simple → S.homDim ((D.ind H.subtype).comp N.subtype) ≤ 1 := by
  classical
  subst H
  have d : D.Simple := simple_of_comp (e.simple.mpr i.simple_out)
  have m : i ∈ (D.comp (Subgroup.inclusion h)).factors := by simp [e.factors]
  let Z := D.ind i.inertia.subtype
  have z : Z.Simple := d.ind_inertia m
  refine ⟨z, ?_⟩
  let V := Z.comp N.subtype
  have v : V.Semisimple := z.semisimple_normal N
  have one : V.factors.count i = 1 := by
    have block := ((d.clifford_ind m).comp (Subgroup.inclusion h)).trans e
    rw [clifford_res] at block
    rw [v.count_eq_homDim, ← homDim_component]
    exact ((Iso.refl _).homDim block).trans i.simple_out.homDim_self
  have found : i ∈ V.factors := Multiset.count_pos.mp (by rw [one]; decide)
  intro S s
  let j := S.irr s
  have e' : j.out.Iso S := S.out_cl
  change S.homDim V ≤ 1
  rw [← e'.homDim (.refl V), ← v.count_eq_homDim]
  by_cases hj : j ∈ V.factors
  · obtain ⟨g, eq⟩ := z.conjugate_of_mem_factors found hj
    rw [← eq]; exact le_of_eq ((Z.count_factors_res_smul i g).trans one)
  · simp [Multiset.count_eq_zero.mpr hj]

omit [IsAlgClosed k] in
private theorem iso_unit {Y : FRep k G} (d : Y.dim = 1) (t : ∀ g, Y.ρ g = 1) : Y.Iso 1 := by
  have eq : Y.dim = (1 : FRep k G).dim := by rw [d, dim_one]
  exact ⟨FRep.Equiv.mkOf _ _ (LinearEquiv.ofFinrankEq _ _ eq) fun g x => by rw [t]; rfl⟩

/-- Induction of an open-kernel character twist is simple with deep
multiplicity one (and likewise for any isomorphic representation). -/
theorem Extends.solo [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [i.inertia.FiniteIndex]
    {l : M ≤ N} {T : FRep k i.inertia} (h : Extends l T)
    {Y : FRep k i.inertia} (d : Y.dim = 1) (o : Y.OpenKer)
    {Z : FRep k G} (e : Z.Iso ((T.tensor Y).ind i.inertia.subtype)) :
    Z.Simple ∧ ∃ P : Subgroup G, IsOpen (P : Set G) ∧
      ∀ L : Subgroup G, L ≤ P → IsOpen (L : Set G) → L.Normal →
        ∀ S : FRep k L, S.Simple → S.homDim (Z.comp L.subtype) ≤ 1 := by
  obtain ⟨V, v, eq⟩ := o
  have ker (g : i.inertia) : (g : G) ∈ V ↔ Y.ρ g = 1 := Set.ext_iff.mp eq g
  obtain ⟨P, p⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (h.isOpen.inter v) ⟨M.one_mem, (ker 1).mpr (map_one _)⟩

  have step (L : Subgroup G) (le : L ≤ P.toSubgroup) (op : IsOpen (L : Set G)) (n : L.Normal) :
      Z.Simple ∧ ∀ S : FRep k L, S.Simple → S.homDim (Z.comp L.subtype) ≤ 1 := by
    have lm : L ≤ M := fun _ g => (p (le g)).1
    have lh := (lm.trans l).trans i.le_inertia
    let f := Subgroup.inclusion lh
    obtain ⟨j, ij, same⟩ := h.stable L (lm.trans l) op
    have y : (Y.comp f).Iso 1 :=
      iso_unit d fun g => (ker (f g)).mp (p (le g.prop)).2
    have strip : ((T.tensor Y).comp f).Iso (T.comp f) :=
      ((Iso.refl (T.comp f)).tensor y).trans (tensor_one _)
    have tj : (T.comp f).Iso j.out :=
      (h.agreement.comp (Subgroup.inclusion lm)).trans ij
    obtain ⟨s, one⟩ := simple_and_unique lh same (strip.trans tj)
    exact ⟨e.simple.mpr s, fun S hs => le_trans
      (le_of_eq ((Iso.refl _).homDim (e.comp _))) (one S hs)⟩
  exact ⟨(step _ le_rfl P.isOpen inferInstance).1, _, P.isOpen,
    fun L le op n => (step L le op n).2⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Constituent
