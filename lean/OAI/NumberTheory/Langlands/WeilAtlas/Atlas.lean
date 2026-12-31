module

public import OAI.NumberTheory.Langlands.WeilAtlas.Formation

import OAI.NumberTheory.Langlands.ClosureHom.RangeEquiv
import Mathlib.FieldTheory.Galois.Infinite

/-!
# An atlas of field subgroups

For a class formation, fix a base field and assemble the Weil group
using a cofinal sequence of Galois levels. Keep that data as a way to
extend the construction to all extensions of the base.
-/

public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.WeilAtlas

open Langlands Topology.Langlands

variable {S : Site} (P : Formation S)

structure Atlas (K : S.Obj) where
  L : ℕ → S.Obj
  f (n) : GArrow K (L n)
  i (n) : GArrow (L n) (L (n+1))
  cut (n) : Cut (f (n+1)) (f n).toArrow (i n)
  basis : (𝓝 1).HasAntitoneBasis (fun n => ((f n).range : Set (AbsGal K)))
  C : WeilTower.Cone (fun n => P.stage (f n)) (fun n => P.step (cut n))

variable {K F G : S.Obj}

private theorem sep {L : ℕ → S.Obj} {f : ∀ n, GArrow K (L n)}
    (hb : (𝓝 1).HasAntitoneBasis (fun n => ((f n).range : Set (AbsGal K))))
    (x) (hx : ∀ n, (f n).q x = 1) : x = 1 := by
  by_contra h
  obtain ⟨n, hn⟩ := hb.mem_iff.mp (compl_singleton_mem_nhds (Ne.symm h))
  exact hn (((f n).one_iff _).mp (hx n)) rfl

theorem exists_atlas (K) : Nonempty (Atlas P K) := by
  have hb : (𝓝 1).HasBasis (fun _ : Σ L, GArrow K L => True)
      (fun l => (l.2.range : Set (AbsGal K))) := by
    refine ⟨fun U => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal ..).mp h
      obtain ⟨L, f, hf⟩ := Arrow.exists_arrow K _ E.fixingSubgroup_isOpen
      have hg : f.base.IsGalois := by
        rw [← f.normal_range_iff f.fin, hf]
        exact (InfiniteGalois.normal_iff_isGalois _).mpr ⟨⟩
      exact ⟨⟨L, ⟨f, hg⟩⟩, trivial, show (f.range : Set _) ⊆ U by rwa [hf]⟩
    · rintro ⟨l, -, hl⟩
      exact mem_of_superset (l.2.op.mem_nhds l.2.range.one_mem) hl
  obtain ⟨l, -, hl⟩ := hb.exists_antitone_subbasis
  choose i d using fun n => (l (n+1)).2.exists_cut (l n).2.toArrow
    (hl.antitone (Nat.le_succ n))
  exact ⟨⟨_, fun n => (l n).2, i, d, hl, Classical.choice
    (WeilTower.exists_cone (fun n => P.stage (l n).2)
      (fun n => P.step (d n)) (sep hl))⟩⟩

variable {P} (T : Atlas P K)

abbrev Atlas.W := T.C.W

abbrev Atlas.gal : T.W →ₜ* AbsGal K := T.C.gal

abbrev Atlas.rel (n) : Relative ((T.f n).q.comp T.gal.toMonoidHom) (P.ρ (T.f n)) :=
  T.C.rel n

theorem Atlas.sep (x) : (∀ n, (T.f n).q x = 1) → x = 1 :=
  WeilAtlas.sep T.basis x

theorem Atlas.eventually_cut (a : Arrow K F) :
    ∀ᶠ n in atTop, ∃ b, Cut (T.f n) a b := by
  obtain ⟨n, hn⟩ := T.basis.mem_iff.mp (a.op.mem_nhds a.range.one_mem)
  exact (eventually_ge_atTop n).mono fun m hm =>
    (T.f m).exists_cut a (fun _ hx => hn (T.basis.antitone hm hx))

/-- A realization of a field subgroup. -/
structure Pin (a : Arrow K F) (D : Type) [Group D] [TopologicalSpace D] where
  gal : D →ₜ* AbsGal F
  incl : D →ₜ* T.W
  emb : IsClosedEmbedding incl
  comm (x) : T.gal (incl x) = a.galMap (gal x)
  lift (w) : T.gal w ∈ a.range → ∃ x, incl x = w

@[expose] def Atlas.root : Pin T (.id K) T.W where
  gal := T.gal
  incl := .id _
  emb := .id
  comm x := by change T.gal x = (ClosureHom.id _).galMap _; simp
  lift _ _ := ⟨_, rfl⟩

variable {T} {a : Arrow K F} {D : Type} [Group D] [TopologicalSpace D] (p : Pin T a D)

theorem Pin.dense : DenseRange p.gal := by
  intro x
  rw [mem_closure_iff]
  intro U hU hx
  have ha : IsOpenEmbedding a.galMap :=
    ⟨(a.galMap.continuous.isClosedEmbedding (a.injective_galMap a.fin)).isEmbedding, a.op⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, w, hw⟩ :=
    mem_closure_iff.mp (T.C.dense (a.galMap x)) _ (ha.isOpenMap _ hU) ⟨_, hx, rfl⟩
  obtain ⟨d, rfl⟩ := p.lift w ⟨_, hw.symm⟩
  exact ⟨y, hy, d, ha.injective ((p.comm d).symm.trans hw)⟩

abbrev Pin.proj (g : GArrow F G) : D →* g.base.Gal :=
  g.q.comp p.gal.toMonoidHom

theorem Pin.onto (g : GArrow F G) : Function.Surjective (p.proj g) := by
  intro s
  let : TopologicalSpace g.base.Gal := ⊥
  have : DiscreteTopology g.base.Gal := ⟨rfl⟩
  have hq := WeilChain.continuous_of_ker g.q (by rw [g.ker]; exact g.op)
  have := g.onto.denseRange.comp p.dense hq s
  rw [closure_discrete] at this
  exact this

abbrev Pin.over (g : Arrow F G) : Subgroup D :=
  g.range.comap p.gal.toMonoidHom

theorem Arrow.gal_comp (a : Arrow K F) (g : Arrow F G) (σ) :
    (g.comp a).galMap σ = a.galMap (g.galMap σ) :=
  ClosureHom.comp_galMap_apply ..

/-- A restriction realized by D'. -/
@[expose] def Pin.extend (g : Arrow F G) {D' : Type} [Group D'] [TopologicalSpace D']
    (j : D' →ₜ* D) (q : D' →ₜ* AbsGal G)
    (hq : ∀ x, p.gal (j x) = g.galMap (q x))
    (hj : IsClosedEmbedding j) (hl : ∀ x, p.gal x ∈ g.range → ∃ y, j y = x) :
    Pin T (g.comp a) D' where
  gal := q
  incl := p.incl.comp j
  emb := p.emb.comp hj
  comm x := (p.comm (j x)).trans (by rw [hq, a.gal_comp])
  lift w hw := by
    obtain ⟨z, hz⟩ := hw
    change (g.comp a).galMap z = _ at hz
    rw [a.gal_comp] at hz
    obtain ⟨x, rfl⟩ := p.lift w ⟨_, hz⟩
    rw [p.comm] at hz
    obtain ⟨y, rfl⟩ := hl x ⟨z, a.injective_galMap a.fin hz⟩
    exact ⟨_, rfl⟩

/-- The standard realization of the field subgroup. -/
def Pin.res (g : Arrow F G) : Pin T (g.comp a) (p.over g) :=
  let j : p.over g →ₜ* D := ⟨(p.over g).subtype, continuous_subtype_val⟩
  let s := (p.gal.comp j).codRestrict (g.openRange g.fin) (fun x => x.prop)
  let e := (g.openRangeEquiv g.fin).symm
  let e' : (g.openRange g.fin) →ₜ* AbsGal G := ⟨e.toMulEquiv.toMonoidHom, e.continuous⟩
  p.extend g j (e'.comp s) (fun x => (g.galMap_openRangeEquiv_symm g.fin (s x)).symm)
    ((g.range.isClosed_of_isOpen g.op).preimage p.gal.continuous).isClosedEmbedding_subtypeVal
    (fun x hx => ⟨⟨x, hx⟩, rfl⟩)

theorem Pin.incl_res (g : Arrow F G) (x) : (p.res g).incl x = p.incl x := by rfl

theorem Pin.gal_res (g : Arrow F G) (x) : g.galMap ((p.res g).gal x) = p.gal x := by
  apply a.injective_galMap a.fin
  rw [← a.gal_comp, ← (p.res g).comm, p.incl_res, p.comm]

end OAI.NumberTheory.Langlands.WeilAtlas
