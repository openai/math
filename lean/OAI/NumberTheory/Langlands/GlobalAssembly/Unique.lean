module

public import OAI.NumberTheory.Langlands.GlobalAssembly.BookComparison
public import OAI.NumberTheory.Langlands.GlobalAssembly.Morph

/-!
# Uniqueness of the Tate Weil group
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open GroupTheory.Langlands Langlands

open Langlands.CFT Langlands.WeilAtlas

variable {F E : GObj} {K L : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Group L] [TopologicalSpace L] [GalCompact L] {X : ClassFamily K} {Y : ClassFamily L}

theorem gen_order (b : GArrow E F) {s : b.base.Gal} (g : Generates s) :
    orderOf s = b.base.degree := by
  have e : Subgroup.zpowers s = ⊤ := top_unique (by
    intro x _
    obtain ⟨n,rfl⟩ := g x
    exact Subgroup.npow_mem_zpowers _ _)
  rw [← Nat.card_zpowers,e,Subgroup.card_top,b.card]

theorem through_ab (b : GArrow E F) {s : b.base.Gal} (g : Generates s) {x y}
    (h : TopAb.mk _ x = TopAb.mk _ y) :
    b.q x = b.q y := by
  have le : (TopAb.mk (AbsGal E)).toMonoidHom.ker ≤ b.q.ker := by
    rw [(TopAb.isTopAb_mk _).ker]
    apply Subgroup.topologicalClosure_minimal
    · apply Subgroup.commutator_le.mpr
      intro z _ w _
      obtain ⟨m,hm⟩ := g (b.q z)
      obtain ⟨n,hn⟩ := g (b.q w)
      rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_commute,
        ← hm,← hn]
      exact (Commute.refl s).pow_pow _ _
    · rw [b.ker]
      exact b.range.isClosed_of_isOpen b.op
  rw [← div_eq_one,← map_div]
  exact le (show TopAb.mk _ (x/y) = 1 by rw [map_div,h,div_self'])

theorem tate_match (t : IsTate X) (u : IsTate Y) :
    (ledger X).Matches (ledger Y) := by
  intro F f r
  obtain ⟨E,i,b,d,s,rfl,g⟩ := Ledger.turn r
  obtain ⟨z,rfl⟩ := b.onto s
  obtain ⟨x,rfl⟩ := ZF.gal_surjective K i.toClosureHom z
  obtain ⟨y,h⟩ := (u.isTopAb i.toClosureHom).surjective (X.cl _ x)
  have e : b.q (ZF.gal K _ x) = b.q (ZF.gal L _ y) := through_ab b g (by
    rw [← t.artGlobal_cl, ← u.artGlobal_cl,h])
  have hx := sub_proj X d x
  have hy := (congrArg d.sub e).trans (sub_proj Y d y)
  refine ⟨_,_,hx.symm,hy.symm,?_⟩
  rw [orderOf_injective _ d.inj,gen_order b g,
    full_cyclic t.toIsWeilBase d _ g hx,
    full_cyclic u.toIsWeilBase d _ g hy, mark,mark,h]

variable [GlobalFormation]

theorem unique (t : IsTate X) (u : IsTate Y) :
    ∃ p : MotionHom K L, IsHomeomorph p.hom ∧
      ∀ (M : Type) [Field M] [NumberField M] (i : ClosureHom ℚ M) (x),
        Y.cl i (p.homF i x) = X.cl i x := by
  obtain ⟨p,h⟩ := compare (full_norm t.toIsWeilBase) (tate_match t u)
    (.inl (target t.toIsWeilBase).toFull) u.toIsWeilBase
  refine ⟨p,?_,fun _ _ _ i => h (arrow i) trivial⟩
  obtain ⟨proper,onto⟩ := promote u.toIsWeilBase p (by
    intro F f c
    obtain ⟨x,rfl⟩ := (t.isTopAb f.toClosureHom).surjective c
    exact ⟨x,h f.toArrow trivial x⟩)
  rw [isHomeomorph_iff_continuous_isClosedMap_bijective]
  refine ⟨proper.continuous,proper.isClosedMap,?_,onto⟩
  rw [injective_iff_map_eq_one]
  intro x hx
  apply t.separates
  intro M _ _ _ i
  obtain ⟨y,rfl⟩ := (p.hom_mem_range i x).mp (by rw [hx]; exact ⟨_,map_one _⟩)
  have e : p.homF i y = 1 := ZF.subtype_injective L i (by rw [p.subtype_homF,hx,map_one])
  exact ⟨y,rfl,(h (arrow i) trivial y).symm.trans
    ((congrArg (Y.cl i) e).trans (map_one _))⟩

end OAI.NumberTheory.Langlands.GlobalAssembly
