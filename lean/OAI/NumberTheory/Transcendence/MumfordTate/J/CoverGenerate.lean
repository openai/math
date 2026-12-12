module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverBasic
public import OAI.NumberTheory.Transcendence.Groups.Lie.Theory
import OAI.NumberTheory.Transcendence.Groups.Group.Word
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Generating cocharacter

* `Generating.of_zSubgroupClosureOver`: establish generation using
  a cocharacter like the first Hodge cocharacter.
* `Generating.lift`: generation upstairs as well.
* `Generating.lie_le`: the Lie algebra is spanned by conjugates.
* `Generating.generate_alg`: the conjugating matrices may be taken
  over the algebraic numbers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type} [DecidableEq n] [Fintype n]
    {G : Model n} {μ : Cochar n qbar}

/-- Conjugated cocharacter. -/
abbrev Cochar.galConj (μ : Cochar n qbar) (σ : GQ) (g : GL n ℂ) : ℂˣ →* GL n ℂ :=
  (MulAut.conj g).toMonoidHom.comp (μ.gal σ)

lemma Cochar.regular_galConj (μ : Cochar n qbar) (σ : GQ) (g : GL n ℂ) :
    Regular (μ.galConj σ g) := by
  change Regular (fun t => g * μ.gal σ t * g⁻¹)
  have := μ.regular_gal σ
  fun_prop

lemma Cochar.cocharDeriv_galConj (μ : Cochar n qbar) (σ : GQ) (g : GL n ℂ) :
    cocharDeriv (μ.galConj σ g) = g.val * cocharDeriv (μ.gal σ) * (g⁻¹).val :=
  cocharDeriv_conj (μ.regular_gal _) g

lemma conjugates_eq (G : Model n) (μ : Cochar n qbar) :
    conjugates G μ = ⋃ i : GQ × G.pts ℂ, range (μ.galConj i.1 i.2.val) := by
  ext x
  rw [mem_iUnion]
  exact ⟨fun ⟨σ,g,hg,t,h⟩ => ⟨⟨σ,g,hg⟩,t,h.symm⟩,
    fun ⟨i,t,h⟩ => ⟨i.1,i.2.val,i.2.prop,t,h.symm⟩⟩

lemma definedOver_conjugates (G : Model n) (μ : Cochar n qbar) :
    DefinedOver ℚ (conjugates G μ) := by
  rintro τ hτ _ ⟨σ,g,hg,t,rfl⟩
  let e : Gal(ℂ/ℚ) := { τ with commutes' := hτ }
  exact ⟨galRes e * σ, twist τ g, G.definedOver τ hτ hg, twist e.toRingEquiv t,
    by rw [twist_mul, twist_mul, twist_inv, ← Cochar.twist_gal]⟩

lemma closure_cochar_eq {ι : Type*} (f : ι → ℂˣ →* GL n ℂ)
    (hf : ∀ i, Regular (f i)) :
    Subgroup.closure (⋃ i, range (f i)) = zSubgroupClosure (⋃ i, range (f i)) :=
  closure_iUnion_eq_zSubgroupClosure
    (fun i => ⟨1,map_one _⟩)
    (fun i => by rw [← image_univ]; exact zIrreducible_univ_units.image (hf i))
    (fun i => (hf i).zConstructible_range)

lemma closure_conjugates (G : Model n) (μ : Cochar n qbar) :
    Subgroup.closure (conjugates G μ) = zSubgroupClosure (conjugates G μ) := by
  rw [conjugates_eq, closure_cochar_eq _ (fun i => μ.regular_galConj _ _)]

lemma conjugates_subset (hg : G.IsGroup ℂ)
    (hm : ∀ t, (μ.base ℂ).hom t ∈ G.pts ℂ) : conjugates G μ ⊆ G.pts ℂ := by
  rintro _ ⟨σ,g,h,t,rfl⟩
  exact hg.mul_mem (hg.mul_mem h (Cochar.gal_mem hm σ t)) (hg.inv_mem h)

namespace Generating

lemma gal_mem (h : Generating G μ) (σ : GQ) (t) : μ.gal σ t ∈ G.pts ℂ :=
  Cochar.gal_mem h.mem σ t

lemma generate_z (h : Generating G μ) :
    zSubgroupClosure (conjugates G μ) = G.group ℂ :=
  (closure_conjugates G μ).symm.trans h.generate.symm

lemma of_zSubgroupClosureOver
    (f : ℂˣ → GL n ℂ)
    (h : G.pts ℂ = (zSubgroupClosureOver ℚ (range f) : Set (GL n ℂ)))
    (he : ∃ g ∈ G.pts ℂ, ∀ t, f t = g * (μ.base ℂ).hom t * g⁻¹) :
    Generating G μ := by
  obtain ⟨g,hg,he⟩ := he
  have hf : Regular f :=
    ((regular_const.mul (Cochar.regular _)).mul regular_const).congr (fun t => (he t).symm)
  have hf1 : f 1 = 1 := by simp [he]
  have hG := G.isGroup_of_eq _ h
  have hm (t) : (μ.base ℂ).hom t ∈ G.pts ℂ := by
    have hft : f t ∈ G.pts ℂ := h.symm ▸ subset_zSubgroupClosureOver ℚ _ ⟨t,rfl⟩
    simpa [he, mul_assoc] using hG.mul_mem (hG.mul_mem (hG.inv_mem hg) hft) hg
  refine ⟨⟨hG, ?_⟩, hm, ?_⟩
  · rw [h]
    refine ZConnected.zSubgroupClosureOver ?_ ⟨1,hf1⟩
    rw [← image_univ]
    exact zIrreducible_univ_units.zConnected.image hf
  apply le_antisymm
  · rw [show G.group ℂ = _ from SetLike.coe_injective (hG.coe.trans h)]
    refine zSubgroupClosureOver_minimal ?_ ?_ (definedOver_conjugates G μ).subgroup_closure
    · rintro _ ⟨t,rfl⟩
      exact Subgroup.subset_closure ⟨1,g,hg,t,he t⟩
    · rw [closure_conjugates]
      exact zClosed_zSubgroupClosure _
  · exact (Subgroup.closure_le _).mpr ((conjugates_subset hG hm).trans G.pts_subset)

lemma lie_le [TangentTheory] (h : Generating G μ) (P : Submodule ℂ (Matrix n n ℂ))
    (hp : ∀ σ, ∀ g ∈ G.pts ℂ, g.val * cocharDeriv (μ.gal σ) * (g⁻¹).val ∈ P) :
    (lieOf (G.group ℂ)).toSubmodule ≤ P := by
  have hh := h.generate_z
  rw [conjugates_eq] at hh
  refine h.isGroup.closed.lieAPI.lieOf_le_of_cochar _
    (fun i => μ.regular_galConj _ _) hh P ?_
  intro i g hg
  have hx := hp i.1 _ (h.isGroup.mul_mem (h.isGroup.mem.mp hg) i.2.prop)
  rw [Cochar.cocharDeriv_galConj]
  simpa only [_root_.mul_inv_rev, Units.val_mul, mul_assoc] using hx

end Generating

lemma eq_top_of_lifts
    {X Y : Type} [Preaffine X] [Group X] [RegularMul X] [Group Y]
    (q : X →* Y) (hc : ZConnected (univ : Set X)) (hf : (q.ker : Set X).Finite)
    {S : Subgroup X} (hs : ZClosed (S : Set X)) (hl : q.range ≤ S.map q) :
    S = ⊤ := by
  have : Finite (X ⧸ S) := by
    let : Finite q.ker := hf
    apply Finite.of_surjective (fun x : q.ker => (x.val : X ⧸ S))
    intro a
    induction a using QuotientGroup.induction_on with
    | _ x =>
      obtain ⟨y, hy, he⟩ := hl ⟨x,rfl⟩
      have hxy : x * y⁻¹ ∈ q.ker := by simp [he]
      refine ⟨⟨_,hxy⟩, QuotientGroup.eq.mpr ?_⟩
      simpa using hy
  have : S.FiniteIndex := ⟨Nat.card_pos (α := X ⧸ S) |>.ne'⟩
  exact top_unique (hs.zOpen_of_finiteIndex.zConnected_le hc)

lemma Generating.lift (h : Generating G μ)
    {c : Cover G} (hc : c.Good) {μ' : Cochar (Fin c.m) qbar}
    (hl : c.IsLift μ μ') : Generating c.H μ' where
  toGood := hc.upstairs
  mem := hl.mem
  generate := by
    let U := Subgroup.closure (conjugates c.H μ')
    have hU : U ≤ c.H.group ℂ :=
      (Subgroup.closure_le _).mpr ((conjugates_subset hc.iso.source hl.mem).trans c.H.pts_subset)
    let S := U.subgroupOf (c.H.group ℂ)
    have hs : ZClosed (S : Set (c.H.group ℂ)) := by
      apply ZClosed.subgroupOf
      rw [show U = _ from closure_conjugates _ _]
      exact zClosed_zSubgroupClosure _
    suffices hs : S = ⊤ from le_antisymm (Subgroup.subgroupOf_eq_top.mp hs) hU
    refine eq_top_of_lifts hc.iso.hom hc.upstairs.zConnected_group.univ_subgroup hc.iso.finite_ker hs ?_
    suffices hh : G.group ℂ ≤ (S.map hc.iso.hom).map (G.group ℂ).subtype by
      intro y _
      obtain ⟨z,hz,he⟩ := hh y.prop
      rwa [← (Subtype.ext he : z = y)]
    conv_lhs => rw [h.generate]
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨σ, x, hx, t, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hc.iso.surj hx
    have hz : y * μ'.gal σ t * y⁻¹ ∈ U :=
      Subgroup.subset_closure ⟨σ,y,hy,t,rfl⟩
    let z : c.H.group ℂ := ⟨_, hU hz⟩
    refine ⟨_, ⟨z,hz,rfl⟩, ?_⟩
    change c.q (y * μ'.gal σ t * y⁻¹) = _
    have hl' := hl.map hc.iso.toIsHom σ
    have hm : μ'.gal σ t ∈ c.H.pts ℂ := hl'.mem t
    rw [hc.iso.q_mul (hc.iso.source.mul_mem hy hm) (hc.iso.source.inv_mem hy),
      hc.iso.q_mul hy hm, hc.iso.q_inv hy, show c.q (μ'.gal σ t) = μ.gal σ t from hl'.q_eq t]

/-- Labels for a cocharacter word: a Galois conjugation and then an
internal conjugation, also over the algebraic numbers. -/
abbrev WordLabel (G : Model n) := GQ × G.pts qbar

def WordLabel.cochar (μ : Cochar n qbar) (i : WordLabel G) : Cochar n qbar :=
  (μ.map i.1.toRingHom).conj i.2.val

abbrev WordLabel.hom (μ : Cochar n qbar) (i : WordLabel G) : ℂˣ →* GL n ℂ :=
  ((i.cochar μ).base ℂ).hom

lemma WordLabel.hom_eq (μ : Cochar n qbar) (i : WordLabel G) :
    i.hom μ = μ.galConj i.1 (GeneralLinearGroup.map (algebraMap qbar ℂ) i.2.val) := by
  refine MonoidHom.ext fun t => ?_
  unfold hom Cochar.base cochar
  rw [Cochar.map_conj, Cochar.conj_hom]
  rfl

lemma Generating.generate_alg (h : Generating G μ) :
    G.group ℂ = Subgroup.closure (⋃ i : WordLabel G, range (i.hom μ)) := by
  apply le_antisymm _ ((Subgroup.closure_le _).mpr ?_)
  · rw [closure_cochar_eq _ (fun _ => Cochar.regular _), h.generate]
    let X := zSubgroupClosure (⋃ i : WordLabel G, range (i.hom μ))
    have hz : ZClosed (X : Set (GL n ℂ)) := zClosed_zSubgroupClosure _
    refine (Subgroup.closure_le X).mpr ?_
    rintro _ ⟨σ,g,hg,t,rfl⟩
    have hr : Regular (fun g => g * μ.gal σ t * g⁻¹) := by fun_prop
    rw [← G.zClosed.zClosure_isRationalPoint (G.definedOver.of_rat qbar)] at hg
    rw [← hz.zClosure_eq]
    refine hr.mapsTo_zClosure ?_ hg
    rintro x ⟨hx,hxr⟩
    obtain ⟨y,rfl⟩ := isRationalPoint_gl_iff_range.mp hxr
    let i : WordLabel G := ⟨σ, y, (G.map_mem_iff _ (algebraMap qbar ℂ).injective).mp hx⟩
    refine subset_zSubgroupClosure _ (mem_iUnion.mpr ⟨i, t, ?_⟩)
    rw [WordLabel.hom_eq]
    rfl
  · apply iUnion_subset
    rintro i _ ⟨t,rfl⟩
    rw [WordLabel.hom_eq]
    exact G.pts_subset (conjugates_subset h.isGroup h.mem
      ⟨i.1, _, G.map_mem _ i.2.prop, t, rfl⟩)

lemma Generating.wordLabel_mem (h : Generating G μ) (i : WordLabel G) (t) :
    i.hom μ t ∈ G.pts ℂ :=
  h.isGroup.mem.mp (h.generate_alg.symm ▸ Subgroup.subset_closure
    (mem_iUnion.mpr ⟨i,t,rfl⟩))

end OAI.NumberTheory.Transcendence.MumfordTate.J
