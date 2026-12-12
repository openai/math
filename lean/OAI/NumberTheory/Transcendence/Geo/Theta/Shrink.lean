module

public import OAI.NumberTheory.Transcendence.Geo.Theta.Group
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Producing the family after shrinking

The equations and law of the preceding files work in smooth families
after shrinking the base. This file concludes the geometric part of the
construction.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry PSpace CategoryTheory Limits OAI.NumberTheory.Transcendence.Analytic Filter Topology

/-! ## Irreducible base -/

namespace AlgebraicGeometry

variable {k : Type} [Field k] {q : (Sp k).pt ℂ}

lemma SFT.denseTest_nhds (X : SchFT k) [IrreducibleSpace X.X]
    (x : X.pt q) {D : Set (X.X.pt ℂ)} (h : ∀ᶠ y in 𝓝 x, y.val ∈ D) :
    Scheme.DenseTest D := by
  refine dense_iff_inter_open.mpr fun U hU hn => ?_
  obtain ⟨y,hy,hs⟩ := mem_closure_iff_nhds.mp (X.dense_complex_pt_open q hU (hU.dense hn) x) _ h
  exact ⟨_,hs,_,hy,rfl⟩

lemma Scheme.Hom.exists_shrink_irreducible {X : Scheme.{0}}
    (π : X ⟶ Sp k) [Smooth π] (x : π.An q)
    {U : Set X} (h : U ∈ 𝓝 x.val.support) :
    ∃ (B : SchFT k) (j : B.X ⟶ X) (x' : B.pt q),
      Smooth B.π ∧ IrreducibleSpace B.X ∧ IsAffine B.X ∧
      IsOpenImmersion j ∧ j ≫ π = B.π ∧ j.pt x'.val = x.val ∧ Set.range j ⊆ U := by
  let z := x.val.support
  have hi := π.isClopen_component_of_smooth (irreducibleComponent_mem_irreducibleComponents z)
  let V : X.Opens := ⟨_, isOpen_interior.inter hi.isOpen (s := interior U)⟩
  have hv : z ∈ V := ⟨mem_interior_iff_mem_nhds.mpr h, mem_irreducibleComponent⟩
  obtain ⟨W,ha,hz,hWV⟩ := exists_isAffineOpen_mem_and_subset hv
  have : IsAffine W := ha
  have : IsSFT (W.ι ≫ π) := {}
  have hr : z ∈ Set.range W.ι := by rwa [W.range_ι]
  refine ⟨⟨_,W.ι ≫ π⟩, W.ι, ⟨x.val.lift W.ι hr, ?_⟩,
    inferInstanceAs (Smooth (W.ι ≫ π)), ?_, ha, inferInstanceAs (IsOpenImmersion W.ι),
    rfl, x.val.pt_lift _ hr, ?_⟩
  · rw [pt.pt_comp, pt.pt_lift, x.property]
  · rw [irreducibleSpace_def]
    have he : W.ι ⁻¹' irreducibleComponent z = ⊤ := eq_top_iff.mpr fun y _ => (hWV y.property).2
    exact he ▸ isIrreducible_irreducibleComponent.preimage W.ι.isOpenEmbedding
      ⟨z, mem_irreducibleComponent, hr⟩
  · rw [W.range_ι]
    exact fun _ hy => interior_subset (hWV hy).1

end AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Theta.Power

open Exponential.Siegel

variable {g : ℕ} {P : Power g} {t : Mat g}

namespace Good

variable {S : Scheme.{0}} {Z : Embedded S P.K} {s : S.pt ℂ} (h : P.Good t)

lemma iso [Smooth Z.π] (hd : ∀ x, Z.π.rdim x = g) {f : Vec g → Z.π.An s}
    (he : ∀ z, Z.incl (f z) = h.proj z)
    (z) : HolIsoAt f z :=
  .of_immersion_of_hasDim (m := g) (by simpa [Vec] using pureDim_model _ z)
    (by simpa [hd] using (Z.π.smoothAt _).hasDim_an (x := f z))
    (let eq : Z.incl ∘ f = h.proj := funext he
     .of_comp (Z.hol_incl _) (Z.holAt_fiber_iff.mpr (eq.symm ▸ h.hol_proj z))
      (eq.symm ▸ h.immersion z))

lemma covers_iff [Smooth Z.π] (hd : ∀ x, Z.π.rdim x = g)
    (hm : ∀ z, h.proj z ∈ Z.image s) :
    Set.range h.proj = Z.image s ↔ ConnectedSpace (Z.π.An s) := by
  choose f he using hm
  have hi := h.iso hd he
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hi z).holAt.continuousAt
  constructor
  · intro h
    exact (Embedded.surjective_of_range h he).connectedSpace hc
  · intro hcon
    have ho : IsOpenMap f := isOpenMap_iff_nhds_le.mpr fun z => (hi z).map_nhds_eq.ge
    let w : Coord g → Vec g := WReal t
    have heq : (f ∘ w) '' cell g = Set.range f := by
      refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun x _ => Set.mem_range_self _) ?_
      rintro _ ⟨z,rfl⟩
      obtain ⟨n,x,hx,e⟩ := vec_shift_cell h.siegel z
      exact ⟨x,hx,Z.injective_incl _ (by
        rw [Function.comp_apply, he, he, show w x = _ from e.symm, h.proj_add])⟩
    have hcp : IsCompact (Set.range f) := heq ▸ isCompact_cell.image (hc.comp h.siegel.WEquiv.continuous)
    have hr := IsClopen.eq_univ ⟨hcp.isClosed,ho.isOpen_range⟩ (Set.range_nonempty f)
    rw [← show Z.incl ∘ f = h.proj from funext he, Set.range_comp, hr, Set.image_univ, Embedded.image]

end Good

variable {k R : Type} [Field k] [CommRing R] {π : Sp R ⟶ Sp k} {q : (Sp k).pt ℂ}

namespace Input
variable (I : Input P π q)

/-- Fibers we realize after restriction to base `B`. -/
def Target (B : SchFT k) (j : B.X ⟶ Sp R) (s : B.X.pt ℂ) (t : Mat g) :=
  B.π.pt s = q ∧ I.Fits (j.pt s) t

variable {I} [PropagateConnected] {Z : Embedded (Sp R) P.K} {U : Set (Sp R)}

open SFT

lemma Prepared.model (h : I.Prepared Z U)
    (B : SchFT k) [Smooth B.π] [IrreducibleSpace B.X] [ConnectedSpace (B.pt q)]
    (j : B.X ⟶ Sp R) (hj : j ≫ π = B.π) (hr : Set.range j ⊆ U)
    (o : B.pt q) (ho : j.pt o.val = I.o.val) :
    Nonempty (FamilyModel P (I.Target B j)) := by
  obtain ⟨W,a,ha⟩ := Z.exists_baseChange j
  have hb : j.an hj o = I.o := Subtype.ext ho
  have hdense : Scheme.DenseTest {s | ∃ t, I.Target B j s t} := by
    have ht : Tendsto (j.an hj) (𝓝 o) (𝓝 I.o) := hb ▸ (j.continuous_an hj).continuousAt
    exact B.denseTest_nhds o ((ht.eventually I.match_nhds).mono fun s hs => ⟨_,s.property,hs⟩)
  have sq : IsPullback a.hom W.π Z.π j := a.pb
  have hs x := h.smooth (a.hom x) (by rw [← Scheme.Hom.comp_apply, sq.w]; exact hr ⟨_,rfl⟩)
  have : Smooth W.π := Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun x => (hs x).1.baseChange sq
  have hd x := ((hs x).1.rdim_baseChange sq).trans (hs x).2
  have hc : Set.range I.K.grid.good.proj = W.image o.val := by
    rw [Embedded.image_baseChange a ha, ho, h.central]
  have hconn (x : B.pt q) : ConnectedSpace (W.π.An x.val) :=
    (PropagateConnected.iff W.π _ continuous_subtype_val o x).mp
      ((I.K.grid.good.covers_iff hd (fun z => hc ▸ Set.mem_range_self z)).mp hc)
  have hgeo := (B.π.geometricallyConnected_iff_an q W.π).mpr hconn
  have := B.π.isIntegral_of_smooth
  refine Ready.model (Z := W) ⟨hdense, ‹_›, hd, hgeo, fun he => he.2.good, ?_, ?_, ?_⟩
  · intro s t he
    refine (he.2.good.covers_iff hd ?_).mpr (hconn ⟨s,he.1⟩)
    rw [Embedded.image_baseChange a ha]
    exact h.mem he.2
  · intro i
    obtain ⟨l,hl⟩ := h.level j hr i
    exact ⟨l,fun s t he => hl _ _ he.2⟩
  · let T := W.sft.prod W.sft
    have ov (p : T ⟶ W.sft) : (p.hom ≫ a.hom) ≫ Z.π = T.π ≫ j := by
      rw [Category.assoc, sq.w, ← Category.assoc]
      exact congrArg (· ≫ j) p.over
    obtain ⟨l,hl⟩ := h.pair (T.π ≫ j) (by rintro _ ⟨x,rfl⟩; exact hr ⟨_,rfl⟩)
      _ _ (ov (fst ..)) (ov (snd ..))
    refine ⟨I.K.D,l,fun s t he x y z w hz hw => ?_⟩
    have e (p : T ⟶ W.sft) :
        Z.j.pt ((p.hom ≫ a.hom).pt (pairPt x y).val) = W.incl (p.pt (pairPt x y)) := by
      rw [Embedded.incl, ha, Scheme.pt.pt_comp, Scheme.pt.pt_comp]
      rfl
    refine hl _ t ?_ z w ?_ ?_
    · rw [Scheme.pt.pt_comp, (pairPt x y).property]; exact he.2
    · rw [e,fst_pairPt]; exact hz
    · rw [e,snd_pairPt]; exact hw

variable [IsAlgClosed k] [ParamSmooth]

/-- Main algebraization step, realizing the parametrized fibers near the center. -/
theorem family (I : Input P π q) [Smooth π] :
    ∃ (B : SchFT k) (j : B.X ⟶ Sp R) (o : B.pt q),
      Smooth B.π ∧ IsAffine B.X ∧ ConnectedSpace (B.pt q) ∧
      IsOpenImmersion j ∧ j ≫ π = B.π ∧ j.pt o.val = I.o.val ∧
      Nonempty (FamilyModel P (I.Target B j)) := by
  obtain ⟨Z,U,hU,h⟩ := I.prepared
  obtain ⟨B,j,o,hs,hi,ha,hj,e,ho,hr⟩ := π.exists_shrink_irreducible I.o hU
  have hc := (B.connected_complex_pt_iff q).mpr inferInstance
  exact ⟨B,j,o,hs,ha,hc,hj,e,ho,h.model B j e hr o ho⟩

/-- The field case works with no shrinking. -/
theorem field (I : Input P (𝟙 (Sp k)) q) :
    Nonempty (FamilyModel P (I.Target (base _) (𝟙 _))) := by
  obtain ⟨Z,U,hU,h⟩ := I.prepared
  have : Smooth (base (Sp k)).π := inferInstanceAs (Smooth (𝟙 _))
  have : IrreducibleSpace (base (Sp k)).X := inferInstanceAs (IrreducibleSpace (Sp k))
  have := ((base _).connected_complex_pt_iff q).mpr inferInstance
  exact h.model _ _ (Category.id_comp _) (fun x _ =>
    (Subsingleton.elim I.o.val.support x) ▸ mem_of_mem_nhds hU) I.o (Scheme.pt.pt_id _)

end Input
end OAI.NumberTheory.Transcendence.Theta.Power
