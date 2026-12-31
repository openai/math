module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Compass
public import OAI.NumberTheory.Langlands.Plaque.Geo.Cartogram
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Patching a cartogram into a compass
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Set

open MulOpposite

/-- Extend through a dense map into a compactum by clopen separation. -/
private lemma extend_compact {X Z A : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] [CompactSpace Z]
    (d : A → X) (dense : DenseRange d) (f : A → Z)
    (sep : ∀ z z' : Z, z ≠ z' → ∃ U : Set Z, ∃ V : Set X,
      IsClopen U ∧ IsClopen V ∧ z ∈ U ∧ z' ∉ U ∧ f ⁻¹' U = d ⁻¹' V) :
    ∃ F : X → Z, Continuous F ∧ ∀ a, F (d a) = f a := by
  let S := closure (range (fun a => (d a, f a)))
  have sc : IsClosed S := isClosed_closure
  have se (x : X) : ∃ z : Z, (x,z) ∈ S := by
    have : x ∈ Prod.fst '' S := closure_minimal
      (by rintro _ ⟨a,rfl⟩; exact ⟨_,subset_closure ⟨a,rfl⟩,rfl⟩)
      (isClosedMap_fst_of_compactSpace _ sc) (dense x)
    obtain ⟨⟨_,z⟩,h,rfl⟩ := this
    exact ⟨z,h⟩
  choose F fS using se
  have eq {x z} (h : (x,z) ∈ S) : F x = z := by
    by_contra ne
    obtain ⟨U,V,c,o,h₁,h₂,e⟩ := sep _ _ ne
    have c' := c.preimage (continuous_snd (X := X))
    have o' := o.preimage (continuous_fst (Y := Z))
    let R := {t : X × Z | t.2 ∈ U ↔ t.1 ∈ V}
    have cr : IsClosed R := by
      rw [show R = (Prod.snd ⁻¹' U ∩ Prod.fst ⁻¹' V) ∪ ((Prod.snd ⁻¹' U)ᶜ ∩ (Prod.fst ⁻¹' V)ᶜ) by
        ext; simp [R]; tauto]
      exact ((c'.inter o').union (c'.compl.inter o'.compl)).isClosed
    have i : S ⊆ R := closure_minimal (by
      rintro _ ⟨a,rfl⟩
      exact show a ∈ f ⁻¹' U ↔ a ∈ d ⁻¹' V from by rw [e]) cr
    exact h₂ ((i h).mpr ((i (fS x)).mp h₁))
  refine ⟨F, continuous_iff_isClosed.mpr ?_, fun a => eq (subset_closure ⟨a,rfl⟩)⟩
  intro t ht
  rw [show F ⁻¹' t = Prod.fst '' (S ∩ Prod.snd ⁻¹' t) by
    ext x; constructor
    · exact fun h => ⟨(x,F x),⟨fS x,h⟩,rfl⟩
    · rintro ⟨⟨_,z⟩,⟨h,h'⟩,rfl⟩; rw [mem_preimage,eq h]; exact h']
  exact isClosedMap_fst_of_compactSpace _ (sc.inter (ht.preimage continuous_snd))

namespace Plaque.Geo.Cartogram

open Topology.Langlands

variable {J D H : Type} [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [Group J] [TopologicalSpace H] [MulAction Jᵐᵒᵖ D]
  {G : Geo J D H} {K : Subgroup J}


/-- Same footprints at a smaller level. -/
def narrow (s : G.Cartogram K) (L : Subgroup J) (h : L ≤ K) : G.Cartogram L where
  n := s.n
  foot := s.foot
  reads i := (s.reads i).mono (prod_mono le_rfl (prod_mono h le_rfl))
  apart := by
    have incl (i) : (s.foot i).tube L ⊆ (s.foot i).tube K :=
      image_mono (prod_mono le_rfl (prod_mono h le_rfl))
    intro i j ne
    exact (s.apart ne).mono (incl i) (incl j)

lemma coord_mem (s : G.Cartogram K) (x) : s.coord x ∈ K := by
  by_cases h : x ∈ s.land
  · exact (at_coord h).1
  · simp [coord,h]

variable [Group H] [TopologicalSpace J] [TopologicalSpace D]
  (ok : G.OK)
variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]

set_option linter.unusedSectionVars false


include ok

private lemma slice_large (s : G.Cartogram K) (hK : IsCO K)
    {L : Subgroup J} (hL : IsCO L) (i : L ≤ K) (j : K) :
    G.Large {d | s.coord d * j.val⁻¹ ∈ L} := by
  have land := (s.small_land ok hK).toLarge
  have narrow := ok.large_smul (((s.narrow L i).small_land ok hL).toLarge) j.val⁻¹
  have eq (d) (hd : d ∈ s.land) :
      s.coord d * j.val⁻¹ ∈ L ↔ op j.val⁻¹ • d ∈ (s.narrow L i).land := by
    have c := (at_coord hd).smul ok (K.inv_mem j.property)
    rw [mem_land]
    constructor
    · exact fun h => ⟨_,h,c.2⟩
    · rintro ⟨k,hk,t⟩
      rwa [c.unique (j':=k) ⟨i hk,t⟩]
  by_cases hj : j.val⁻¹ ∈ L
  · convert narrow.union land.compl using 1
    ext d
    by_cases h : d ∈ s.land
    · simp [eq d h,h]
    · simp only [mem_ofPred,coord,dite_eq_right h,one_mul,hj,mem_union,mem_compl_iff]
      tauto
  · convert narrow.inter land using 1
    ext d
    by_cases h : d ∈ s.land
    · simp [eq d h,h]
    · simp only [mem_ofPred,coord,dite_eq_right h,one_mul,mem_inter_iff]
      tauto


/-- Read through a plaque-valued projection. -/
lemma lift_coord [TotallyDisconnectedSpace J] (s : G.Cartogram K) (hK : IsCO K)
    {A X : Type} [TopologicalSpace X] (diag : A → X) (dense : DenseRange diag)
    (q : A → D)
    (lift : ∀ u, G.Large u → ∃ U : Set X, IsClopen U ∧ diag ⁻¹' U = q ⁻¹' u) :
    ∃ r : X → K, Continuous r ∧ ∀ a, (r (diag a)).val = s.coord (q a) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let f (a : A) : K := ⟨s.coord (q a), s.coord_mem _⟩
  suffices ∃ r, Continuous r ∧ ∀ a, r (diag a) = f a by
    obtain ⟨r,c,e⟩ := this
    exact ⟨r,c,fun a => congrArg Subtype.val (e a)⟩
  apply extend_compact diag dense f
  intro j k ne
  have u : (1:J) ∈ ({k.val * j.val⁻¹}ᶜ : Set J) :=
    fun e => ne (Subtype.ext (mul_inv_eq_one.mp (Eq.symm e)).symm)
  obtain ⟨L,hL,i⟩ := exists_isCO_le
    (Filter.inter_mem hK.mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds u))
  obtain ⟨U,c,e⟩ := lift _ (slice_large ok s hK hL (fun _ h => (i h).1) j)
  have cL : IsClopen (L : Set J) := ⟨hL.isClosed,hL.isOpen⟩
  exact ⟨(fun z : K => z.val * j.val⁻¹) ⁻¹' (L : Set J), U,
    cL.preimage (continuous_subtype_val.mul continuous_const), c,
    show j.val * j.val⁻¹ ∈ L by rw [mul_inv_cancel]; exact L.one_mem,
    fun h => (i h).2 rfl, e.symm⟩

end Plaque.Geo.Cartogram

namespace LatticeModifications.Wall.Setting.Compass

variable {R : Roster} [R.Valid] {A : Setting R}
  {D H : Type} [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace H] [MulAction R.Jᵐᵒᵖ D]
  {G : Plaque.Geo R.J D H}
  [Group H] [TopologicalSpace D] (ok : G.OK)

variable [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]

include ok

private lemma patch_one
    (c : A.Compass) (i : R.I) (q : A.D → D)
    (eqv : ∀ a (j : R.JAll), q (op j • a) = op (j i) • q a)
    (lift : ∀ u, G.Large u → q ⁻¹' u ∈ A.plaques.large)
    (s : G.Cartogram (J.unit ..)) :
    ∃ f : A.plaques.Stone → R.J,
      Continuous f ∧ (∀ x, f x ∈ J.unit ..) ∧
      (∀ x j, j ∈ R.JBox → f (op j • x) = f x * j i) ∧
      ∀ a j, s.At (q a) j → f (A.plaques.diagram a) = j := by
  obtain ⟨r,cr,e⟩ := s.lift_coord ok J.Valid.co _ A.plaques.denseRange_diagram q
    (fun u h => A.plaques.exists_lift (lift u h))
  obtain ⟨U,hu,mp⟩ := A.plaques.exists_lift (lift _ (s.small_land ok J.Valid.co).toLarge)
  classical
  let f (x) := if x ∈ U then (r x).val else c.aim x i
  have cf : Continuous f := (continuous_subtype_val.comp cr).if
    (p := (· ∈ U)) (by simp [hu.frontier_eq]) ((continuous_apply i).comp c.continuous)
  have mem (a) : A.plaques.diagram a ∈ U ↔ q a ∈ s.land := Set.ext_iff.mp mp a
  have read (a j) (h : s.At (q a) j) : f (A.plaques.diagram a) = j := by
    dsimp only [f]
    rw [ite_eq_left ((mem a).mpr h.mem), e]
    exact s.reads_coord _ _ h
  refine ⟨f,cf,?_,?_,read⟩
  · intro x
    dsimp only [f]
    split
    · exact (r x).property
    · exact R.mem_JBox.mp (c.mem x) i
  · intro x j hj
    have hi := R.mem_JBox.mp hj i
    refine A.plaques.denseRange_diagram.induction_on x
      (isClosed_eq (cf.comp (continuous_const_smul _)) (cf.mul continuous_const)) ?_
    intro a
    rw [← A.plaques.diagram_smul]
    by_cases h : q a ∈ s.land
    · have atc := s.at_coord h
      rw [read a _ atc]
      exact read _ _ (by rw [eqv]; exact atc.smul ok hi)
    · have h' : q (op j • a) ∉ s.land := by
        rw [eqv]
        exact fun ha => h (by rw [← s.fixed_land ok _ hi]; exact ha)
      dsimp only [f]
      rw [ite_eq_right ((mem _).not.mpr h'), ite_eq_right ((mem _).not.mpr h),
        A.plaques.diagram_smul,c.smul _ j hj]
      rfl

/-- There exists a compass whose coordinate at each slot extends
the prescribed local frame on that slot. -/
theorem patch
    (h : A.Portrait) (q : R.I → A.D → D)
    (eqv : ∀ i a (j : R.JAll), q i (op j • a) = op (j i) • q i a)
    (lift : ∀ i u, G.Large u → q i ⁻¹' u ∈ A.plaques.large)
    (s : R.I → G.Cartogram (J.unit ..)) :
    ∃ c : A.Compass, ∀ i a j, (s i).At (q i a) j → c.aim (A.plaques.diagram a) i = j := by
  obtain ⟨c⟩ := exists_compass h
  choose f cont mem smul read using
    (fun i => patch_one ok c i (q i) (eqv i) (lift i) (s i))
  exact ⟨⟨fun x i => f i x,
    fun x => R.mem_JBox.mpr (fun i => mem i x),
    continuous_pi cont, fun x j hj => funext (fun i => smul i x j hj)⟩, read⟩

end LatticeModifications.Wall.Setting.Compass

end OAI.NumberTheory.Langlands
