module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.RationalClass
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Geometry of connected components

Parts of smooth projective schemes and dimension bookkeeping.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u v w

variable {k : Type}

/-- Closed point. -/
abbrev ClosedPt {X : Scheme.{0}} (x : X) := IsClosed ({x} : Set X)

/-- Point generic for the whole scheme. -/
abbrev GenPt {X : Scheme.{0}} (x : X) := IsGenericPoint x Set.univ

section

variable [Field k]

/-- Smooth projective, connected, pure of dimension d. -/
structure PC (X : SchFT k) (d : ℕ) : Prop where
  sp : SP X
  conn : ConnectedSpace X.X
  dim : SmoothOfRelativeDimension d X.π

lemma height_zero {X : Scheme.{0}} {x : X} :
    Order.height x = 0 ↔ ClosedPt x := by
  rw [Order.height_eq_zero, ClosedPt, ← closure_eq_iff_isClosed]
  constructor
  · intro h; refine Set.Subset.antisymm (fun y hy => ?_) subset_closure
    have e := specializes_iff_mem_closure.mpr hy
    exact (e.antisymm (h e)).eq.symm
  · intro h y hy
    have : y ∈ closure ({x} : Set X) := specializes_iff_mem_closure.mp hy
    rw [h, Set.mem_singleton_iff] at this
    exact this.ge

lemma GenPt.le {X : Scheme.{0}} {x : X} (g : GenPt x) (y : X) :
    y ≤ x := g.specializes (Set.mem_univ y)

lemma GenPt.coe_zero {X : Scheme.{0}} {x : X} (g : GenPt x) :
    Order.coheight x = (0 : ℕ) :=
  Order.coheight_eq_zero.mpr fun y _ => g.le y

/-- Dimension of the closure. -/
def dimZ (X : SchFT k) (x : X.X) := (Order.height x).toNat

lemma height_eq (X : SchFT k) (x : X.X) :
    Order.height x = dimZ X x :=
  (ENat.natCast_toNat (X.π.height_lt_top x).ne).symm

variable {X Y : SchFT k} {d : ℕ}

lemma dimension_eq (hd : SmoothOfRelativeDimension d X.π) (x : X.X) :
    d = cod X x + dimZ X x := by
  obtain ⟨s,h⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp hd
  have e := X.π.rdim_eq x
  rw [height_eq X, coheight_eq X, h, add_comm] at e
  exact_mod_cast e

lemma dimZ_zero (x : X.X) : dimZ X x = 0 ↔ ClosedPt x := by
  rw [← height_zero, height_eq X x]; simp

lemma cod_le (hd : SmoothOfRelativeDimension d X.π) (x : X.X) :
    cod X x ≤ d := by have := dimension_eq hd x; omega

lemma cod_eq (hd : SmoothOfRelativeDimension d X.π) (x : X.X) :
    cod X x = d ↔ ClosedPt x := by
  rw [← dimZ_zero]
  have := dimension_eq hd x; omega

lemma closed_cod (hd : SmoothOfRelativeDimension d X.π) {x : X.X} (c : ClosedPt x) :
    Order.coheight x = d := (coheight_eq X x).trans (by rw [(cod_eq hd x).mpr c])

lemma gen_dim (hd : SmoothOfRelativeDimension d X.π) {x : X.X} (g : GenPt x) :
    dimZ X x = d := by
  have h := g.coe_zero
  rw [coheight_eq X] at h
  simpa [show cod X x = 0 by simpa using h] using (dimension_eq hd x).symm

lemma closed_iff_of_immersion (f : X ⟶ Y) [IsPreimmersion f.hom] (x : X.X) :
    ClosedPt (f.hom x) ↔ ClosedPt x := by
  rw [← height_zero, ← height_zero, Y.π.height_eq_of_isPreimmersion f.hom]

lemma SP.pc (hx : SP X) (conn : ConnectedSpace X.X) : ∃ d, PC X d := by
  have := hx.1
  obtain ⟨x⟩ : Nonempty X.X := inferInstance
  refine ⟨X.π.rdim x, hx, conn, Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr
    ⟨hx.1, fun y => ?_⟩⟩
  exact_mod_cast (X.π.rdim_eq_dim y).trans (X.π.rdim_eq_dim x).symm

namespace PC

variable (p : PC X d)
include p

lemma integral : IsIntegral X.X := by
  have := p.conn
  have := p.sp.1
  exact X.π.isIntegral_of_smooth

lemma generic : ∃ x : X.X, GenPt x := by
  have := p.integral
  exact ⟨_, genericPoint_spec _⟩

lemma closed : ∃ x : X.X, ClosedPt x := by
  have := p.conn
  obtain ⟨x, -, c⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := X.X))
  exact ⟨x,c⟩

lemma krull : topologicalKrullDim X.X = d := by
  obtain ⟨x,-⟩ := p.generic
  have := p.conn
  have := p.sp.1
  rw [← X.π.rdim_eq_dim x, (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp p.dim).2 x]

lemma dim_eq {e} (he : SmoothOfRelativeDimension e X.π) : d = e := by
  obtain ⟨x,-⟩ := p.generic
  exact (dimension_eq p.dim x).trans (dimension_eq he x).symm

end PC

end

/-! ## Partitions -/

namespace Partition

variable {X : Scheme.{0}} {ι : Type} {U : ι → Scheme.{0}} {f : ∀ i, U i ⟶ X}
variable (h : Partition f)
include h

lemma covers (x : X) : ∃ i y, f i y = x := (h.partition x).exists

lemma disj (i : ι) (y : U i) {j : ι} (hj : j ≠ i) :
    f i y ∉ Set.range (f j) := fun e =>
  hj ((h.partition _).unique e ⟨y,rfl⟩)

lemma clopen (i : ι) : IsClopen (Set.range (f i)) := by
  have := h.isOpenImmersion
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr ?_),
    (f i).isOpenEmbedding.isOpen_range⟩
  intro x hx
  obtain ⟨j,y,rfl⟩ := h.covers x
  have e : i ≠ j := by rintro rfl; exact hx ⟨y,rfl⟩
  exact ⟨_, Set.range_subset_iff.mpr (fun y => h.disj j y e),
    (f j).isOpenEmbedding.isOpen_range, y, rfl⟩

lemma isClosedImmersion (i : ι) : IsClosedImmersion (f i) := by
  have := h.isOpenImmersion i
  exact .of_isPreimmersion _ (h.clopen i).isClosed

lemma baseChange {Y : Scheme.{0}} {V : ι → Scheme.{0}} (g : Y ⟶ X)
    (f' : ∀ i, V i ⟶ Y) (g' : ∀ i, V i ⟶ U i)
    (sq : ∀ i, IsPullback (g' i) (f' i) (f i) g) :
    Partition f' where
  isOpenImmersion i := MorphismProperty.of_isPullback (sq i) (h.isOpenImmersion i)
  partition y := by
    have e (i) : Set.range (f' i) = g ⁻¹' Set.range (f i) := by
      simpa only [Set.preimage_univ, Set.image_univ]
        using Scheme.image_preimage_eq_of_isPullback (sq i) Set.univ
    simp only [e, Set.mem_preimage]
    exact h.partition _

end Partition

section

variable [CommRing k] {X Y : SchFT k}

lemma SP.over (hx : SP X) (f : Y ⟶ X) [Smooth f.hom] [IsProjective f.hom] :
    SP Y := by
  have := hx.1
  have := hx.2
  unfold SP; rw [← f.over]; exact ⟨inferInstance, inferInstance⟩

lemma SP.piece (hx : SP X) {ι : Type} {U : ι → SchFT k}
    (f : ∀ i, U i ⟶ X) (hf : Partition (fun i => (f i).hom)) (i : ι) :
    SP (U i) := by
  have := hf.isOpenImmersion i
  have := hf.isClosedImmersion i
  have := IsProjective.of_isClosedImmersion (f i).hom
  exact hx.over (f i)

lemma SQP.over (hx : SQP X) (f : Y ⟶ X) [Smooth f.hom] [IsQuasiProjective f.hom] :
    SQP Y := by
  have := hx.1
  have := hx.2
  unfold SQP; rw [← f.over]; exact ⟨inferInstance, inferInstance⟩

lemma SQP.of_open (hx : SQP X) (f : Y ⟶ X) [IsOpenImmersion f.hom] :
    SQP Y := by
  have := IsQuasiProjective.of_isImmersion f.hom
  exact hx.over f

lemma dim_of_open {d} (hd : SmoothOfRelativeDimension d X.π)
    (f : Y ⟶ X) [IsOpenImmersion f.hom] : SmoothOfRelativeDimension d Y.π := by
  rw [← f.over, ← zero_add d]; infer_instance

end

variable [Field k]

/-- A partition of a smooth projective scheme by connected components. -/
structure Parts (X : SchFT k) where
  sp : SP X
  ι : Type
  [fin : Fintype ι]
  U : ι → SchFT k
  f : ∀ i, U i ⟶ X
  part : Partition (fun i => (f i).hom)
  d : ι → ℕ
  pc : ∀ i, PC (U i) (d i)

variable {X Y : SchFT k}

namespace Parts

attribute [instance] fin

variable (p : Parts X)

lemma good (i) : SP (p.U i) := (p.pc i).sp

instance (i) : IsOpenImmersion (p.f i).hom := p.part.isOpenImmersion i

instance (i) : IsClosedImmersion (p.f i).hom := p.part.isClosedImmersion i

instance (i) : ConnectedSpace (p.U i).X := (p.pc i).conn

lemma eq_dim {d} (hd : SmoothOfRelativeDimension d X.π) (i) :
    p.d i = d :=
  (p.pc i).dim_eq (dim_of_open hd (p.f i))

lemma cod_apply (i) (x : (p.U i).X) :
    cod X ((p.f i).hom x) = cod (p.U i) x := by
  unfold CycleClass.cod
  rw [coheight_eq_of_isOpenImmersion]

lemma factor (conn : ConnectedSpace Y.X) (f : Y ⟶ X) :
    ∃ (i : p.ι) (g : Y ⟶ p.U i), g ≫ p.f i = f := by
  obtain ⟨y⟩ : Nonempty Y.X := inferInstance
  obtain ⟨i,x,hx⟩ := p.part.covers (f.hom y)
  have h := (isPreconnected_range f.hom.continuous).subset_isClopen
    (p.part.clopen i) ⟨_, ⟨y,rfl⟩, x,hx⟩
  refine ⟨i, ⟨IsOpenImmersion.lift _ _ h, ?_⟩, SFT.Hom.ext (IsOpenImmersion.lift_fac _ _ h)⟩
  rw [← (p.f i).over, IsOpenImmersion.lift_fac_assoc, f.over]

end Parts

lemma SP.parts_nonempty (hx : SP X) : Nonempty (Parts X) := by
  have := hx.1
  let ι : Type := irreducibleComponents X.X
  let : Fintype ι :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.fintype
  let U (i : ι) : X.X.Opens :=
    ⟨i.1, (X.π.isClopen_component_of_smooth i.2).isOpen⟩
  let f (i : ι) := X.openImm (U i)
  have hf : Partition (fun i => (f i).hom) := by
    refine ⟨fun i => by unfold f; infer_instance, fun x => ?_⟩
    simp only [f, SFT.openImm_hom, Scheme.Opens.range_ι]
    let i : ι := ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩
    have hi : x ∈ (U i : Set X.X) := mem_irreducibleComponent
    have e (j : ι) (h : x ∈ (U j : Set X.X)) : connectedComponent x = j.1 :=
      Scheme.connectedComponent_eq X.π.isDomain_os j.2 h
    exact ⟨i,hi,fun j hj => Subtype.ext ((e j hj).symm.trans (e i hi))⟩
  choose d pc using fun i => (hx.piece f hf i).pc
    (isConnected_iff_connectedSpace.mp i.2.1.isConnected)
  exact ⟨⟨hx,ι,_,f,hf,d,pc⟩⟩

def SP.parts (hx : SP X) : Parts X := hx.parts_nonempty.some

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
