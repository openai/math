module

public import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneCompare
public import OAI.NumberTheory.Transcendence.Geo.Betti.NormalTransport

/-!
# Supported zone stalks in normal charts

We compute the stalk along a closed support: it is the cohomology of
the normal space supported at the origin, canonically (the same in
each chart). This uses box-shaped neighborhoods in a normal chart;
the tangential factor need only be a contractible *neighborhood*,
not necessarily open.
-/

@[expose] public section
noncomputable section

open Set Function Topology

namespace OAI.NumberTheory.Transcendence.Betti

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {S U W : Set X} {x : X} {R : Type} [CommRing R] {i : ℤ}

namespace Zone

omit [TopologicalSpace X] in
lemma monoAt (S : Set X) (h : W ⊆ U) : suppAt S U ≤ suppAt S W :=
  ⟨union_subset_union Subset.rfl h,Subset.rfl⟩

omit [TopologicalSpace X] in
lemma pointAt (S : Set X) (h : x ∈ U) : suppAt S U ≤ suppAt S {x} :=
  monoAt _ (singleton_subset_iff.mpr h)

lemma extendAt (c : H R (suppAt S {x}) i) :
    ∃ U : Set X, IsOpen U ∧ ∃ h : x ∈ U, ∃ a, relaxH (pointAt S h) a = c := by
  obtain ⟨U,_,op,_,d,b,lift⟩ := extends_zone c
  have hx : x ∈ U := d (.inr rfl)
  exact ⟨U,op,hx,lift _ _ (union_subset (fun _ h => d (.inl h)) Subset.rfl) b⟩

lemma diesAt (un : U ∈ 𝓝 x) (a b : H R (suppAt S U) i)
    (e : relaxH (pointAt S (mem_of_mem_nhds un)) a =
      relaxH (pointAt S (mem_of_mem_nhds un)) b) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ h : W ⊆ U,
      relaxH (monoAt S h) a = relaxH (monoAt S h) b := by
  obtain ⟨D,_,op,_,d,bd,k⟩ := dies_zone (pointAt S (mem_of_mem_nhds un))
    (a-b) (by rw [map_sub,e,sub_self])
  refine ⟨D ∩ interior U, op.inter isOpen_interior,
    ⟨d (.inr rfl),mem_interior_iff_mem_nhds.mpr un⟩,
    inter_subset_right.trans interior_subset, ?_⟩
  rw [← sub_eq_zero, ← map_sub]
  exact k _ (monoAt S (inter_subset_right.trans interior_subset))
    (union_subset (fun _ h => d (.inl h)) inter_subset_left) bd

lemma preAt (S : Set X) (f : C(Y, X)) (h : ∀ y, f y ∈ U) :
    pre f (suppAt S U) ≤ rel (f ⁻¹' Sᶜ) :=
  ⟨fun _ _ => .inr (h _),Subset.rfl⟩

def readAt (S : Set X) (f : C(Y, X)) (h : ∀ y, f y ∈ U) :
    H R (suppAt S U) i →ₗ[R] subH R (f ⁻¹' Sᶜ) i :=
  readSub ∘ₗ pullZH f (preAt S f h)

lemma readAt_apply (f : C(Y, X)) (h : ∀ y, f y ∈ U)
    (a : H R (suppAt S U) i) :
    readAt S f h a = readRel (suppAt S U) (subVal (f ⁻¹' Sᶜ)) f
      (fun y => .inr (h y)) (fun y => y.2) a :=
  readSub_pullZH ..

set_option backward.isDefEq.respectTransparency false in
lemma readAt_relax (le : W ⊆ U) (f : C(Y, X)) (h : ∀ y, f y ∈ W)
    (a : H R (suppAt S U) i) :
    readAt S f h (relaxH (monoAt S le) a) = readAt S f (fun y => le (h y)) a := by
  rw [readAt_apply,readAt_apply,readRel_relax]

set_option backward.isDefEq.respectTransparency false in
lemma readAt_supp (f : C(Y, X)) (h : ∀ y, f y ∈ U)
    (a : H R (supp S) i) :
    readAt S f h (relaxH (le_suppAt S U) a) =
      subPull R f (mapsTo_preimage _ Sᶜ) i (readSub a) := by
  rw [readAt_apply,readRel_relax,subPull_readSub,readSub_pullZH]

lemma preimage_maps {f : C(Y, X)} {g : C(Z, X)} {p : C(Z, Y)}
    (e : f.comp p = g) (S : Set X) : MapsTo p (g ⁻¹' S) (f ⁻¹' S) := by subst g; exact fun _ h => h

set_option backward.isDefEq.respectTransparency false in
lemma readAt_sub (f : C(Y, X)) (g : C(Z, X)) (p : C(Z, Y))
    (h : ∀ y, f y ∈ U) (k : ∀ z, g z ∈ U) (e : f.comp p = g)
    (a : H R (suppAt S U) i) :
    subPull R p (preimage_maps e Sᶜ) i (readAt S f h a) = readAt S g k a := by
  subst g
  rw [readAt_apply,subPull_def,relPullH_readRel,readAt_apply]

abbrev readOpen (R : Type) [CommRing R] (S U : Set X) (i : ℤ) :=
  readAt (R := R) (i := i) S (subVal U) (U := U) (fun y => y.2)

/-- Hypotheses for extension by zero from an open. -/
structure Around (S : Set X) : Prop where
  closed : IsClosed S
  metr : TopologicalSpace.MetrizableSpace X

namespace Around

variable (hs : Around S)
include hs

lemma bijAt (op : IsOpen U) (i : ℤ) : Bijective (readOpen R S U i) := by
  have := hs.metr
  let f := subVal U
  have range : f '' (rel (f ⁻¹' Sᶜ)).dom = U :=
    (image_univ.trans Subtype.range_val)
  have q : (pullZ (A := R) f (preAt (U := U) S f (fun y => y.2))).Qiso := by
    refine qiso_excise_open _ _ ?_ ?_ op.isOpenEmbedding_subtypeVal ?_
    · rintro _ ⟨⟨y,_,rfl⟩,h⟩
      exact ⟨y,h,rfl⟩
    · rw [range]
      exact .inl ⟨op,hs.closed.isOpen_compl⟩
    · rw [range]
      exact (union_comm _ _).le
  simp only [readOpen,readAt,LinearMap.coe_comp]
  refine (bijective_readSub (.sub_open (hs.closed.isOpen_compl.preimage f.continuous)) i).comp ?_
  change Bijective (fun x => pullZH f _ x)
  simp only [pullZH_apply]
  exact q i

set_option backward.isDefEq.respectTransparency false in
lemma point_eq (hx : x ∈ U) (kx : x ∈ W)
    (f : C(Y, X)) (hf : IsEmbedding f) (n : range f ∈ 𝓝 x)
    (u : ∀ y, f y ∈ U) (w : ∀ y, f y ∈ W)
    (a : H R (suppAt S U) i) (b : H R (suppAt S W) i)
    (e : readAt S f u a = readAt S f w b) :
    relaxH (pointAt S hx) a = relaxH (pointAt S kx) b := by
  obtain ⟨N,sub,op,mem⟩ := mem_nhds_iff.mp n
  have nu : N ⊆ U := sub.trans (range_subset_iff.mpr u)
  have nw : N ⊆ W := sub.trans (range_subset_iff.mpr w)
  choose g eq using fun z : N => sub z.property
  let p : C(N,Y) := ⟨g,hf.isInducing.continuous_iff.mpr
    (continuous_subtype_val.congr (fun z => (eq z).symm))⟩
  have t : f.comp p = subVal N := ContinuousMap.ext eq
  rw [← relaxH_comp (monoAt S nu) (pointAt S mem), ← relaxH_comp (monoAt S nw) (pointAt S mem)]
  refine congrArg _ ((hs.bijAt op i).1 ?_)
  unfold readOpen
  rw [readAt_relax nu,readAt_relax nw,← readAt_sub _ _ _ u _ t, ← readAt_sub _ _ _ w _ t,e]

/-- If a map gives an isomorphism cofinally it gives one on stalks. -/
lemma point_bij (n : U ∈ 𝓝 x) {A : Type} (v : A → H R (suppAt S U) i)
    (loc : ∀ N ∈ 𝓝 x, ∃ (B : Type) (_ : TopologicalSpace B)
      (f : C(B, X)) (_ : IsEmbedding f) (_ : range f ∈ 𝓝 x)
      (u : ∀ b, f b ∈ U) (_ : ∀ b, f b ∈ N),
      Bijective (readAt S f u ∘ v)) :
    Bijective (relaxH (pointAt S (mem_of_mem_nhds n)) ∘ v) := by
  constructor
  · intro a b e
    obtain ⟨W,op,hx,h,eq⟩ := diesAt n (v a) (v b) e
    obtain ⟨_,_,f,_,_,u,w,k⟩ := loc W (op.mem_nhds hx)
    refine k.1 ?_
    simp only [comp_apply, ← readAt_relax h f w,eq]
  · intro c
    obtain ⟨W,op,hx,b,rfl⟩ := extendAt c
    obtain ⟨_,_,f,hf,fn,u,w,k⟩ := loc W (op.mem_nhds hx)
    obtain ⟨a,eq⟩ := k.2 (readAt S f w b)
    exact ⟨a,hs.point_eq (mem_of_mem_nhds n) hx f hf fn u w _ b eq⟩

end Around
end Zone

open Analytic Zone

variable [Plots X] {r : ℕ}

lemma PureSupport.around (p : PureSupport r S) : Around S :=
  ⟨p.closed,p.regular.metrizable⟩

/-- An open with normal coordinates. -/
structure CoordPatch (r : ℕ) (S : Set X) where
  U : Set X
  op : IsOpen U
  z : X → Cn r
  norm (x : X) : x ∈ U → NormalCoord S x z

lemma NormalCoord.patch {z : X → Cn r} (h : NormalCoord S x z) :
    ∃ c : CoordPatch r S, x ∈ c.U ∧ c.z = z := by
  obtain ⟨U,k,op,hx⟩ := mem_nhds_iff.mp h.eventually
  exact ⟨⟨U,op,z,fun _ => @k _⟩,hx,rfl⟩

lemma PureSupport.patch (p : PureSupport r S) (hx : x ∈ S) :
    ∃ c : CoordPatch r S, x ∈ c.U :=
  let ⟨_,h⟩ := p.normal x hx
  h.patch.imp (fun _ => And.left)

namespace CoordPatch

open StdTheta

variable (c : CoordPatch r S)

lemma zero_iff (hx : x ∈ c.U) : x ∈ S ↔ c.z x = 0 :=
  (c.norm x hx).equations.self_of_nhds

def coord : C(c.U,Cn r) := ⟨fun x => c.z x,continuous_iff_continuousAt.mpr fun x =>
  ((c.norm x x.2).holAt.continuousAt).comp continuous_subtype_val.continuousAt⟩

lemma maps : MapsTo c.coord (subVal c.U ⁻¹' Sᶜ) (punct r) :=
  fun y hy e => hy ((c.zero_iff y.2).mpr e)

variable (p : PureSupport r S)

def cl (c : CoordPatch r S) (p : PureSupport r S) :
    subH R (punct r) i →ₗ[R] H R (suppAt S c.U) i :=
  (LinearEquiv.ofBijective _ (p.around.bijAt c.op i)).symm.toLinearMap ∘ₗ
    subPull R _ c.maps i

lemma readOpen_cl (a : subH R (punct r) i) :
    readOpen R S c.U i (c.cl p a) = subPull R _ c.maps i a :=
  (LinearEquiv.ofBijective _ (p.around.bijAt c.op i)).apply_symm_apply _

lemma read_cl (f : C(Y, X)) (u : ∀ y, f y ∈ c.U)
    (g : C(Y, Cn r)) (eq : ∀ y, c.z (f y) = g y)
    (m : MapsTo g (f ⁻¹' Sᶜ) (punct r)) (a : subH R (punct r) i) :
    readAt S f u (c.cl p a) = subPull R g m i a := by
  let j : C(Y,c.U) := ⟨_,f.continuous.subtype_mk u⟩
  obtain rfl : g = c.coord.comp j := (ContinuousMap.ext eq).symm
  rw [← readAt_sub (subVal c.U) f j (fun y => y.2) u rfl,
    ← readOpen,readOpen_cl,subPull_comp_apply]

/-- A box and its middle slice. -/
structure Box (c : CoordPatch r S) (x : X) where
  D : Set (Cn r)
  nh : D ∈ 𝓝 (0 : Cn r)
  opD : IsOpen D
  T : Set S
  contract : ContractibleSpace T
  t : T
  f : C(D × T,X)
  emb : IsEmbedding f
  range_nh : range f ∈ 𝓝 x
  inU : ∀ a, f a ∈ c.U
  coord : ∀ a, c.z (f a) = a.1.val
  σ : Cn r → X
  zero : σ 0 = x
  hol : HolAt σ 0
  slice (v : D) : σ v = f (v,t)

include p in
lemma box (hx : x ∈ S) (xu : x ∈ c.U) (W : Set X) (hW : W ∈ 𝓝 x) :
    ∃ b : Box c x, ∀ a, b.f a ∈ W := by
  obtain ⟨g,h,_⟩ := (c.norm x xu).split (x := (⟨x,hx⟩ : S))
  obtain ⟨e,ex,eq⟩ := h.exists_chart
  change x ∈ e.source at ex
  have ex0 : e x = (0,g x) := by simp only [eq,(c.zero_iff xu).mp hx]
  have tgt : (0,g x) ∈ e.target := ex0 ▸ e.map_source ex
  have zero : e.symm (0,g x) = x := ex0 ▸ e.left_inv ex
  have hn : e.symm ⁻¹' (c.U ∩ W) ∈ 𝓝 (0,g x) := (e.symm.continuousAt tgt)
    (by rw [zero]; exact Filter.inter_mem (c.op.mem_nhds xu) hW)
  obtain ⟨V,hV,T',hT',sub⟩ := mem_nhds_prod_iff.mp
    (Filter.inter_mem (e.open_target.mem_nhds tgt) hn)
  have := p.regular_sub.slc
  obtain ⟨T,⟨hT,hc⟩,tt⟩ := (contractible_basis (g x)).mem_iff.mp hT'
  let D := interior V
  have nh : D ∈ 𝓝 (0 : Cn r) := interior_mem_nhds.mpr hV
  let j : D × T → Cn r × S := Prod.map Subtype.val Subtype.val
  have hj (a) : j a ∈ e.target ∩ e.symm ⁻¹' (c.U ∩ W) :=
    sub ⟨interior_subset a.1.2,tt a.2.2⟩
  have ji : IsEmbedding (fun a => (⟨_,(hj a).1⟩ : e.target)) :=
    (IsEmbedding.of_comp_iff .subtypeVal).mp
      (show IsEmbedding j from IsEmbedding.subtypeVal.prodMap .subtypeVal)
  have fi : IsEmbedding (e.symm ∘ j) :=
    IsEmbedding.subtypeVal.comp
      (e.symm.toOpenPartialHomeomorph.toHomeomorphSourceTarget.isEmbedding.comp ji)
  refine ⟨⟨D,nh,isOpen_interior,T,hc,⟨_,mem_of_mem_nhds hT⟩,
    ⟨_,fi.continuous⟩,fi,?_,fun a => (hj a).2.1,?_,fun v => e.symm (v,g x),zero,
    (e.symm.regAt tgt).comp (f := fun v => (v,g x)) (regAt_id.prodMk regAt_const),
    fun _ => rfl⟩,fun a => (hj a).2.2⟩
  · have m : e ⁻¹' (D ×ˢ T) ∈ 𝓝 x :=
      (e.continuousAt ex) (by rw [ex0]; exact prod_mem_nhds nh hT)
    filter_upwards [m, e.open_source.mem_nhds ex] with y hy hs
    exact ⟨(⟨_,hy.1⟩,⟨_,hy.2⟩),e.left_inv hs⟩
  · intro a
    have h := e.right_inv (hj a).1
    rw [eq] at h
    exact (Prod.ext_iff.mp h).1

namespace Box

variable {c} (b : Box c x)

/-- Punctured box. -/
abbrev punctB (b : Box c x) : Set (b.D × b.T) := b.f ⁻¹' Sᶜ

abbrev punctD (b : Box c x) : Set b.D := subVal b.D ⁻¹' punct r

lemma punct_eq : b.punctB =
    (ContinuousMap.fst : C(b.D × b.T, b.D)) ⁻¹' b.punctD :=
  Set.ext fun a => not_congr ((c.zero_iff (b.inU a)).trans (by rw [b.coord]; rfl))

lemma fst : MapsTo (ContinuousMap.fst : C(b.D × b.T, b.D)) b.punctB b.punctD :=
  b.punct_eq.le

lemma bij_fst (i : ℤ) : Bijective (subPull R .fst b.fst i) := by
  have := b.contract
  have aux (U : Set (b.D × b.T)) (e : U = (ContinuousMap.fst : C(b.D × b.T,b.D)) ⁻¹' b.punctD) :
      Bijective (subPull R .fst
        (show MapsTo (ContinuousMap.fst : C(b.D × b.T,b.D)) U b.punctD from e.le) i) := by
    subst U
    exact subPull_bijective_triv R .fst (.refl (b.D × b.T)) (fun _ => rfl) b.punctD i
  exact aux _ b.punct_eq

lemma bij_D (i : ℤ) :
    Bijective (subPull R (subVal b.D) (mapsTo_preimage _ (punct r)) i) :=
  (NearSupp.of_subset isOpen_compl_singleton b.opD
    (by rw [compl_compl]; exact singleton_subset_iff.mpr (mem_of_mem_nhds b.nh))).bijective R i

lemma bij_read_cl (i : ℤ) :
    Bijective (readAt S b.f b.inU ∘ c.cl (R := R) (i := i) p) := by
  have eq : readAt S b.f b.inU ∘ c.cl p =
      subPull R .fst b.fst i ∘ subPull R (subVal b.D) (mapsTo_preimage _ (punct r)) i := by
    funext a
    rw [comp_apply,comp_apply,subPull_comp_apply]
    exact c.read_cl p b.f b.inU _ b.coord _ a
  rw [eq]
  exact (b.bij_fst i).comp (b.bij_D i)

def central (b : Box c x) : C(b.D,b.D × b.T) :=
  .prodMk (.id _) (.const _ b.t)

lemma central_mem : MapsTo b.central b.punctD b.punctB :=
  fun _ hx => b.punct_eq.ge hx

lemma central_inj (i : ℤ) : Injective (subPull R b.central b.central_mem i) := by
  have eq (a) : subPull R b.central b.central_mem i (subPull R .fst b.fst i a) = a :=
    (subPull_comp_apply ..).trans (DFunLike.congr_fun (subPull_id ..) a)
  intro a a' e
  obtain ⟨_,rfl⟩ := (b.bij_fst i).2 a
  obtain ⟨_,rfl⟩ := (b.bij_fst i).2 a'
  rw [eq,eq] at e
  rw [e]

/-- The reading in any patch, restricted to the central slice, gives
back the input under open excision. -/
lemma central_read (hx : x ∈ S) (xu : x ∈ c.U) (d : CoordPatch r S) (xv : x ∈ d.U)
    (v : ∀ y, b.f y ∈ d.U)
    (a : subH R (punct r) i) :
    subPull R b.central b.central_mem i (readAt S b.f v (d.cl p a)) =
      subPull R (subVal b.D) (mapsTo_preimage _ _) i a := by
  let g := d.coord.comp ⟨_,b.f.continuous.subtype_mk v⟩
  have m : MapsTo g b.punctB (punct r) := fun y hy => d.maps (x := ⟨_,v y⟩) hy
  rw [d.read_cl p b.f v g (fun _ => rfl) m,subPull_comp_apply]
  symm
  refine NormalTransport.subPull_slice b.hol (show b.σ 0 ∈ S by rwa [b.zero])
    (z := c.z) (w := d.z) (by rw [b.zero]; exact c.norm _ xu)
    (by rw [b.zero]; exact d.norm _ xv) ?_ _ ?_ _ a
  · filter_upwards [b.nh] with z hz
    rw [comp_apply,b.slice (⟨_,hz⟩ : b.D)]
    exact b.coord _
  · intro z
    rw [b.slice]
    rfl

end Box

lemma stalk_bij (hx : x ∈ S) (xu : x ∈ c.U) (i : ℤ) :
    Bijective (relaxH (pointAt S xu) ∘ c.cl (R := R) (i := i) p) := by
  apply p.around.point_bij (c.op.mem_nhds xu)
  intro N n
  obtain ⟨b,hn⟩ := c.box p hx xu N n
  exact ⟨_,_,b.f,b.emb,b.range_nh,b.inU,hn,b.bij_read_cl p i⟩

lemma stalk_eq (hx : x ∈ S) (xu : x ∈ c.U) (d : CoordPatch r S) (xv : x ∈ d.U)
    (a : subH R (punct r) i) :
    relaxH (pointAt S xu) (c.cl p a) = relaxH (pointAt S xv) (d.cl p a) := by
  obtain ⟨b,v⟩ := c.box p hx xu d.U (d.op.mem_nhds xv)
  apply p.around.point_eq xu xv b.f b.emb b.range_nh b.inU v
  apply b.central_inj
  rw [b.central_read p hx xu c xu,b.central_read p hx xu d xv]

end CoordPatch

namespace PureSupport

open StdTheta

variable (p : PureSupport r S)

lemma exists_stalkIso (x : S) (i : ℤ) :
    ∃ e : subH R (punct r) i ≃ₗ[R] H R (suppAt S {x.val}) i,
      ∀ (c : CoordPatch r S) (h : x.val ∈ c.U) a,
        relaxH (pointAt S h) (c.cl p a) = e a :=
  let ⟨c,h⟩ := p.patch x.property
  ⟨LinearEquiv.ofBijective (relaxH (pointAt S h) ∘ₗ c.cl p) (c.stalk_bij p x.property h i),
    fun d hd a => d.stalk_eq p x.property hd c h a⟩

/-- Canonical identification of the stalk with supported
cohomology of the normal space. -/
def stalkIso (p : PureSupport r S) (x : S) (i : ℤ) :
    subH R (punct r) i ≃ₗ[R] H R (suppAt S {x.val}) i :=
  (p.exists_stalkIso x i).choose

lemma stalk_cl (x : S) (c : CoordPatch r S) (h : x.val ∈ c.U)
    (a : subH R (punct r) i) :
    relaxH (pointAt S h) (c.cl p a) = p.stalkIso x i a :=
  (p.exists_stalkIso x i).choose_spec c h a

end PureSupport
end OAI.NumberTheory.Transcendence.Betti
