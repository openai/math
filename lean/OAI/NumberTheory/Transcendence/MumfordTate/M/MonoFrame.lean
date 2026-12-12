module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoPanel
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoTamePL
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamSlice

/-!
# A frame representing packet support classes by a cube

This works also over families. Evaluation and base change compatibility
are for transporting these classes along the measuring curve.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open Set Function Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily

open Betti

variable {F : Farm} {S T : Scheme.{0}}

section

variable (G : TameFamily F)

/-- Boundary of a good fiber. -/
abbrev outer (a : G.good) : Set (G.Y a) := (G.packet.core a)ᶜ

/-- Model of an algebraic slice including boundary cube data. -/
structure Frame (K : Cube (Fin F.n) ⥤ SFT T) where
  slice : G.Slice (K.obj Cube.empty)
  cube : slice.IsCube K
  panel : Cube.Panel K

end

variable {G : TameFamily F} {a b : G.good}

namespace Slice

variable {X : SFT T} (A : G.Slice X)

def allMap : C(X.X.pt ℂ,G.total) :=
  ⟨fun x => ⟨A.map.pt x,Subsingleton.elim ..⟩, A.map.continuous_pt.subtype_mk _⟩

lemma mem_locus (U : F.X.X.Opens) (x : X.X.pt ℂ) :
    A.allMap x ∈ G.locus U ↔ A.p x.support ∈ U :=
  G.mem_locus U _

def point {t : T.pt ℂ} (h : A.g t = a) : C(X.pt t,G.Y a) :=
  subMap A.allMap (by subst a; exact (A.bij t).mapsTo)

open Limits

lemma homeo {t : T.pt ℂ} (h : A.g t = a) : IsHomeomorph (A.point h) := by
  have : IsClosedImmersion (prod.lift X.π A.p) := A.closed
  let k (y : G.Y a) := (t,G.p.hom.pt y.1.1)
  have ck : Continuous k :=
    continuous_const.prodMk (G.p.hom.continuous_pt.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have e : k ∘ A.point h = Scheme.pt.prodHomeomorph T F.X.X ∘
      (prod.lift X.π A.p).pt ∘ Subtype.val := by
    funext x
    change (t,G.p.hom.pt (A.map.pt x.1)) =
      (Scheme.Hom.pt prod.fst _, Scheme.Hom.pt prod.snd _)
    rw [comp_apply, ← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp,
      prod.lift_fst, prod.lift_snd]
    exact Prod.ext x.2.symm rfl
  have i : IsEmbedding (A.point h) := IsEmbedding.of_comp (A.point h).continuous ck (by
    rw [e]
    exact (Homeomorph.isEmbedding _).comp
      ((prod.lift X.π A.p).isEmbedding_pt.comp .subtypeVal))
  rw [isHomeomorph_iff_isEmbedding_surjective]
  subst a
  exact ⟨i,fun y => by
    obtain ⟨x,hx,e⟩ := (A.bij t).surjOn y.2
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩⟩

end Slice

/-! ### Pulling back a class with supports -/

namespace Edge

variable {D X E Y Z : Type} [TopologicalSpace D] [TopologicalSpace X]
    [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace Z]
    (R : Type) [Ring R] (i : ℤ)
    (d : C(D,X)) (f : C(X,Y)) {s : Set Y}

def bd (h : MapsTo f (range d) s) : C(D,s) :=
  ⟨fun x => ⟨_, h (mem_range_self x)⟩, by fun_prop⟩

def pull (h : MapsTo f (range d) s) : subH R s i →ₗ[R] relCohom R d i :=
  relPullH R _ _ f (bd d f h) rfl i

lemma bd_homeo (h : MapsTo f (range d) s) (hd : IsEmbedding d)
    (hf : IsHomeomorph f) (r : f ⁻¹' s = range d) :
    IsHomeomorph (bd d f h) := by
  rw [isHomeomorph_iff_isEmbedding_surjective]
  refine ⟨(IsEmbedding.of_comp_iff .subtypeVal).mp ?_,fun y => ?_⟩
  · change IsEmbedding (f ∘ d)
    exact hf.isEmbedding.comp hd
  · obtain ⟨x,hx⟩ := hf.surjective y.1
    obtain ⟨z,rfl⟩ := r.le (mem_preimage.mpr (hx.symm ▸ y.2))
    exact ⟨z,Subtype.ext hx⟩

lemma pull_bijective (h : MapsTo f (range d) s) (hd : IsEmbedding d)
    (hf : IsHomeomorph f) (r : f ⁻¹' s = range d) :
    Bijective (pull R i d f h) :=
  relPullH_bijective R _ _ _ _ _ (pullH_bijective _ _ hf)
    (pullH_bijective _ _ (bd_homeo d f h hd hf r)) i

variable {i}

lemma rel_pull (e : C(E,Z)) (g : C(Z,X)) (k : C(E,D)) (w : g.comp e = d.comp k)
    (h : MapsTo f (range d) s) (p : C(Z,Y)) (hp : MapsTo p (range e) s)
    (eq : f.comp g = p) (x : subH R s i) :
    relPullH R e d g k w i (pull R i d f h x) = pull R i e p hp x := by
  subst p
  have : (bd d f h).comp k = bd e (f.comp g) hp :=
    ContinuousMap.ext fun z => Subtype.ext
      (congrArg (fun a : C(E,X) => f (a z)) w.symm)
  erw [pull,pull,relPullH_comp_apply]
  simp only [this]

lemma pull_sub {t : Set Z} (h : MapsTo f (range d) s)
    (g : C(Y,Z)) (m : MapsTo g s t) (p : C(X,Z)) (hp : MapsTo p (range d) t)
    (eq : g.comp f = p) (x : subH R t i) :
    pull R i d f h (subPull R g m i x) = pull R i d p hp x := by
  subst p
  erw [pull,subPull_def,relPullH_comp_apply]
  rfl

end Edge

/-! ### Frame coding -/

variable {J : Cube (Fin F.n) ⥤ SFT S} {K : Cube (Fin F.n) ⥤ SFT T} {u : S ⟶ T}

namespace Frame

variable (M : Frame G K)

abbrev g := M.slice.g
abbrev main (_ : Frame G K) := K.obj Cube.empty
abbrev j : M.panel.D ⟶ M.main := M.panel.j

lemma range_j (x : M.main.X) :
    x ∈ range M.j.hom ↔ M.slice.p x ∉ F.W := by
  rw [j, M.panel.range_eq, mem_iUnion, F.memW]
  push Not
  exact exists_congr fun i => by
    rw [M.cube.range,Slice.D,Scheme.IdealSheafData.support_comap]
    rfl

variable {t : T.pt ℂ} (h : M.g t = a)

abbrev point : C(M.main.pt t,G.Y a) := M.slice.point h

lemma range_bd :
    M.point h ⁻¹' G.outer a = range (M.j.an t) := by
  ext x
  rw [M.j.range_an,SFT.mem_anSet,M.range_j]
  exact not_congr (M.slice.mem_locus F.W x.1)

lemma maps_bd : MapsTo (M.point h) (range (M.j.an t)) (G.outer a) :=
  (M.range_bd h).ge

abbrev bd : C(M.panel.D.pt t,G.outer a) := Edge.bd _ _ (M.maps_bd h)

lemma bd_homeo : IsHomeomorph (M.bd h) :=
  Edge.bd_homeo _ _ (M.maps_bd h) (M.j.isEmbedding_an t) (M.slice.homeo h) (M.range_bd h)

variable (R : Type) [Ring R] (i : ℤ)

/-- Encode a fiber support class in the cube. -/
def code : subH R (G.outer a) i →ₗ[R] (Cube.cell K).HB t R i :=
  M.panel.pack R i t ∘ₗ Edge.pull R i _ _ (M.maps_bd h)

lemma code_bijective [Cube.BettiPair] {k : Type} [Field k]
    {L : Cube (Fin F.n) ⥤ SchFT k} (N : Frame G L)
    {t : (Sp k).pt ℂ} (h : N.g t = a) :
    Bijective (N.code h R i) := by
  rw [code,LinearMap.coe_comp]
  exact (N.panel.pack_bijective R i t N.cube.cartesian
    (fun _ => N.cube.closed _)).comp
    (Edge.pull_bijective _ _ _ _ _ (N.j.isEmbedding_an t) (N.slice.homeo h) (N.range_bd h))

lemma origin_code (x) :
    Cell.singleB t R i _ (Cell.pullB t R i (Cube.fromOrigin K) (M.code h R i x)) =
      pullH R (M.point h) i (πH R _ i x) := by
  erw [code,LinearMap.comp_apply,M.panel.origin_pack,Edge.pull,πH_relPullH]

def bc (c : SFT.CartNat u J K) : Frame G J where
  slice := M.slice.baseChange (c.app Cube.empty)
  cube := M.cube.baseChange c
  panel := M.panel.bc c

lemma g_bc {c : SFT.CartNat u J K} {s : S.pt ℂ}
    (h' : u.pt s = t) : (M.bc c).g s = M.g t :=
  congrArg M.g h'

lemma pullB_code (c : SFT.CartNat u J K) {s : S.pt ℂ} (h' : u.pt s = t) (x) :
    (Cube.along c).pullB R i h' (M.code h R i x) =
      (M.bc c).code ((M.g_bc h').trans h) R i x := by
  rw [code,LinearMap.comp_apply,M.panel.pullB_pack]
  refine congrArg ((M.panel.bc c).pack R i s) (Edge.rel_pull R _ _ _ _ _ _ _ _
    ((M.bc c).maps_bd ((M.g_bc h').trans h)) ?_ x)
  exact ContinuousMap.ext fun z => Subtype.ext (Subtype.ext (Scheme.pt.pt_comp ..).symm)

end Frame

lemma route_outer (p : Path a b) :
    MapsTo (G.packet.route p) (G.outer b) (G.outer a) :=
  fun _ => (not_congr (G.packet.route_mem p _)).mpr

namespace Frame

open scoped unitInterval

variable (M : Frame G K) (R : Type) [Ring R] (i : ℤ)

/-- The two endpoint codes across a path are obtained from a single
cube class on the probe. -/
lemma horizontal (e : C(I,T.pt ℂ)) (p : Path a b) (eq : ∀ z, M.g (e z) = p z)
    {t t' : T.pt ℂ} (h : M.g t = a) (h' : M.g t' = b)
    (l : e 0 = t) (r : e 1 = t')
    (x : subH R (G.outer a) i) :
    ∃ y,
      (Cube.cell K).evB R i e 0 l y = M.code h R i x ∧
      (Cube.cell K).evB R i e 1 r y =
        M.code h' R i (subPull R _ (route_outer p) i x) := by
  let D := SFT.anProbe e
  have hval : Continuous (fun z : D.obj M.main => z.val) := continuous_subtype_val
  let q : C(D.obj M.main,G.packet.probe p.toContinuousMap) :=
    ⟨fun z => ⟨(M.slice.allMap z.1.1,z.1.2),
      (M.point (eq z.1.2) ⟨_,z.2⟩).2⟩, by
      exact ((M.slice.allMap.continuous.comp hval.fst).prodMk hval.snd).subtype_mk _⟩
  let f := (G.packet.back p).map.comp q
  have mf : MapsTo f (range (D.map M.j).hom) (G.outer a) := by
    rintro _ ⟨z,rfl⟩
    exact (not_congr ((G.packet.back p).mem_map (q ((D.map M.j).hom z)))).mpr
      (M.maps_bd (eq z.1.2) (mem_range_self (⟨_,z.2⟩ : M.panel.D.pt (e z.1.2))))
  refine ⟨M.panel.packS R i (SFT.anProbe e) (Edge.pull R i _ _ mf x), ?_, ?_⟩
  · rw [M.panel.evB_packS, code,LinearMap.comp_apply]
    refine congrArg (M.panel.pack R i t) (Edge.rel_pull R _ _ _ _ _ _ mf _ (M.maps_bd h) ?_ x)
    exact ContinuousMap.ext fun z => (G.packet.back p).left (M.point h z)
  · have m : MapsTo ((G.packet.route p).comp (M.point h'))
        (range (M.j.an t')) (G.outer a) :=
      (route_outer p).comp (M.maps_bd h')
    rw [M.panel.evB_packS, code,LinearMap.comp_apply]
    exact congrArg (M.panel.pack R i t')
      ((Edge.rel_pull R _ _ _ _ _ _ mf _ m rfl x).trans
       (Edge.pull_sub R _ _ _ _ _ _ m rfl x).symm)

end Frame

end OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily
