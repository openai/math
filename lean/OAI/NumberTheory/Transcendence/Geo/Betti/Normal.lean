module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Theta
public import OAI.NumberTheory.Transcendence.Geo.An.Immersion
import Mathlib.Topology.LocalAtTarget

/-!
# Normal coordinates

Geometric API for the setup of complex purity. Includes a splitting with
second factor equal to the actual support.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace OAI.NumberTheory.Transcendence.Betti

open Analytic

variable {X Y : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {x : X} {y : Y}
  {S S' : Set X} {T : Set Y}
  {r t : ℕ}

namespace NormalCoord

variable {z z' : X → Cn r}

lemma mk {p : X → Y}
    (h : HolIsoAt (fun x => (z x, p x)) x)
    (e : ∀ᶠ u in 𝓝 x, u ∈ S ↔ z u = 0) : NormalCoord S x z := by
  obtain ⟨f,hx,hf⟩ := h.exists_chart
  exact ⟨Y,_,_,f,hx,e.mono fun _ hu => ⟨by rw [hf],hu⟩⟩

lemma iso (hz : NormalCoord S x z) :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : Plots B) (p : X → B),
      HolIsoAt (fun x => (z x, p x)) x := by
  obtain ⟨B,_,_,f,hx,h⟩ := hz
  exact ⟨B,_,_,fun u => (f u).2,(f.holIsoAt hx).congr (h.mono fun _ hu => Prod.ext hu.1 rfl)⟩

lemma equations (hz : NormalCoord S x z) : ∀ᶠ u in 𝓝 x, u ∈ S ↔ z u = 0 := by
  obtain ⟨_,_,_,_,_,h⟩ := hz
  exact h.mono fun _ => And.right

lemma zero (hz : NormalCoord S x z) (hx : x ∈ S) : z x = 0 :=
  hz.equations.self_of_nhds.mp hx

lemma holAt (hz : NormalCoord S x z) : HolAt z x :=
  let ⟨_,_,_,_,h⟩ := hz.iso
  h.holAt.fst

lemma congr (hz : NormalCoord S x z) (h : z =ᶠ[𝓝 x] z') : NormalCoord S x z' := by
  obtain ⟨B,_,_,f,hx,hf⟩ := hz
  refine ⟨B,_,_,f,hx,?_⟩
  filter_upwards [hf,h] with _ e e' using e' ▸ e

lemma congr_support (hz : NormalCoord S x z) (h : S =ᶠ[𝓝 x] S') :
    NormalCoord S' x z := by
  obtain ⟨_,_,_,_,e⟩ := hz.iso
  apply mk e
  filter_upwards [hz.equations,h] with _ a b using (Iff.of_eq b).symm.trans a

lemma eventually (hz : NormalCoord S x z) :
    ∀ᶠ u in 𝓝 x, NormalCoord S u z := by
  obtain ⟨_,_,_,_,e⟩ := hz.iso
  filter_upwards [e.eventually,eventually_eventually_nhds.mpr hz.equations] with _ using mk

lemma preimage {f : Y → X} (hz : NormalCoord S (f y) z)
    (hf : HolIsoAt f y) : NormalCoord (f ⁻¹' S) y (z ∘ f) := by
  obtain ⟨_,_,_,_,e⟩ := hz.iso
  exact mk (e.comp hf) (hf.holAt.continuousAt.eventually hz.equations)

lemma split {x : S} (hz : NormalCoord S x z) :
    ∃ p : X → S, HolIsoAt (fun u : X => (z u, p u)) x.val ∧
      ∀ᶠ u : S in 𝓝 x, p u.val = u := by
  classical
  obtain ⟨B,_,_,p,hp⟩ := hz.iso
  let f (u : S) := p u
  have hf : HolIsoAt f x := by
    obtain ⟨g,hg,l,rg⟩ := hp.exists_inverse
    have h : ((0 : Cn r), f x) = (z x,p x) := Prod.ext (hz.zero x.property).symm rfl
    have tt : Tendsto (fun b => ((0 : Cn r), b)) (𝓝 (f x)) (𝓝 (z x,p x)) :=
      h ▸ (continuous_const.prodMk continuous_id).continuousAt
    have tt' : Tendsto g (𝓝 (z x,p x)) (𝓝 x.val) := by
      simpa only [show g (z x,p x) = x.val from l.self_of_nhds] using hg.continuousAt.tendsto
    let k (b) := if hb : g (0,b) ∈ S then (⟨_,hb⟩ : S) else x
    have eq : ∀ᶠ b in 𝓝 (f x), (k b).val = g (0,b) := by
      filter_upwards [tt.eventually rg,(tt'.comp tt).eventually hz.equations] with _ e q
      dsimp at e q
      simp [k,q.mpr (Prod.ext_iff.mp e).1]
    have hreg : HolAt f x := hp.holAt.snd.comp regAt_subtype_val
    refine ⟨hreg,k,regAt_subtype.mpr ?_,?_,?_⟩
    · have hd : HolAt (fun b => ((0 : Cn r), b)) (f x) := regAt_const.prodMk regAt_id
      rw [← h] at hg
      exact (hg.comp (f := fun b => (0,b)) hd).congr (eq.mono fun _ => Eq.symm)
    · have v : Tendsto Subtype.val (𝓝 x) (𝓝 x.val) := continuous_subtype_val.continuousAt
      filter_upwards [v.eventually l,v.eventually hz.equations,hreg.continuousAt.eventually eq]
        with u e q he
      exact Subtype.ext (he.trans (by rw [← q.mp u.property]; exact e))
    · filter_upwards [eq,tt.eventually rg] with b he e
      exact (congrArg p he).trans (Prod.ext_iff.mp e).2
  obtain ⟨k,hk,l,_⟩ := hf.exists_symm
  exact ⟨k ∘ p, (HolIsoAt.id.prodMap hk).comp (f := fun u => (z u,p u)) hp,l⟩

lemma singleton (hz : HolIsoAt z x) (h : z x = 0) : NormalCoord {x} x z := by
  have iso : HolIsoAt (fun w => (w,(0 : Cn 0))) (z x) :=
    ⟨regAt_id.prodMk regAt_const,Prod.fst,regAt_fst,.rfl,
      .of_forall fun _ => Prod.ext rfl (Subsingleton.elim ..)⟩
  apply mk (iso.comp hz)
  obtain ⟨s,hs,i⟩ := hz.holImmersionAt.injOn
  filter_upwards [hs] with u hu
  rw [← h]
  exact ⟨congrArg z,i hu (mem_of_mem_nhds hs)⟩

lemma of_mem_nhds (h : S ∈ 𝓝 x) : NormalCoord S x (0 : X → Cn 0) :=
  mk (p := id) ⟨regAt_const.prodMk regAt_id,Prod.snd,regAt_snd,.rfl,
    .of_forall fun _ => Prod.ext (Subsingleton.elim ..) rfl⟩
    (mem_of_superset h fun _ hu => iff_of_true hu rfl)

lemma fst (hz : NormalCoord S x z) (y : Y) :
    NormalCoord (Prod.fst ⁻¹' S) (x,y) (z ∘ Prod.fst) := by
  obtain ⟨B,_,_,p,h⟩ := hz.iso
  have tt : Tendsto Prod.fst (𝓝 (x,y)) (𝓝 x) := continuousAt_fst
  have eq := tt.eventually hz.equations
  refine mk (p := Prod.map p id) ?_ eq
  let a := Homeomorph.prodAssoc (Cn r) B Y
  exact HolIsoAt.comp (f := Prod.map (fun x => (z x,p x)) id)
    (.ofHomeomorph a (regAt_fst.fst.prodMk (regAt_fst.snd.prodMk regAt_snd))
      ((regAt_fst.prodMk regAt_snd.fst).prodMk regAt_snd.snd))
    (h.prodMap .id)

lemma snd (hz : NormalCoord S x z) (y : Y) :
    NormalCoord (Prod.snd ⁻¹' S) (y,x) (z ∘ Prod.snd) :=
  (hz.fst y).preimage (f := Prod.swap) (y := (y,x)) (.ofHomeomorph (Homeomorph.prodComm Y X)
    (regAt_snd.prodMk regAt_fst) (regAt_snd.prodMk regAt_fst))

lemma prod {w : Y → Cn t} (hz : NormalCoord S x z) (hw : NormalCoord T y w)
    (L : (Cn r × Cn t) ≃L[ℂ] Cn (r+t)) :
    NormalCoord (S ×ˢ T) (x,y) (fun u => L (z u.1,w u.2)) := by
  obtain ⟨A,_,_,p,hp⟩ := hz.iso
  obtain ⟨B,_,_,q,hq⟩ := hw.iso
  apply mk (p := Prod.map p q)
  · let f := Prod.map (fun x => (z x,p x)) (fun y => (w y,q y))
    let g := Homeomorph.prodProdProdComm (Cn r) A (Cn t) B
    refine HolIsoAt.comp (f := g ∘ f)
      (((Chart.ofCLE L).holIsoAt trivial).prodMap .id) ?_
    refine HolIsoAt.comp (f := f) (.ofHomeomorph g ?_ ?_) (hp.prodMap hq) <;>
      exact (regAt_fst.fst.prodMk regAt_snd.fst).prodMk (regAt_fst.snd.prodMk regAt_snd.snd)
  · filter_upwards [(hz.fst y).equations,(hw.snd x).equations] with u e e'
    rw [L.map_eq_zero_iff,Prod.ext_iff]
    exact and_congr e e'

lemma diagonal (hz : HolIsoAt z x) :
    NormalCoord (diagonal X) (x,x) (fun u => z u.2 - z u.1) := by
  apply mk (p := z ∘ Prod.fst)
  · have iso : HolIsoAt (fun p : Cn r × Cn r => (p.2 - p.1,p.1)) (z x,z x) :=
      ⟨(regAt_snd.sub regAt_fst).prodMk regAt_fst, fun q => (q.2,q.1+q.2),
        regAt_snd.prodMk (regAt_fst.add regAt_snd), .of_forall fun _ => by simp,
        .of_forall fun _ => by simp⟩
    exact iso.comp (f := Prod.map z z) (hz.prodMap hz)
  · obtain ⟨s,hs,i⟩ := hz.holImmersionAt.injOn
    filter_upwards [prod_mem_nhds hs hs] with u hu
    rw [sub_eq_zero,eq_comm]
    exact ⟨congrArg z,i hu.1 hu.2⟩

end NormalCoord

lemma exists_centered (h : HasDim x r) :
    ∃ z : X → Cn r, HolIsoAt z x ∧ z x = 0 := by
  obtain ⟨e,hx⟩ := h
  have iso := HolIsoAt.ofHomeomorph (x := e x) (Homeomorph.subRight (e x))
    (regAt_id.sub regAt_const) (regAt_id.add regAt_const)
  exact ⟨_,iso.comp (e.holIsoAt hx),sub_self _⟩

lemma exists_append (r t : ℕ) : Nonempty ((Cn r × Cn t) ≃L[ℂ] Cn (r+t)) :=
  (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (by simp [Cn,Module.finrank_prod])).map LinearEquiv.toContinuousLinearEquiv

namespace PureNormal

lemma singleton (h : HasDim x r) : PureNormal r ({x} : Set X) := by
  rintro _ rfl
  obtain ⟨_,hz,e⟩ := exists_centered h
  exact ⟨_,.singleton hz e⟩

lemma diagonal (h : PureDim X r) : PureNormal r (diagonal X) := by
  rintro ⟨x,y⟩ (he : x=y)
  subst y
  obtain ⟨e,hx⟩ := h x
  exact ⟨_,.diagonal (e.holIsoAt hx)⟩

lemma isOpen (h : IsOpen S) : PureNormal 0 S :=
  fun _ hx => ⟨_, .of_mem_nhds (h.mem_nhds hx)⟩

lemma prod (hs : PureNormal r S) (ht : PureNormal t T) : PureNormal (r+t) (S ×ˢ T) :=
  fun _ hu =>
    let ⟨_,hz⟩ := hs _ hu.1
    let ⟨_,hw⟩ := ht _ hu.2
    ⟨_,hz.prod hw (exists_append ..).some⟩

lemma transverse (ht : PureNormal r T) {f : C(X, Y)}
    (hf : f ⁻¹' T = S) (h : ∀ x ∈ S, HolIsoAt f x) :
    Transverse r S T f := by
  subst S
  exact ⟨rfl,fun x hx => (ht (f x) hx).imp fun _ hz => ⟨hz,hz.preimage (h x hx)⟩⟩

lemma transverse_subVal (hs : PureNormal r S) {U : Set X} (hU : IsOpen U) :
    Transverse r (subVal U ⁻¹' S) S (subVal U) :=
  hs.transverse rfl fun x _ => .subtype_val (hU.mem_nhds x.2)

lemma transverse_fst (hs : PureNormal r S) :
    Transverse r ((Prod.fst : X × Y → X) ⁻¹' S) S .fst :=
  ⟨rfl,fun u hu => (hs u.1 hu).imp fun _ hz => ⟨hz,hz.fst u.2⟩⟩

lemma transverse_snd (hs : PureNormal r S) :
    Transverse r ((Prod.snd : Y × X → X) ⁻¹' S) S .snd :=
  ⟨rfl,fun u hu => (hs u.2 hu).imp fun _ hz => ⟨hz,hz.snd u.1⟩⟩

lemma transverse_swap {U : Set (X × Y)} {V : Set (Y × X)} (h : PureNormal r U)
    (he : Prod.swap ⁻¹' U = V) : Transverse r V U ⟨Prod.swap, by fun_prop⟩ :=
  h.transverse he fun _ _ => .ofHomeomorph (Homeomorph.prodComm _ _)
    (regAt_snd.prodMk regAt_fst) (regAt_snd.prodMk regAt_fst)

end PureNormal

namespace Transverse

lemma normal {f : C(X, Y)} (hf : Transverse r S T f) : PureNormal r S :=
  fun _ hx =>
    let ⟨_,_,h⟩ := hf.coord _ hx
    ⟨_,h⟩

lemma to_diagonal (h : HasDim x r) :
    Transverse r {x} (diagonal X) (.prodMk (.const X x) (.id X)) := by
  refine ⟨Set.ext fun _ => eq_comm, ?_⟩
  intro y hy
  obtain rfl : y = x := hy
  obtain ⟨z,hz,e⟩ := exists_centered h
  refine ⟨_,.diagonal hz,(NormalCoord.singleton hz e).congr ?_⟩
  exact .of_forall fun u => show z u = z u - z y by rw [e,sub_zero]

lemma prod {V W : Type} [TopologicalSpace V] [Plots V] [TopologicalSpace W] [Plots W]
    {A : Set V} {B : Set W}
    {f : C(X, Y)} {g : C(V, W)} (hf : Transverse r S T f) (hg : Transverse t A B g) :
    Transverse (r+t) (S ×ˢ A) (T ×ˢ B) (f.prodMap g) :=
  ⟨congrArg₂ (· ×ˢ ·) hf.preimage hg.preimage,fun _ hu =>
    let ⟨_,hz,hz'⟩ := hf.coord _ hu.1
    let ⟨_,hw,hw'⟩ := hg.coord _ hu.2
    let ⟨L⟩ := exists_append r t
    ⟨_,hz.prod hw L,hz'.prod hw' L⟩⟩

end Transverse

section
omit [Plots X]
variable (X)
def diagonalHomeomorph : X ≃ₜ diagonal X where
  toFun x := ⟨(x,x),rfl⟩
  invFun u := u.val.1
  left_inv _ := rfl
  right_inv u := Subtype.ext (Prod.ext rfl u.property)
end

namespace PureSupport

lemma singleton (hX : BettiRegular X) (h : HasDim x r) :
    PureSupport r ({x} : Set X) := by
  have := hX.t2
  exact ⟨hX,.discrete,isClosed_singleton,.singleton h⟩

lemma standard (r : ℕ) : PureSupport r ({0} : Set (Cn r)) :=
  .singleton .normed (pureDim_cn r 0)

lemma diagonal (hX : BettiRegular X) (h : PureDim X r) :
    PureSupport r (diagonal X) := by
  have := hX.t2
  exact ⟨hX.prod hX,hX.homeomorph (diagonalHomeomorph X),isClosed_diagonal,.diagonal h⟩

lemma clopen (hX : BettiRegular X) (h : IsClopen S) : PureSupport 0 S :=
  ⟨hX,hX.isOpen h.isOpen,h.isClosed,.isOpen h.isOpen⟩

lemma prod (hs : PureSupport r S) (ht : PureSupport t T) : PureSupport (r+t) (S ×ˢ T) :=
  ⟨hs.regular.prod ht.regular,(hs.regular_sub.prod ht.regular_sub).homeomorph
    (Homeomorph.Set.prod S T).symm,hs.closed.prod ht.closed,hs.normal.prod ht.normal⟩

lemma fst (hs : PureSupport r S) (hY : BettiRegular Y) :
    PureSupport r ((Prod.fst : X × Y → X) ⁻¹' S) := by
  rw [← prod_univ]
  exact hs.prod (.clopen hY isClopen_univ)

lemma snd (hs : PureSupport r S) (hY : BettiRegular Y) :
    PureSupport r ((Prod.snd : Y × X → X) ⁻¹' S) := by
  rw [← univ_prod]
  simpa only [zero_add] using (clopen hY isClopen_univ).prod hs

lemma preimage (ht : PureSupport r T) {f : C(X, Y)} (hf : IsOpenEmbedding f)
    (h : ∀ x ∈ f ⁻¹' T, HolIsoAt f x) : PureSupport r (f ⁻¹' T) :=
  ⟨ht.regular.of_isOpenEmbedding hf,
    ht.regular_sub.of_isOpenEmbedding (hf.restrictPreimage T),
    ht.closed.preimage f.continuous,(ht.normal.transverse rfl h).normal⟩

lemma subtype (hs : PureSupport r S) {U : Set X} (hU : IsOpen U) :
    PureSupport r (subVal U ⁻¹' S) :=
  hs.preimage hU.isOpenEmbedding_subtypeVal fun x _ => .subtype_val (hU.mem_nhds x.2)

end PureSupport

end OAI.NumberTheory.Transcendence.Betti
