module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Theta
public import OAI.NumberTheory.Transcendence.Geo.Betti.ThetaCoeff
public import OAI.NumberTheory.Transcendence.Geo.Betti.Tautness
import OAI.NumberTheory.Transcendence.Geo.Betti.Units

/-!
# Purity specification

`Purity` is the assembly node (extending `ThetaPurity` and `Tautness`).
Clients can assume it for the Thom isomorphism of closed supports
with complex normal coordinates, including non-manifold contexts.

Use `PureSupport` as receiver for the API.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace OAI.NumberTheory.Transcendence.Betti

open Analytic

class ThetaPurity : Prop where
  exists_theta (R : Type) [CommRing R]
    {X : Type} [TopologicalSpace X] [Plots X] {r : ℕ} {S : Set X}
    (hs : PureSupport r S) :
    ∃ c : subH R Sᶜ (2*r), IsTheta r S c
  detected {R X : Type} [CommRing R] [TopologicalSpace X] [Plots X]
    {r : ℕ} {S : Set X} (hs : PureSupport r S)
    {a b : subH R Sᶜ (2*r)}
    (h : ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      subPull R (subVal U) (mapsTo_preimage _ Sᶜ) _ a =
        subPull R (subVal U) (mapsTo_preimage _ Sᶜ) _ b) :
    a = b

class Purity : Prop extends ThetaPurity, Tautness where
  isomorphism (R : Type) [CommRing R]
    {X : Type} [TopologicalSpace X] [Plots X] {r : ℕ} {S : Set X}
    (hs : PureSupport r S) {i j : ℤ} (h : i+2*r=j) :
    ∃ L : cohom R S i →ₗ[R] subH R Sᶜ j, IsThom r S h L ∧ Function.Bijective L
  prod (R : Type) [CommRing R]
    {X Y : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
    {r t : ℕ} {S : Set X} {T : Set Y}
    (hs : PureSupport r S) (ht : PureSupport t T) :
    πH R _ _ (theta R (r+t) (S ×ˢ T)) =
      cupH (by omega)
        (pullH R .fst _ (πH R _ _ (theta R r S)))
        (pullH R .snd _ (πH R _ _ (theta R t T)))

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {r : ℕ} {S : Set X} {T : Set Y}
  {R A : Type} [CommRing R] [CommRing A] {i j : ℤ}

namespace ThetaAt

lemma pull {b : subH R Tᶜ (2*r)} {x : X} {z : Y → Fin r → ℂ}
    {f : C(X, Y)} (hf : MapsTo f Sᶜ Tᶜ) (hb : ThetaAt b (f x) z) :
    ThetaAt (subPull R f hf _ b) x (z ∘ f) := by
  obtain ⟨U,hU,hx,g,e,hg,h⟩ := hb
  let V := f ⁻¹' U
  let k : C(V, U) := subMap f (mapsTo_preimage f U)
  have hk : MapsTo k (subVal V ⁻¹' Sᶜ) (subVal U ⁻¹' Tᶜ) := fun _ hx => hf hx
  refine ⟨V, hU.preimage f.continuous, hx, g.comp k, fun _ => e _, hg.comp hk, ?_⟩
  rw [subPull_comp_apply, ← subPull_comp_apply R k hk g hg, ← h, subPull_comp_apply]
  rfl

lemma local_eq {a b : subH R Sᶜ (2*r)} {x : X} {z : X → Fin r → ℂ}
    (ha : ThetaAt a x z) (hb : ThetaAt b x z) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      subPull R (subVal U) (mapsTo_preimage _ Sᶜ) _ a =
        subPull R (subVal U) (mapsTo_preimage _ Sᶜ) _ b := by
  obtain ⟨U,hU,hx,f,e,hf,h⟩ := ha
  obtain ⟨V,hV,hx',g,e',hg,h'⟩ := hb
  let W := U ∩ V
  refine ⟨W, hU.inter hV, ⟨hx,hx'⟩, ?_⟩
  let p : C(W, U) := subIncl inter_subset_left
  let q : C(W, V) := subIncl inter_subset_right
  have hp : MapsTo p (subVal W ⁻¹' Sᶜ) (subVal U ⁻¹' Sᶜ) := fun _ hw => hw
  have hq : MapsTo q (subVal W ⁻¹' Sᶜ) (subVal V ⁻¹' Sᶜ) := fun _ hw => hw
  refine (subPull_comp_apply R p hp _ (mapsTo_preimage (subVal U) Sᶜ) a).symm.trans
    (Eq.trans ?_ (subPull_comp_apply R q hq _ (mapsTo_preimage (subVal V) Sᶜ) b))
  have eq : f.comp p = g.comp q :=
    ContinuousMap.ext fun w => (e _).trans (e' (q w)).symm
  rw [h, h', subPull_comp_apply, subPull_comp_apply]
  simp only [eq]

lemma post {a : subH R Sᶜ (2*r)} {x : X} {z : X → Fin r → ℂ}
    (σ : R →+* A) (ha : ThetaAt a x z) :
    ThetaAt (relPostH _ σ.toSemilinearMap _ a) x z := by
  obtain ⟨U,hU,hx,f,e,hf,h⟩ := ha
  exact ⟨U,hU,hx,f,e,hf,by rw [← relPostH_subPull, h, relPostH_subPull, relPostH_stdTheta]⟩

end ThetaAt

variable [Plots X] [Plots Y]

namespace PureSupport

variable (hs : PureSupport r S)
include hs

section Orientation

variable [ThetaPurity]

variable (R) in
theorem isTheta : IsTheta r S (theta R r S) :=
  Classical.epsilon_spec (ThetaPurity.exists_theta R hs)

/-- To characterize θ, normalization in one chart at each point suffices. -/
lemma eq_theta {c : subH R Sᶜ (2*r)}
    (h : ∀ x ∈ S, ∃ z, NormalCoord S x z ∧ ThetaAt c x z) :
    c = theta R r S := by
  apply ThetaPurity.detected hs
  intro x hx
  obtain ⟨z,hz,e⟩ := h x hx
  exact e.local_eq (hs.isTheta R x hx z hz)

lemma unique_theta {c : subH R Sᶜ (2*r)} (hc : IsTheta r S c) : c = theta R r S :=
  hs.eq_theta fun x hx => (hs.normal x hx).imp fun z hz => ⟨hz,hc x hx z hz⟩

lemma relPostH_theta (σ : R →+* A) :
    relPostH _ σ.toSemilinearMap _ (theta R r S) = theta A r S :=
  hs.unique_theta (fun x hx z hz => (hs.isTheta R x hx z hz).post σ)

variable (R) in
lemma subPull_theta (ht : PureSupport r T)
    {f : C(X, Y)} (hf : Transverse r S T f) :
    subPull R f hf.compl _ (theta R r T) = theta R r S := by
  apply hs.eq_theta
  intro x hx
  obtain ⟨z,hz,hzx⟩ := hf.coord x hx
  exact ⟨_,hzx,(ht.isTheta R _ (hf.mapsTo hx) z hz).pull hf.compl⟩

variable (R) in
lemma subPull_stdTheta (p : C(X, Fin r → ℂ))
    (hp : MapsTo p Sᶜ {0}ᶜ) (hn : ∀ x ∈ S, NormalCoord S x p) :
    subPull R p hp _ (stdTheta R r) = theta R r S := by
  apply hs.eq_theta
  intro x hx
  exact ⟨p,hn x hx,univ,isOpen_univ,trivial,p.comp (subVal univ),fun _ => rfl,
    hp.comp (mapsTo_preimage (subVal univ) Sᶜ), subPull_comp_apply ..⟩

end Orientation

section Tautness

variable [Tautness]

lemma exist_open (x : cohom R S i) :
    ∃ U : Set X, NearSupp Sᶜ (subVal U) ∧ ∃ k : S ⊆ U,
      ∃ y, pullH R (subIncl k) i y = x := by
  obtain ⟨U,hU,k,y,rfl⟩ := Tautness.extend hs.regular hs.regular_sub x
  exact ⟨U, NearSupp.of_subset hs.closed.isOpen_compl hU (by simpa using k), k, y, rfl⟩

lemma unique_isThom {h : i+2*r=j} {L L' : cohom R S i →ₗ[R] subH R Sᶜ j}
    (g : IsThom r S h L) (g' : IsThom r S h L') : L = L' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨U,hU,k,y,rfl⟩ := hs.exist_open x
  rw [g hU (subIncl k) rfl, g' hU (subIncl k) rfl]

end Tautness

variable [Purity] (h : i+2*r=j)

variable (R) in
theorem isThom : IsThom r S h (thom R r S h) :=
  Classical.epsilon_spec ((Purity.isomorphism R hs h).imp fun _ => And.left)

variable (R) in
theorem thom_bijective : Function.Bijective (thom R r S h) := by
  obtain ⟨L,g,b⟩ := Purity.isomorphism R hs h
  rw [hs.unique_isThom (hs.isThom R h) g]
  exact b

variable (R) in
lemma subsingleton (hj : j < 2*r) : Subsingleton (subH R Sᶜ j) := by
  have := cohom_subsingleton_neg (A := R) (X := S) (sub_neg.mpr hj)
  exact (hs.thom_bijective R (sub_add_cancel j (2*r))).2.subsingleton

lemma relPostH_thom (σ : R →+* A) (x : cohom R S i) :
    relPostH _ σ.toSemilinearMap _ (thom R r S h x) =
      thom A r S h (postH _ σ.toSemilinearMap _ x) := by
  obtain ⟨U,hU,k,y,rfl⟩ := hs.exist_open x
  rw [postH_pullH, hs.isThom R h hU (subIncl k) rfl, hs.isThom A h hU (subIncl k) rfl,
    NearSupp.relPostH_cup, hs.relPostH_theta]

lemma subPull_thom (ht : PureSupport r T)
    {f : C(X, Y)} (hf : Transverse r S T f) (x : cohom R T i) :
    subPull R f hf.compl _ (thom R r T h x) =
      thom R r S h (pullH R (subMap f hf.mapsTo) i x) := by
  obtain ⟨U,hU,k,y,rfl⟩ := ht.exist_open x
  have ou : IsOpen U := by
    rw [← Subtype.range_val (s := U)]
    exact hU.embed.isOpen_range
  let V := f ⁻¹' U
  have k' : S ⊆ V := fun _ hx => k (hf.mapsTo hx)
  have hV : NearSupp Sᶜ (subVal V) :=
    .of_subset hs.closed.isOpen_compl (ou.preimage f.continuous) (by rw [compl_compl]; exact k')
  let g : C(V, U) := subMap f (mapsTo_preimage _ U)
  have eq : (subIncl k).comp (subMap f hf.mapsTo) = g.comp (subIncl k') := rfl
  rw [ht.isThom R h hU (subIncl k) rfl,
    hU.subPull_cup hV f hf.compl g rfl, hs.subPull_theta R ht hf,
    ← pullH_comp_apply, eq, pullH_comp_apply, hs.isThom R h hV (subIncl k') rfl]

lemma thom_pullH (x : cohom R X i) :
    thom R r S h (pullH R (subVal S) i x) =
      relCupRightH h x (theta R r S) := by
  have near : NearSupp Sᶜ (.id X) :=
    ⟨hs.closed.isOpen_compl, IsOpenEmbedding.id, fun z _ => ⟨z,rfl⟩⟩
  rw [hs.isThom R h near (subVal S) rfl]
  simpa using near.cup_pullH h x (theta R r S)

lemma thom_one :
    thom R r S (zero_add (2*(r : ℤ))) (constClass S 1) = theta R r S := by
  rw [← pullH_constClass R (subVal S), hs.thom_pullH, relCupRightH_one]

lemma projection {l m n : ℤ} (hl : l+i=m) (hk : m+2*r=n)
    (x : cohom R X l) (y : cohom R S i) :
    thom R r S hk (cupH hl (pullH R (subVal S) l x) y) =
      relCupRightH (by omega) x (thom R r S h y) := by
  obtain ⟨U,hU,k,y,rfl⟩ := hs.exist_open y
  rw [← subVal_subIncl k, pullH_comp_apply, ← pullH_cupH,
    hs.isThom R hk hU (subIncl k) rfl, hs.isThom R h hU (subIncl k) rfl]
  apply (hU.bijective R n).1
  rw [subPull_relCupRightH, hU.cup_spec, hU.cup_spec, relCupH_assoc_right hl h hk]

end PureSupport

end OAI.NumberTheory.Transcendence.Betti
