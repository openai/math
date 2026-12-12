module

public import OAI.NumberTheory.Transcendence.Geo.Betti.SubH
public import Mathlib.Topology.Homotopy.Contractible
import OAI.NumberTheory.Transcendence.Geo.Betti.Prism
import OAI.NumberTheory.Transcendence.Geo.Betti.Interior

/-! # Relative cohomology, excision, and trivial bundles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

open Set Topology

variable {X Y Z D E : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace D] [TopologicalSpace E] (R : Type) [Ring R] {i j : ℤ}
  {s s' : Set X} {t : Set Y} {u : Set Z}

lemma pullH_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (i : ℤ) :
    pullH R f i = pullH R g i :=
  LinearMap.ext fun _ => DFunLike.congr_fun (pull_H_homotopic h R i) _

open scoped ContinuousMap

lemma pullH_bijective_of_homotopyEquiv (f : C(X, Y)) (e : X ≃ₕ Y) (h : ∀ x, e x = f x)
    (i : ℤ) : Function.Bijective (pullH R f i) := by
  have he : e.toFun = f := ContinuousMap.ext h
  subst f
  exact pull_qiso_homotopy _ e.left_inv e.right_inv i

lemma subPull_bijective_interior (f : C(X, Y)) (h : MapsTo f s t)
    (hs : f ⁻¹' t = s) (hf : IsEmbedding f)
    (hc : ∀ y, y ∈ interior t ∨ y ∈ interior (range f)) (i : ℤ) :
    Function.Bijective (subPull R f h i) := by
  subst s
  have ht : range (subVal t) = t := Subtype.range_val
  exact relPull_interior _ (subVal t) f (subMap f h)
    (TopCart.subtype f.continuous t) .subtypeVal hf (ht.symm ▸ hc) i

lemma subForget_bijective (h : s ⊆ s') (e : s ≃ₕ s')
    (he : ⇑e = inclusion h) (i : ℤ) :
    Function.Bijective (subForget R h i) :=
  subPull_bijective R (.id _) _ (pullH_bijective _ _ .id)
    (pullH_bijective_of_homotopyEquiv R _ e (congrFun he)) i

variable {T G : Type} [TopologicalSpace T] [TopologicalSpace G]

-- Restrict a trivial bundle.
private def cut (p : C(T, X)) (e : T ≃ₜ X × G) (he : ∀ x, (e x).1 = p x)
    (s : Set X) : (p ⁻¹' s) ≃ₜ s × G where
  toFun x := (⟨(e x.1).1, by rw [he]; exact x.2⟩, (e x.1).2)
  invFun y := ⟨e.symm (y.1, y.2), by simp [← he]⟩
  left_inv x := Subtype.ext (e.left_inv _)
  right_inv y := by ext <;> simp

lemma pullH_bijective_triv [ContractibleSpace G]
    (p : C(T, X)) (e : T ≃ₜ X × G) (he : ∀ x, (e x).1 = p x) (i : ℤ) :
    Function.Bijective (pullH R p i) := by
  obtain ⟨a⟩ := ContractibleSpace.hequiv G Unit
  exact pullH_bijective_of_homotopyEquiv R p
    ((e.toHomotopyEquiv.trans (.prodCongr (.refl X) a)).trans
      (Homeomorph.prodUnique _ _).toHomotopyEquiv) he i

lemma subPull_bijective_triv [ContractibleSpace G]
    (p : C(T, X)) (e : T ≃ₜ X × G) (he : ∀ x, (e x).1 = p x) (s : Set X) (i : ℤ) :
    Function.Bijective (subPull R p (mapsTo_preimage p s) i) :=
  subPull_bijective R p _ (pullH_bijective_triv R p e he)
    (pullH_bijective_triv R _ (cut p e he s) fun x => Subtype.ext (he x)) i

lemma subForget_bijective_triv
    (p : C(T, X)) (e : T ≃ₜ X × G) (he : ∀ x, (e x).1 = p x)
    (h : s ⊆ s') (f : s ≃ₕ s') (hf : ⇑f = inclusion h) (i : ℤ) :
    Function.Bijective (subForget R (preimage_mono (f := p) h) i) := by
  apply subForget_bijective R _ ((cut p e he s).toHomotopyEquiv.trans
    ((f.prodCongr (.refl G)).trans (cut p e he s').symm.toHomotopyEquiv))
  funext x
  apply Subtype.ext
  change e.symm ((f ((cut p e he s x).1)).1, (e x.1).2) = x.1
  rw [hf]
  exact e.left_inv _

lemma mapsTo_over (p : C(T, X)) (q : C(Y, X)) (k : C(T, Y)) (hk : ∀ x, q (k x) = p x)
    (s : Set X) : MapsTo k (p ⁻¹' s) (q ⁻¹' s) :=
  fun x hx => show q (k x) ∈ s from (hk x).symm ▸ hx

/-- Extension across the deleted subset by working relative to a neighborhood. -/
lemma subPull_surjective_of_open
    (p : C(T, X)) (e : T ≃ₜ X × G) (he : ∀ x, (e x).1 = p x)
    (q : C(Y, X)) (k : C(T, Y)) (hk : ∀ x, q (k x) = p x)
    (ho : IsOpenEmbedding k) (hc : ∀ y, q y ∈ s ∨ y ∈ range k)
    (h : s ⊆ s') (f : s ≃ₕ s') (hf : ⇑f = inclusion h) (hop : IsOpen s')
    (i : ℤ) :
    Function.Surjective (subPull R k (mapsTo_over p q k hk s) i) := by
  have b := subPull_bijective_interior R k (mapsTo_over p q k hk s')
    (by ext x; simp [hk]) ho.isEmbedding
    (by
      rw [(hop.preimage q.continuous).interior_eq, ho.isOpen_range.interior_eq]
      exact fun y => (hc y).imp_left fun hy => h hy) i
  intro x
  obtain ⟨y,rfl⟩ := (subForget_bijective_triv R p e he h f hf i).2 x
  obtain ⟨z,rfl⟩ := b.2 y
  exact ⟨subForget R (preimage_mono h) i z, by rw [subForget_subPull, subPull_subForget]⟩

end OAI.NumberTheory.Transcendence.Betti
