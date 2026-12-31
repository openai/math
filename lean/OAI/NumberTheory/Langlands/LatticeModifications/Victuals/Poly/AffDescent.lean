module

public import OAI.NumberTheory.Langlands.AG.ProperDescent
public import OAI.NumberTheory.Langlands.AG.BundTensor
import OAI.NumberTheory.Langlands.AG.PerfectMorph
import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.PerfectImage
import OAI.NumberTheory.Langlands.AG.CoreAffine
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Descent of functions into an affine target, up to a p-power
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open Langlands

open Langlands.AG _root_.CategoryTheory Space QC Set

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable {A B : CommAlgCat.{0} k} {X : Space k}

private lemma move_unit {K} {x y : X K} (e : x = y) (z : K) :
    (unit X).move e z = z := by
  subst e
  simp

private theorem step [ProperDescent k] (f : X ⟶ Spec B)
    (perf : PerfectPresentation (Spec B)) (red : Reduced X)
    (h : UniversallyClosed f) (sur : Function.Surjective (ptMap f))
    (s : (unit X).Sec)
    (fiber : ∀ {K : CommAlgCat.{0} k}, IsField K → ∀ x y : X K,
      f.app x = f.app y → (s.eval x : K) = s.eval y) :
    ∃ b : B, ∀ {K} (x : X K), (f.app x : B ⟶ K).hom b = s.eval x := by
  obtain ⟨t, e⟩ := ProperDescent.sec perf h sur red
    (unit_isLine _).isBundle s (by
      intro K hK x y e
      exact (move_unit e _).trans (fiber hK x y e))
  refine ⟨t.eval (𝟙 B), ?_⟩
  intro K x
  rw [← e]
  exact t.naturality (f.app x) (Category.id_comp _)

/-- A function constant on field fibres comes from the base, after a p-power. -/
theorem aff_descent [ProperDescent k] (f : X ⟶ Spec A) (h : UniversallyClosed f)
    (s : (unit X).Sec)
    (fiber : ∀ {K : CommAlgCat.{0} k}, IsField K → ∀ x y : X K,
      f.app x = f.app y → (s.eval x : K) = s.eval y) :
    ∃ n : ℕ, ∃ a : A, ∀ {K : CommAlgCat.{0} k}, IsField K →
      ∀ x : X K, (f.app x : A ⟶ K).hom a = (s.eval x : K) ^ (p ^ n) := by
  obtain ⟨B, per, φ, r, power⟩ := cover_closed p h.isClosedMap.isClosed_range
  let g := Spec.map φ
  have su : Function.Surjective (ptMap (pb.fst f g)) := by
    rw [← range_eq_univ, (pb.isPullback ..).range_ptMap, r]
    exact preimage_range _
  have sv : Function.Surjective (ptMap (pb.snd f g)) := by
    rw [← range_eq_univ, (pb.isPullback ..).flip.range_ptMap, ← r]
    exact preimage_range _
  have := isIso_coreProj_spec p B
  have : PerfectLocal p (Spec B) := ⟨ZarEquiv.of_iso _⟩
  let i := (pb f g).coreProj p
  have eqv : PerfectEquiv p i := by
    intro T _
    change Function.Bijective ((pb f g).map (core.proj p T))
    refine Function.bijective_iff_has_inverse.mpr
      ⟨(pb f g).map (inv (core.proj p T)), fun x => ?_, fun x => ?_⟩ <;>
      simp [← Space.map_comp]
  let u := i ≫ pb.fst f g
  let v := i ≫ pb.snd f g
  have eq : u ≫ f = v ≫ g := by
    simp [u, v, pb.condition]
  have ht : UniversallyClosed v := eqv.universallyClosed.comp (h.base (pb.isPullback ..))
  obtain ⟨b, hb⟩ := step v (PerfectLocal.perfectPresentation p _)
    (PerfectLocal.perfectPresentation p ((pb f g).onCore p)).reduced ht
    (by unfold v; rw [ptMap_comp']; exact sv.comp eqv.isHomeomorph.surjective) (s.pull u) (by
      intro K hK x y e
      apply fiber hK
      rw [← Space.comp_app, ← Space.comp_app, eq]
      rw [Space.comp_app v g x, Space.comp_app v g y, e])
  obtain ⟨n, a, ha⟩ := power b
  refine ⟨n, a, ?_⟩
  intro K hK x
  let := hK.toField
  have sur : Function.Surjective (ptMap u) := by
    unfold u
    rw [ptMap_comp']
    exact su.comp eqv.isHomeomorph.surjective
  obtain ⟨y, hy⟩ := sur (point x ⊥)
  cases y with
  | point C y c =>
    obtain ⟨L, _, _, τ, σ, -, -, e⟩ := (point_eq_iff_field _ _ _ _).mp hy
    apply σ.hom.injective
    rw [map_pow]
    let z := ((pb f g).onCore p).map τ y
    have ez : u.app z = X.map σ x := (u.naturality ..).trans e
    have es : σ.hom.toRingHom (s.eval x) = (v.app z : B ⟶ _).hom b :=
      (s.naturality σ ez.symm).trans (hb z).symm
    rw [es, ← map_pow, ←ha]
    have em : (f.app x : A ⟶ K) ≫ σ = φ ≫ (v.app z : B ⟶ _) := by
      change (Spec A).map σ (f.app x) = g.app (v.app z)
      rw [← f.naturality, ← ez, ← Space.comp_app, eq, Space.comp_app]
    exact congrArg (fun m => m.hom a) em

theorem descend [ProperDescent k] {Y : Space k} (f : X ⟶ Y)
    (hy : IsAffine Y) (h : UniversallyClosed f)
    (s : (unit X).Sec)
    (fiber : ∀ {K : CommAlgCat.{0} k}, IsField K → ∀ x y : X K,
      f.app x = f.app y → (s.eval x : K) = s.eval y) :
    ∃ n : ℕ, ∃ g : (unit Y).Sec, ∀ {K : CommAlgCat.{0} k}, IsField K →
      ∀ x : X K, (g.eval (f.app x) : K) = (s.eval x : K) ^ (p ^ n) := by
  obtain ⟨A, ⟨e'⟩⟩ := hy
  let e := e'.symm
  obtain ⟨n, a, ha⟩ := aff_descent p (f ≫ e.hom)
    (h.comp (PerfectEquiv.of_isIso p _).universallyClosed) s
    fun hk x y hxy => fiber hk x y ((Space.equivOfIso e _).injective hxy)
  let g : (unit Y).Sec :=
    { eval x := (e.hom.app x : A ⟶ _).hom a
      naturality φ eq := by subst eq; rw [Space.Hom.naturality]; rfl }
  exact ⟨n, g, ha⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
