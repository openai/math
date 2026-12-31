module

public import OAI.NumberTheory.Langlands.LatticeModifications.Portico
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Transport of priced squares

Linear restriction and (semi)linear embedding, possibly different maps
on the two sides.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Matrix _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (AinfC p) V]
  {r : ℕ}
  {C H C' H' : Submodule (AinfC p) V}
  {f : V →ₗ[AinfC p] V}
  {d : ℝ}

local notation "O" => unitBall (Tilt p (Cp p))
local notation "R" => AinfC p
local notation "c₀" => (WittVector.constantCoeff : R →+* O)

variable {W : Type} [AddCommGroup W] [Module (AinfC p) W]

def Gallery.comap (a : Gallery C C' r) (i : W →ₗ[R] V) (hi : C ≤ i.range) :
    Gallery (C.comap i) (C'.comap i) r where
  map :=
    { toFun := fun x => a.map ⟨i x, x.property⟩
      map_add' := by
        intro x y; rw [← map_add]; congr 1
        exact Subtype.ext (map_add i x.val y.val)
      map_smul' := by
        intro c x; rw [← a.map.map_smulₛₗ]; congr 1
        exact Subtype.ext (map_smul i c x.val) }
  onto := by
    intro z
    obtain ⟨x, rfl⟩ := a.onto z
    obtain ⟨y, hy⟩ := hi x.property
    exact ⟨⟨y, show i y ∈ C by rw [hy]; exact x.property⟩,
      by change a.map ⟨i y, _⟩ = a.map _; exact congrArg _ (Subtype.ext hy)⟩
  le := Submodule.comap_mono a.le
  ker x := a.ker ⟨i x, x.property⟩

lemma Portico.comap_id (P : Portico C H C' H' .id r d)
    (i : W →ₗ[R] V) (hi : C ≤ i.range) (hj : H' ≤ i.range) :
    Portico (C.comap i) (H.comap i) (C'.comap i) (H'.comap i) .id r d := by
  obtain ⟨a, b, m, e, h1, h2⟩ := P.coords
  exact ⟨fun x => P.enter ⟨i x, x.property⟩, a.comap i hi, b.comap i hj, m,
    fun x => e ⟨i x, x.property⟩, h1, h2⟩

lemma Gallery.exists_map (a : Gallery C C' r)
    (σ : R ≃+* R) (τ : O ≃+* O)
    (he : ∀ x, c₀ (σ x) = τ (c₀ x))
    (i : V →ₛₗ[(σ : R →+* R)] W) (hi : Function.Injective i) :
    ∃ b : Gallery (C.map i) (C'.map i) r,
      ∀ x : C, b.map ⟨i x, _, x.property, rfl⟩ = τ ∘ a.map x := by
  let e : C ≃ (C.map i) := Equiv.ofBijective
    (fun x => ⟨i x, _, x.property, rfl⟩)
    ⟨fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)), by
      rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩
  let m : (C.map i) →ₛₗ[c₀] (Fin r → O) :=
    { toFun := fun y => τ ∘ a.map (e.symm y)
      map_add' := by
        intro x y
        obtain ⟨x, rfl⟩ := e.surjective x
        obtain ⟨y, rfl⟩ := e.surjective y
        have h : e x + e y = e (x + y) := Subtype.ext (map_add i x.val y.val).symm
        ext j : 1
        simp [h]
      map_smul' := by
        intro c y
        obtain ⟨x, rfl⟩ := e.surjective y
        obtain ⟨c, rfl⟩ := σ.surjective c
        have h : σ c • e x = e (c • x) := Subtype.ext (i.map_smulₛₗ c x).symm
        funext j
        simp [h, map_smulₛₗ, he] }
  have hom (x : C) : m (e x) = τ ∘ a.map x :=
    congrArg (fun z => τ ∘ a.map z) (e.symm_apply_apply x)
  refine ⟨⟨m, ?_, Submodule.map_mono a.le, ?_⟩, hom⟩
  · intro z
    obtain ⟨x, hx⟩ := a.onto (τ.symm ∘ z)
    exact ⟨e x, by rw [hom, hx]; ext j; simp⟩
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [hom]
    constructor
    · intro h
      refine ⟨x, (a.ker x).mp (funext fun j => ?_), rfl⟩
      simpa using congrFun h j
    · rintro ⟨z, hz, h⟩
      obtain rfl : z = x := hi h
      rw [(a.ker x).mpr hz]; ext j; simp

lemma Portico.smap (P : Portico C H C' H' f r d)
    (σ : R ≃+* R) (τ : O ≃+* O)
    (he : ∀ x, c₀ (σ x) = τ (c₀ x))
    (s : ℝ) (hs : ∀ y, Real.log ‖τ y‖ = s * Real.log ‖y‖)
    (i j : V →ₛₗ[(σ : R →+* R)] W) (hi : Function.Injective i) (hj : Function.Injective j)
    (g : W →ₗ[R] W) (hg : ∀ x, g (i x) = j (f x)) :
    Portico (C.map i) (H.map j) (C'.map i) (H'.map j) g r (s * d) := by
  obtain ⟨a, b, m, e, h1, h2⟩ := P.coords
  obtain ⟨A, ha⟩ := a.exists_map σ τ he i hi
  obtain ⟨B, hb⟩ := b.exists_map σ τ he j hj
  have hen (y : C.map i) : g y ∈ H'.map j := by
    obtain ⟨_, x, hx, rfl⟩ := y
    exact ⟨_, P.enter ⟨x, hx⟩, (hg _).symm⟩
  refine ⟨hen, A, B, τ.mapMatrix m, ?_, ?_, ?_⟩
  · rintro ⟨_, x, hx, rfl⟩
    let X : C := ⟨x, hx⟩
    let Y : H' := ⟨_, P.enter X⟩
    rw [ha X]
    have hm : (τ.mapMatrix m).mulVec (τ ∘ a.map X) = τ ∘ m.mulVec (a.map X) :=
      funext fun k => ((τ : O →+* O).map_mulVec _ _ k).symm
    rw [hm, e, ← hb Y]
    exact congrArg _ (Subtype.ext (hg x).symm)
  · rw [← τ.map_det]
    simpa using h1
  · rw [← τ.map_det, hs, ← h2, mul_neg]

lemma Portico.map (P : Portico C H C' H' f r d)
    (i j : V →ₗ[R] W) (hi : Function.Injective i) (hj : Function.Injective j)
    (g : W →ₗ[R] W) (hg : ∀ x, g (i x) = j (f x)) :
    Portico (C.map i) (H.map j) (C'.map i) (H'.map j) g r d := by
  have h := P.smap (.refl _) (.refl _) (fun _ => rfl) 1 (fun _ => (one_mul _).symm)
    i j hi hj g hg
  rw [one_mul] at h
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications
