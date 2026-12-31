module

public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicTest
public import OAI.NumberTheory.Langlands.FlagPoint.Lower
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Image of the mosaic test Jacobian

At an incidence point we will have identifications of each polygon's
two endpoint residue frames with the same module M, such that

* the prefix has image the flag term at that vertex
* the suffix has kernel the same
* suffix → prefix is exact too.

Then the Jacobian of the matrix test has image exactly the strictly
lowering endomorphisms. For a mosaic one gets the entire direct sum as
image.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E R : Type} [CommRing R]
  {w : List (Step n E)}
variable {M : Type} [AddCommGroup M] [Module R M]

private lemma box_factor {P : Type} [AddCommGroup P] [Module R P]
    {A : P →ₗ[R] M} {B : M →ₗ[R] P}
    {F : Submodule R M} [Module.Projective R F]
    (hA : A.range = F) (hB : B.ker = F) (h : Function.Exact B A)
    {t : M →ₗ[R] M}
    (ht : (∀ a, t a ∈ F) ∧ ∀ a ∈ F, t a = 0) :
    ∃ g : P →ₗ[R] P, A ∘ₗ g ∘ₗ B = t := by
  let i := F.liftQ B hB.ge
  let q := A.codRestrict F (fun x => hA ▸ (show A x ∈ A.range from ⟨x,rfl⟩))
  have hs : ShortSeq i q := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x
      obtain ⟨x,rfl⟩ := F.mkQ_surjective x
      intro hx
      exact (Submodule.Quotient.mk_eq_zero F).mpr (hB.le hx)
    · intro y
      rw [Subtype.ext_iff]
      change A y = 0 ↔ _
      rw [h]
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨F.mkQ x, rfl⟩
      · rintro ⟨x,rfl⟩
        obtain ⟨x,rfl⟩ := F.mkQ_surjective x
        exact ⟨x,rfl⟩
    · intro x
      obtain ⟨y,hy⟩ := hA.ge x.property
      exact ⟨y,Subtype.ext hy⟩
  obtain ⟨l,hl⟩ := hs.leftSplit
  obtain ⟨s,hs'⟩ := Module.projective_lifting_property q LinearMap.id hs.surj
  let t' := F.liftQ (t.codRestrict F ht.1) (fun _ ha => Subtype.ext (ht.2 _ ha))
  refine ⟨s ∘ₗ t' ∘ₗ l, LinearMap.ext (fun a => ?_)⟩
  change (q (s (t' (l (i (F.mkQ a)))))).val = _
  rw [hl, show q (s _) = _ from DFunLike.congr_fun hs' _]
  rfl

namespace Polygon

variable (b : Polygon w) (z : R) (x : Input w R)
    (e₀ e₁ : (Fin n → R) ≃ₗ[R] M) (f : FlagPoint R M b.wt)

def head (v : b.Vertex) : (Fin n → R) →ₗ[R] M := e₀.toLinearMap ∘ₗ Matrix.toLin' (b.pre z x v)

def tail (v : b.Vertex) : M →ₗ[R] (Fin n → R) := Matrix.toLin' (b.suf z x v) ∘ₗ e₁.symm.toLinearMap

structure Compatible : Prop where
  range v : (b.head z x e₀ v).range = f.F v
  ker v : (b.tail z x e₁ v).ker = f.F v
  exact v : Function.Exact (b.tail z x e₁ v) (b.head z x e₀ v)

/-- Reading endomorphisms via the two endpoint frames. -/
def via : (Matrix (Fin n) (Fin n) R) ≃ₗ[R] (M →ₗ[R] M) :=
  Matrix.toLin'.trans (e₁.arrowCongr (σ₂₁' := RingHom.id R) (σ₁₂' := RingHom.id R) e₀)

lemma via_apply (P : Matrix (Fin n) (Fin n) R) (a : M) :
    via e₀ e₁ P a = e₀ (Matrix.toLin' P (e₁.symm a)) := rfl

lemma via_mul (v : b.Vertex) (P : Matrix (Fin n) (Fin n) R) :
    via e₀ e₁ (b.pre z x v * P * b.suf z x v) =
    b.head z x e₀ v ∘ₗ Matrix.toLin' P ∘ₗ b.tail z x e₁ v := by
  apply LinearMap.ext
  intro a
  rw [via_apply, Matrix.toLin'_mul, Matrix.toLin'_mul]
  rfl

local notation "Mat" => Matrix (Fin n) (Fin n) R

variable {b z x e₀ e₁ f} (h : b.Compatible z x e₀ e₁ f)
include h

lemma Compatible.jac_mem (u : Delta w R) :
    via e₀ e₁ (b.jac z x u) ∈ f.lower := by
  rw [jac, mixed_apply, map_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [via_mul]
  apply f.lower_box (b.corner i)
  constructor
  · intro a
    exact (h.range _).le ⟨_,rfl⟩
  · intro a ha
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.mem_ker.mp ((h.ker _).ge ha), map_zero, map_zero]

omit h in
lemma corner_cases (b : Polygon w) (v : b.Vertex) :
    v = 0 ∨ v = Fin.last _ ∨ ∃ i, b.corner i = v := by
  cases hd : b.forward
  · cases v using Fin.cases with
    | zero => exact .inl rfl
    | succ i => exact .inr (.inr ⟨i, by simp [corner, hd]⟩)
  · cases v using Fin.lastCases with
    | last => exact .inr (.inl rfl)
    | cast i => exact .inr (.inr ⟨i, by simp [corner, hd]⟩)

omit h in
lemma jac_spike (b : Polygon w) (z : R) (x : Input w R)
    (i : b.Edge) (P : Mat) :
    ∃ u, b.jac z x u =
      b.pre z x (b.corner i) * P * b.suf z x (b.corner i) := by
  refine ⟨(fun j _ => if j = b.edge i then (if b.forward then P else -P) else 0), ?_⟩
  rw [jac, mixed_apply, Finset.sum_eq_single i]
  · cases b.forward <;> simp
  · intro j _ ne
    rw [ite_eq_right (mt (b.edge_injective (a₁ := j) (a₂ := i)) ne)]
    simp
  · simp

lemma Compatible.jac_exists (t : M →ₗ[R] M) (ht : t ∈ f.lower) :
    ∃ u, via e₀ e₁ (b.jac z x u) = t := by
  let g := (via e₀ e₁).toLinearMap ∘ₗ b.jac z x
  change t ∈ g.range
  refine f.lower_le_box (P := g.range) (fun v t ht => ?_) ht
  rcases b.corner_cases v with rfl | rfl | ⟨i,rfl⟩
  · have : t = 0 := LinearMap.ext (fun a => ht.2 a (by rw [f.zero]; trivial))
    rw [this]; exact zero_mem _
  · have : t = 0 := LinearMap.ext (fun a => by simpa [f.last] using ht.1 a)
    rw [this]; exact zero_mem _
  · have := (f.hasRank_F (b.corner i)).projective
    obtain ⟨p, hp⟩ := box_factor (h.range _) (h.ker _) (h.exact _) ht
    obtain ⟨P,rfl⟩ := Matrix.toLin'.surjective p
    obtain ⟨u,hu⟩ := b.jac_spike z x i P
    refine ⟨u, ?_⟩
    change via e₀ e₁ (b.jac z x u) = t
    rw [hu, via_mul, hp]

lemma Compatible.jac_range :
    ((via e₀ e₁).toLinearMap ∘ₗ b.jac z x).range = f.lower :=
  le_antisymm (by rintro _ ⟨u,rfl⟩; exact h.jac_mem u) (fun t => h.jac_exists t)

end Polygon

namespace Mosaic
open Polygon

variable (a : Mosaic w)

lemma paste_delta (u : a.Block → Delta w R) :
    ∃ y : Delta w R, ∀ (b : a.Block) (i : b.val.Edge),
      y (b.val.edge i) b.val.factor = u b (b.val.edge i) b.val.factor := by
  have h (j : Fin w.length) (e : E) :
      ∃ P, ∀ (b : a.Block), b.val.Holds j → b.val.factor = e → P = u b j e := by
    by_cases hx : ∃ b : a.Block, b.val.Holds j ∧ b.val.factor = e
    · obtain ⟨b, hb, rfl⟩ := hx
      refine ⟨u b j b.val.factor, fun c hc he => ?_⟩
      have : c = b := Subtype.ext (a.unique c.property b.property he hc hb)
      rw [this]
    · exact ⟨0, fun b hb he => (hx ⟨b,hb,he⟩).elim⟩
  choose y hy using h
  exact ⟨y, fun b i => hy _ _ b (b.val.holds_edge i) rfl⟩

lemma jac_paste (z : R) (x : Input w R) (u : a.Block → Delta w R) :
    ∃ y, ∀ b : a.Block, b.val.jac z x y = b.val.jac z x (u b) := by
  obtain ⟨y, hy⟩ := a.paste_delta u
  refine ⟨y, fun b => ?_⟩
  rw [jac, mixed_apply, mixed_apply]
  exact Finset.sum_congr rfl (fun i _ => by rw [hy b i])

end Mosaic
end OAI.NumberTheory.Langlands.LatticeModifications
