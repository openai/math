module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Flat
public import OAI.NumberTheory.RankCircuits.W.Tag

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

open Pane
variable {K : Type} [Field K] [NumberField K]
  {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}
variable {ι : Type} [Fintype ι]

open Module
variable {L : Type}
variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

def extend (X : Plane P L) (A : Type*) [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A] :
    Submodule (Over K (W p A)) (L → Over K (W p A)) :=
  Submodule.span _ ((fun x => P.overMap A ∘ x) '' (X : Set (L → P.T)))

variable {X Y : Plane P L} {x : L → P.T}

lemma extend_mono (h : X ≤ Y) : extend X A ≤ extend Y A :=
  Submodule.span_mono (Set.image_mono h)

lemma extend_of (m : x ∈ X) : P.overMap A ∘ x ∈ extend X A :=
  Submodule.subset_span ⟨x,m,rfl⟩


lemma oveR (P : WPrism ν J) (a : 𝓞 K) :
    P.overMap A (Over.ofR P.R a) = Over.ofR _ a := by
  simp [P.overMap_eq]

lemma extend_induct (B : Submodule (W p A) (L → Over K (W p A)))
    (base : ∀ x ∈ X, P.overMap A ∘ x ∈ B)
    {y} (hy : y ∈ extend X A) : y ∈ B := by
  suffices ∀ a : Over K (W p A), a • y ∈ B from (one_smul (Over K (W p A)) y) ▸ this 1
  induction hy using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ih jh => exact fun a => by rw [smul_add]; exact add_mem (ih a) (jh a)
  | smul _ _ _ ih => exact fun a => by rw [smul_smul]; exact ih _
  | mem _ m =>
    rcases m with ⟨x,hx,rfl⟩
    intro a
    have act (u : W p A) (t : 𝓞 K) :
        (Over.ofL K u * Over.ofR _ t) • (P.overMap A ∘ x) ∈ B := by
      have e : (Over.ofL K u * Over.ofR _ t) • (P.overMap A ∘ x) =
          u • (P.overMap A ∘ (Over.ofR P.R t • x)) := by
        funext
        simp only [Pi.smul_apply,Function.comp_apply, smul_eq_mul,map_mul,P.oveR,
          Over.ofL, mul_assoc]
        exact (Algebra.smul_def _ _).symm
      rw [e]
      exact B.smul_mem _ (base _ (X.smul_mem _ hx))
    rw [← Over.expand (RingOfIntegers.basis K) a, Finset.sum_smul]
    exact sum_mem (fun _ _ => act _ _)


variable (b : Basis ι ℤ (𝓞 K))

lemma xray_over (x : L → P.T) :
    xray b (P.overMap A ∘ x) = P.wmap A ∘ xray b x := by
  funext i
  rw [xray_apply, Function.comp_apply,P.overMap_eq,Over.coord_map,Over.coord_map]
  rfl

variable [Fintype L]

lemma extended_dot (D : P.Pane) {y} (hy : y ∈ extend X A)
    {r} (hr : r ∈ D.dual (flat b X)) :
    (P.wmap A ∘ r) ⬝ᵥ xray b y ∈ D.ideal.map (P.wmap A) := by
  let f : (L → Over K (W p A)) →ₗ[W p A] W p A :=
    (dotProductBilin (W p A) (W p A) (P.wmap A ∘ r)).comp (xray b).toLinearMap
  let B := Submodule.comap f (D.ideal.map (P.wmap A))
  refine extend_induct B (fun x hx => ?_) hy
  change (P.wmap A ∘ r) ⬝ᵥ xray b (P.overMap A ∘ x) ∈ D.ideal.map (P.wmap A)
  have e : P.wmap A (r ⬝ᵥ xray b x) = (P.wmap A ∘ r) ⬝ᵥ (P.wmap A ∘ xray b x) := by
    simp [dotProduct]
  rw [xray_over, ← e]
  exact Ideal.mem_map_of_mem _ (hr _ ((xray_flat b).mpr hx))
end OAI.NumberTheory.RankCircuits.WPrism
