module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.AmplifiedTransport

/-!
# Meromorphic transport, hypotheses spelling out global descent and linearity

Correspondence backing for *Arithmetic estimates* C.29 (FoilFerry).

Following the project; in particular the C.29 work FoilFerry, AmplifiedTransport
(`PoleTranslation` here adapted), Delft, SkiffPenumbra etc.; cf. also HodgeBounds.Bell's `MarkedBlock`
(locally constant change matrices on pairs).

At a single index. For descent along `p` over the good locus `G` (complement
of branch values), the argument `R x y` is to be `p x = p y ∧ p x ∈ G`.
Use with ports of the actual lifted disks, `‖δ‖ < 1`, `‖η‖ < 1` and pole
divisor as usual.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Manifest
open Matrix Filter Topology

variable {X : Type} [TopologicalSpace X] {J : Type}

/-- Descent change of coordinates: the transition `change x y` takes
columns at x to columns at y. Only used for related pairs. -/
structure Descent (R : X → X → Prop) (I : Type) [Fintype I] [DecidableEq I] where
  change : X → X → Matrix I I ℂ
  unitary {x y} (h : R x y) : change x y * (change x y)ᴴ = 1
  diagonal {x} (h : R x x) : change x x = 1
  cocycle {x y z} (h : R x y) (g : R y z) : change x z = change y z * change x y
  locally {x y} (h : R x y) :
    ∀ᶠ xy in 𝓝 (x, y), R xy.1 xy.2 → change xy.1 xy.2 = change x y

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Obey descent, as meromorphic germs (at each pair, equality of the
functions after transition, on a punctured neighborhood among related pairs). -/
def Obeys {R : X → X → Prop} (A : Descent R I) (f : X → I → ℂ) : Prop :=
  ∀ x y, R x y → ∀ᶠ xy in 𝓝[≠] (x, y), R xy.1 xy.2 →
    A.change xy.1 xy.2 *ᵥ f xy.1 = f xy.2

variable [ChartedSpace ℂ X]

structure Framed {R : X → X → Prop} (A : Descent R I)
    (P : J → Port X) (U : J → Matrix I I ℂ) : Prop where
  unitary (j) : U j * (U j)ᴴ = 1
  compatible (i j z) (hz : ‖z‖ ≤ 1) :
    A.change (MeromorphicJets.place (P i) z) (MeromorphicJets.place (P j) z) * U i = U j

/-- Linear meromorphic extension as in *Arithmetic estimates* C.29.

* Input mode k is k-l. Disk coordinates have boundary the unit circle.
  Output mode k (Taylor index) is k.
* Meromorphicity / poles for `f`: in `input`, `output`, `pole`.
* In particular the local germ conventions spell out expressions in the
  chosen frames: the chosen frames see the same germs on **all** lifts;
  meromorphic sections represented at output by holomorphic functions;
  linearity of extension includes linearity on these output germs.
-/
structure Issued (R : X → X → Prop) (P : J ⊕ J → Port X) (D : X → ℕ) (δ η : ℂ)
    (U V : J → Matrix I I ℂ) (l : ℕ) where
  system : Descent R I
  source : Framed system (fun j => P (.inl j)) U
  target : Framed system (fun j => P (.inr j)) V
  f : (I × Fin l → ℂ) → X → I → ℂ
  obeys (v) : Obeys system (f v)
  f_add (v w x) : f (v + w) =ᶠ[𝓝[≠] x] f v + f w
  f_smul (c : ℂ) (v x) : f (c • v) =ᶠ[𝓝[≠] x] c • f v
  pole (v r x) : (∀ j, x ≠ MeromorphicJets.place (P (.inl j)) δ) →
    MeromorphicJets.AtWorst (fun y => f v y r) x (D x)
  g : (I × Fin l → ℂ) → I → ℂ → ℂ
  h : (I × Fin l → ℂ) → I → ℂ → ℂ
  input (v j r) : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
    f v (MeromorphicJets.place (P (.inl j)) (δ + z)) r =
      ∑ b, U j r b * ((∑ k, v (b,k) * z ^ ((k.val : ℤ) - l)) + g v b z)
  output (v j r) : ∀ᶠ z in 𝓝 (0 : ℂ),
    f v (MeromorphicJets.place (P (.inr j)) (η + z)) r = ∑ b, V j r b * h v b z
  g_analytic (v b) : AnalyticAt ℂ (g v b) 0
  h_analytic (v b) : AnalyticAt ℂ (h v b) 0
  h_add (v w b) : h (v + w) b =ᶠ[𝓝 0] h v b + h w b
  h_smul (c : ℂ) (v b) : h (c • v) b =ᶠ[𝓝 0] c • h v b

theorem checks {R : X → X → Prop} {P : J ⊕ J → Port X} {D : X → ℕ} {δ η : ℂ}
    {U V : J → Matrix I I ℂ} {l : ℕ} (E : Issued R P D δ η U V l) (m : ℕ) :
    ∃ T : Matrix (I × Fin m) (I × Fin l) ℂ,
      (∀ v b (k : Fin m), (T *ᵥ v) (b,k) = PowerSeries.coeff k.val (taylorSeries 0 (E.h v b))) ∧
      PoleTranslation P D δ η U V T := by
  let read : (I × Fin l → ℂ) →ₗ[ℂ] I × Fin m → ℂ :=
    { toFun := fun v p => PowerSeries.coeff p.2.val (taylorSeries 0 (E.h v p.1))
      map_add' := by
        intro v w
        funext p
        rw [taylorSeries_congr (E.h_add ..), taylorSeries_add (E.h_analytic ..)
          (E.h_analytic ..), map_add]
        rfl
      map_smul' := by
        intro c v
        funext p
        rw [taylorSeries_congr (E.h_smul ..), taylorSeries_smul, map_smul]
        rfl }
  refine ⟨LinearMap.toMatrix' read, fun v b k => ?_, fun a k => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]
    rfl
  · let v : I × Fin l → ℂ := Pi.single (a,k) 1
    refine ⟨_, _, _, E.pole v, E.g_analytic v, E.h_analytic v, fun b n => ?_, ?_, E.output v⟩
    · rw [LinearMap.toMatrix'_apply]
      rfl
    · intro j r
      filter_upwards [E.input v j r] with z hz
      rw [hz]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : b = a <;> simp [v, Pi.single_apply, h]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Manifest
