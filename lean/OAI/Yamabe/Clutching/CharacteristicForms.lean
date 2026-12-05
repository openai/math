module

public import OAI.Yamabe.Clutching.ChernWeil
import OAI.Yamabe.Clutching.Transgression
import OAI.Yamabe.Monopole.GaugeGroupAd

namespace OAI

/-!
Form identities for `AdjointGaugeGroup`. Thin layer instantiating generic
Chern–Weil theory with the pairing on a gauge node.
-/

public section
noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Clutching

open CharacteristicForms
open Manifolds Monopole Set
open scoped Yamabe.NormedInstances

open scoped RealInnerProductSpace

theorem cwPair_symm (i x y) : chargePairing i x y = chargePairing i y x := by
  rw [cwPair_apply, cwPair_apply, real_inner_comm]

theorem cwPair_Ad (i) (g : AdjointGaugeGroup) (x y : GaugeAlgebra) :
    chargePairing i (Lie.Ad AdjointGaugeGroup g x) (Lie.Ad AdjointGaugeGroup g y) = chargePairing i x y := by
  change chargePairing i (AdjointGaugeGroup.ad g x) (AdjointGaugeGroup.ad g y) = _
  rw [cwPair_apply, cwPair_apply, AdjointGaugeGroup.node_ad, AdjointGaugeGroup.node_ad, AdjointGaugeGroup.inner_ad]

private def nodePair (i : Node) : Pairing AdjointGaugeGroup where
  pair := chargePairing i
  symm := cwPair_symm i
  invariant := cwPair_Ad i

theorem cwPair_ad (i) (x y z : GaugeAlgebra) :
    chargePairing i (Lie.ad AdjointGaugeGroup x y) z = chargePairing i x (Lie.ad AdjointGaugeGroup y z) :=
  (nodePair i).pair_ad x y z

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set X} {x : X} {B : Bundle X AdjointGaugeGroup} {A A₀ A₁ A₂ : Connection X AdjointGaugeGroup}

theorem connectionSquare_apply (a : Form X GaugeAlgebra 1) (x) (v : Fin 2 → E) :
    connectionSquare a x v = Lie.ad AdjointGaugeGroup (a x ![v 0]) (a x ![v 1]) :=
  Pairing.square_apply (G := AdjointGaugeGroup) a x v

theorem chernSimonsWithin_self (i) : chernSimonsWithin B A A s i = 0 :=
  (nodePair i).edge_self (B := B) (A := A) (s := s)

theorem chernSimonsWithin_swap (i) :
    chernSimonsWithin B A₁ A₀ s i = -(chernSimonsWithin B A₀ A₁ s i) :=
  (nodePair i).edge_swap (B := B) (A₀ := A₀) (A₁ := A₁) (s := s)

theorem chernWeilWithin_eval (i) (x) (v : Fin 4 → E) : chernWeilWithin B A s i x v =
    let F := B.curvatureWithin A s x
    4 * (chargePairing i (F ![v 0, v 1]) (F ![v 2, v 3]) -
         chargePairing i (F ![v 0, v 2]) (F ![v 1, v 3]) +
         chargePairing i (F ![v 0, v 3]) (F ![v 1, v 2])) :=
  (nodePair i).four_eval (B := B) (A := A) (s := s) (x := x) v

theorem chernSimonsWithin_eval (i) (x) (v : Fin 3 → E) : chernSimonsWithin B A₀ A₁ s i x v =
    let a := A₁ x - A₀ x
    let K := B.curvatureWithin A₀ s x + B.curvatureWithin A₁ s x -
      (3⁻¹ : ℝ) • connectionSquare (connectionDifference A₀ A₁) x
    2 * (chargePairing i (a (v 0)) (K ![v 1, v 2]) +
         chargePairing i (a (v 1)) (K ![v 2, v 0]) +
         chargePairing i (a (v 2)) (K ![v 0, v 1])) :=
  (nodePair i).edge_eval (B := B) (A₀ := A₀) (A₁ := A₁) (s := s) (x := x) v

theorem chernWeilWithin_zero_of_curvW_zero (hf : B.curvatureWithin A s x = 0) (i) :
    chernWeilWithin B A s i x = 0 :=
  (nodePair i).four_zero hf

variable [FiniteDimensional ℝ E] [RegularModel X ⊤]

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
/-- Chern–Simons in a global trivialization. -/
theorem chernSimonsWithin_triv_eval (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (_hA : (1 : Bundle X AdjointGaugeGroup).SmoothConnectionWithin 1 A s x)
    (i) (v : Fin 3 → E) :
    chernSimonsWithin 1 0 A s i x v =
      let d := exteriorDerivativeWithin (fun y => Alternating.of1 (A y)) s x
      let a := A x
      2 * (chargePairing i (a (v 0)) (d ![v 1, v 2]) +
           chargePairing i (a (v 1)) (d ![v 2, v 0]) +
           chargePairing i (a (v 2)) (d ![v 0, v 1])) +
      4 * chargePairing i (a (v 0)) (Lie.ad AdjointGaugeGroup (a (v 1)) (a (v 2))) :=
  (nodePair i).triv_eval (A := A) hx hs v

omit [FiniteDimensional ℝ E] in
theorem vw_chernWeilWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    {n : ℕ∞} (hA : B.SmoothConnectionWithin (n+1) A s x) (i) :
    ((1 : VectorBundle X ℝ).forms 4).SmoothSectionWithin n (chernWeilWithin B A s i) s x :=
  (nodePair i).vw_four ⟨hx, hs, hB⟩ hA

omit [FiniteDimensional ℝ E] in
theorem smoothSection_chernWeil (hB : B.Regular ⊤) {n : ℕ∞}
    (hA : B.SmoothConnection (n+1) A) (i) :
    ((1 : VectorBundle X ℝ).forms 4).SmoothSection n (chernWeil B A i) :=
  fun x => vw_chernWeilWithin (mem_univ x) uniqueDiffOnLeaves_univ (hB x) (hA x) i

omit [FiniteDimensional ℝ E] in
theorem vw_chernSimonsWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    {n : ℕ∞} (h0 : B.SmoothConnectionWithin (n+1) A₀ s x) (h1 : B.SmoothConnectionWithin (n+1) A₁ s x) (i) :
    ((1 : VectorBundle X ℝ).forms 3).SmoothSectionWithin n (chernSimonsWithin B A₀ A₁ s i) s x :=
  (nodePair i).vw_edge ⟨hx, hs, hB⟩ h0 h1

omit [FiniteDimensional ℝ E] in
theorem smoothSection_chernSimons (hB : B.Regular ⊤) {n : ℕ∞}
    (h0 : B.SmoothConnection (n+1) A₀) (h1 : B.SmoothConnection (n+1) A₁) (i) :
    ((1 : VectorBundle X ℝ).forms 3).SmoothSection n (chernSimons B A₀ A₁ i) :=
  fun x => vw_chernSimonsWithin (mem_univ x) uniqueDiffOnLeaves_univ (hB x) (h0 x) (h1 x) i

omit [FiniteDimensional ℝ E] in
/-- Chern–Simons transgression identity. -/
theorem drW_chernSimonsWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (h0 : B.SmoothConnectionWithin 2 A₀ s x) (h1 : B.SmoothConnectionWithin 2 A₁ s x) (i) :
    exteriorDerivativeWithin (chernSimonsWithin B A₀ A₁ s i) s x = chernWeilWithin B A₁ s i x - chernWeilWithin B A₀ s i x :=
  (nodePair i).dr_edge ⟨hx, hs, hB⟩ h0 h1

omit [FiniteDimensional ℝ E] in
theorem dr_chernSimons (hB : B.Regular ⊤) (h0 : B.SmoothConnection 2 A₀)
    (h1 : B.SmoothConnection 2 A₁) (i) :
    exteriorDerivative (chernSimons B A₀ A₁ i) = chernWeil B A₁ i - chernWeil B A₀ i :=
  funext fun x => drW_chernSimonsWithin (mem_univ x) uniqueDiffOnLeaves_univ (hB x) (h0 x) (h1 x) i

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem vw_cornerTransgression (_hx : x ∈ s) (_hs : UniqueDiffOnLeaves s)
    (_hB : B.RegularWithin ⊤ s x)
    {n : ℕ∞} (h0 : B.SmoothConnectionWithin n A₀ s x) (h1 : B.SmoothConnectionWithin n A₁ s x) (h2 : B.SmoothConnectionWithin n A₂ s x) (i) :
    ((1 : VectorBundle X ℝ).forms 2).SmoothSectionWithin n (cornerTransgression A₀ A₁ A₂ i) s x :=
  (nodePair i).vw_corner h0 h1 h2

omit [FiniteDimensional ℝ E] in
/-- Chern–Simons triangle identity. -/
theorem drW_cornerTransgression (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (h0 : B.SmoothConnectionWithin 1 A₀ s x) (h1 : B.SmoothConnectionWithin 1 A₁ s x) (h2 : B.SmoothConnectionWithin 1 A₂ s x) (i) :
    exteriorDerivativeWithin (cornerTransgression A₀ A₁ A₂ i) s x =
      chernSimonsWithin B A₀ A₁ s i x + chernSimonsWithin B A₁ A₂ s i x - chernSimonsWithin B A₀ A₂ s i x :=
  (nodePair i).dr_corner ⟨hx, hs, hB⟩ h0 h1 h2

variable {B' : Bundle X AdjointGaugeGroup} {u : X → AdjointGaugeGroup}

section

omit [FiniteDimensional ℝ E]

theorem chernWeilWithin_gaugeW (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hB : B.RegularWithin ⊤ s x) (hB' : B'.RegularWithin ⊤ s x) (hu : B.SmoothBundleMapWithin B' 2 u s x)
    (hA : B.SmoothConnectionWithin 1 A s x) (i) :
    chernWeilWithin B' (B.gaugeWithin B' u A s) s i x = chernWeilWithin B A s i x :=
  (nodePair i).four_gauge hx hs hB hB' hu hA

theorem chernWeil_gauge (hB : B.Regular ⊤) (hB' : B'.Regular ⊤) (hu : B.SmoothBundleMap B' 2 u)
    (hA : B.SmoothConnection 1 A) (i) :
    chernWeil B' (B.gauge B' u A) i = chernWeil B A i :=
  funext fun x => chernWeilWithin_gaugeW (mem_univ x) uniqueDiffOnLeaves_univ (hB x) (hB' x) (hu x) (hA x) i

theorem chernWeilWithin_potW (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hB : B.RegularWithin ⊤ s x) (hu : B.SmoothFrameWithin 2 u s x)
    (hA : B.SmoothConnectionWithin 1 A s x) (i) :
    chernWeilWithin 1 (B.potentialWithin u A s) s i x = chernWeilWithin B A s i x :=
  chernWeilWithin_gaugeW hx hs hB Bundle.regularWithin_one hu.smoothBundleMapWithin.inv hA i

theorem chernWeil_pot (hB : B.Regular ⊤) (hu : B.SmoothFrame 2 u)
    (hA : B.SmoothConnection 1 A) (i) :
    chernWeil 1 (B.potential u A) i = chernWeil B A i :=
  funext fun x => chernWeilWithin_potW (mem_univ x) uniqueDiffOnLeaves_univ (hB x) (hu x) (hA x) i

theorem chernSimonsWithin_gaugeW (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hB : B.RegularWithin ⊤ s x) (hB' : B'.RegularWithin ⊤ s x) (hu : B.SmoothBundleMapWithin B' 2 u s x)
    (h0 : B.SmoothConnectionWithin 1 A₀ s x) (h1 : B.SmoothConnectionWithin 1 A₁ s x) (i) :
    chernSimonsWithin B' (B.gaugeWithin B' u A₀ s) (B.gaugeWithin B' u A₁ s) s i x = chernSimonsWithin B A₀ A₁ s i x :=
  (nodePair i).edge_gauge hx hs hB hB' hu h0 h1

theorem chernSimons_gauge (hB : B.Regular ⊤) (hB' : B'.Regular ⊤) (hu : B.SmoothBundleMap B' 2 u)
    (h0 : B.SmoothConnection 1 A₀) (h1 : B.SmoothConnection 1 A₁) (i) :
    chernSimons B' (B.gauge B' u A₀) (B.gauge B' u A₁) i = chernSimons B A₀ A₁ i :=
  funext fun x => chernSimonsWithin_gaugeW (mem_univ x) uniqueDiffOnLeaves_univ (hB x) (hB' x) (hu x) (h0 x) (h1 x) i

theorem chernSimonsWithin_potW (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hB : B.RegularWithin ⊤ s x) (hu : B.SmoothFrameWithin 2 u s x)
    (h0 : B.SmoothConnectionWithin 1 A₀ s x) (h1 : B.SmoothConnectionWithin 1 A₁ s x) (i) :
    chernSimonsWithin 1 (B.potentialWithin u A₀ s) (B.potentialWithin u A₁ s) s i x = chernSimonsWithin B A₀ A₁ s i x :=
  chernSimonsWithin_gaugeW hx hs hB Bundle.regularWithin_one hu.smoothBundleMapWithin.inv h0 h1 i

theorem chernSimons_pot (hB : B.Regular ⊤) (hu : B.SmoothFrame 2 u)
    (h0 : B.SmoothConnection 1 A₀) (h1 : B.SmoothConnection 1 A₁) (i) :
    chernSimons 1 (B.potential u A₀) (B.potential u A₁) i = chernSimons B A₀ A₁ i :=
  funext fun x => chernSimonsWithin_potW (mem_univ x) uniqueDiffOnLeaves_univ (hB x) (hu x) (h0 x) (h1 x) i

end

variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [RegularModel Y ⊤]
variable {f : Y → X} {t : Set Y} {y : Y}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem chernWeilWithin_pullW (hy : y ∈ t) (ht : UniqueDiffOnLeaves t) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 2 f t y) (hm : MapsTo f t s) (hB : B.RegularWithin ⊤ s (f y))
    (hA : B.SmoothConnectionWithin 1 A s (f y)) (i) :
    chernWeilWithin (B.pull f) (Connection.pullWithin f t A) t i y =
      pullFormWithin f t (chernWeilWithin B A s i) y :=
  (nodePair i).four_pull hy ht hs hf hm hB hA

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem chernWeil_pull (hf : Smooth 2 f) (hB : B.Regular ⊤)
    (hA : B.SmoothConnection 1 A) (i) :
    chernWeil (B.pull f) (Connection.pull f A) i = pullForm f (chernWeil B A i) :=
  funext fun y => chernWeilWithin_pullW (mem_univ y) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (hf y) (mapsTo_univ _ _)
    (hB (f y)) (hA (f y)) i

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem chernSimonsWithin_pullW (hy : y ∈ t) (ht : UniqueDiffOnLeaves t) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 2 f t y) (hm : MapsTo f t s) (hB : B.RegularWithin ⊤ s (f y))
    (h0 : B.SmoothConnectionWithin 1 A₀ s (f y)) (h1 : B.SmoothConnectionWithin 1 A₁ s (f y)) (i) :
    chernSimonsWithin (B.pull f) (Connection.pullWithin f t A₀) (Connection.pullWithin f t A₁) t i y =
      pullFormWithin f t (chernSimonsWithin B A₀ A₁ s i) y :=
  (nodePair i).edge_pull hy ht hs hf hm hB h0 h1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem chernSimons_pull (hf : Smooth 2 f) (hB : B.Regular ⊤)
    (h0 : B.SmoothConnection 1 A₀) (h1 : B.SmoothConnection 1 A₁) (i) :
    chernSimons (B.pull f) (Connection.pull f A₀) (Connection.pull f A₁) i = pullForm f (chernSimons B A₀ A₁ i) :=
  funext fun y => chernSimonsWithin_pullW (mem_univ y) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (hf y) (mapsTo_univ _ _)
    (hB (f y)) (h0 (f y)) (h1 (f y)) i

end Yamabe.Clutching

end
end
end OAI
