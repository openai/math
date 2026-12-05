module
public import Mathlib.Analysis.Calculus.FDeriv.Affine
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Calculus.MeanValue

namespace OAI

/-!
# Triangular equation for cutting open.

Our matching equations on normal jets are triangular: the jump in each jet of residual
is determined by earlier jumps and one tangential jet jump. This module packages the
exactness, lifting and linearization consequences abstractly to keep jet bookkeeping
away from gauge-Fredholm constructions.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.Cutting

/-! ## Filling a finite vector one coordinate at a time -/

theorem rows_hit {X : Type} {m : ℕ} {T : Fin m → Type}
    (p : X → ∀ i, T i) (P : X → Prop)
    (start : ∃ x, P x)
    (step : ∀ x, P x → ∀ i d, ∃ y, P y ∧ p y i = d ∧ ∀ j < i, p y j = p x j)
    (t : ∀ i, T i) : ∃ x, P x ∧ p x = t := by
  suffices h : ∃ x, P x ∧ ∀ i : Fin m, (i : ℕ) < m → p x i = t i by
    obtain ⟨x, hx, h⟩ := h
    exact ⟨x, hx, funext fun i => h i i.isLt⟩
  suffices h : ∀ k ≤ m, ∃ x, P x ∧ ∀ i : Fin m, (i : ℕ) < k → p x i = t i from h m le_rfl
  intro k
  induction k with
  | zero =>
    obtain ⟨x, hx⟩ := start
    exact fun _ => ⟨x, hx, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    intro h
    obtain ⟨x, hx, px⟩ := ih (Nat.le_of_succ_le h)
    let i : Fin m := ⟨k, h⟩
    obtain ⟨y, hy, yi, py⟩ := step x hx i (t i)
    refine ⟨y, hy, fun j hj => ?_⟩
    have : j ≤ i := Nat.le_of_lt_succ hj
    rcases this.lt_or_eq with lt|eq
    · exact (py j lt).trans (px j lt)
    · rwa [eq]

theorem rows_zero {m : ℕ} {T : Fin m → Type} [∀ i, Zero (T i)]
    {t : ∀ i, T i} (step : ∀ i, (∀ j < i, t j = 0) → t i = 0) : t = 0 := by
  funext i
  change t i = 0
  exact wellFounded_lt.induction i step

/-! ## Affine calculus helpers -/

section
variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma aff_sub (f : X →ᴬ[ℝ] Y) (x y : X) : f.contLinear (x - y) = f x - f y :=
  f.contLinear_map_vsub x y

lemma aff_add (f : X →ᴬ[ℝ] Y) (x y : X) : f (x + y) = f.contLinear x + f y :=
  f.map_vadd y x

lemma aff_injective {f : X →ᴬ[ℝ] Y} (hf : Function.Injective f) :
    Function.Injective f.contLinear := by
  intro x y h
  have : f (x + 0) = f (y + 0) := by rw [aff_add, aff_add _ y, h]
  simpa only [add_zero] using hf this

lemma fderiv_eq_on_line
    {f g : X → Y} {f' g' : X →L[ℝ] Y} {x v : X}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (h : ∀ r : ℝ, f (r • v + x) = g (r • v + x)) : f' v = g' v := by
  let c (r : ℝ) := r • v + x
  have cx : c 0 = x := by simp [c]
  have hc : HasDerivAt c v 0 := by
    let l := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
    have : HasDerivAt (fun r => l r + x) (l 1) 0 :=
      (l.hasFDerivAt.add_const x).hasDerivAt
    rwa [show l 1 = v from one_smul _ _] at this
  have hf' : HasDerivAt (f ∘ c) (f' v) 0 :=
    (show HasFDerivAt f f' (c 0) by rwa [cx]).comp_hasDerivAt 0 hc
  have hg' : HasDerivAt (g ∘ c) (g' v) 0 :=
    (show HasFDerivAt g g' (c 0) by rwa [cx]).comp_hasDerivAt 0 hc
  rw [show f ∘ c = g ∘ c from funext h] at hf'
  exact hf'.unique hg'

end

/-! ## Triangular system -/

variable {A B X Y P : Type} {m : ℕ} {T : Fin m → Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]

/-- `a, b` include original fields/residuals into broken fields/residuals.
`p` reads normal jet and tangential trace jumps. `t` reads higher tangential jet jumps.
`d` reads residual jet jumps. -/
structure TriangularSystem (a : A →ᴬ[ℝ] X) (b : B →L[ℝ] Y) (F : X → Y)
    (p : X →ᴬ[ℝ] P) (t : ∀ i, X →ᴬ[ℝ] T i) (d : ∀ i, Y →L[ℝ] T i) : Prop where
  fields (x : X) : x ∈ Set.range a ↔ p x = 0 ∧ ∀ i, t i x = 0
  residuals (y : Y) : y ∈ Set.range b ↔ ∀ i, d i y = 0
  onto (n : P) (τ : ∀ i, T i) : ∃ x, p x = n ∧ ∀ i, t i x = τ i
  next (x : X) (i : Fin m) : p x = 0 → (∀ j < i, t j x = 0) → d i (F x) = t i x

namespace TriangularSystem

variable {a : A →ᴬ[ℝ] X} {b : B →L[ℝ] Y} {F : X → Y}
    {p : X →ᴬ[ℝ] P} {t : ∀ i, X →ᴬ[ℝ] T i} {d : ∀ i, Y →L[ℝ] T i}

theorem zero (H : TriangularSystem a b F p t d) (z : A) : p (a z) = 0 ∧ ∀ i, t i (a z) = 0 :=
  (H.fields _).1 ⟨z, rfl⟩

theorem detect (H : TriangularSystem a b F p t d) (x : X) (hp : p x = 0) (hF : F x ∈ Set.range b) :
    x ∈ Set.range a := by
  apply (H.fields x).2
  refine ⟨hp, ?_⟩
  have : (fun i => t i x) = 0 := rows_zero fun i h =>
    (H.next x i hp h).symm.trans ((H.residuals _).1 hF i)
  exact congrFun this

theorem fields' (H : TriangularSystem a b F p t d) (x : X) :
    x ∈ Set.range a.contLinear ↔ p.contLinear x = 0 ∧ ∀ i, (t i).contLinear x = 0 := by
  have r : x ∈ Set.range a.contLinear ↔ x + a 0 ∈ Set.range a := by
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z + 0, aff_add a z 0⟩
    · rintro ⟨z, hz⟩
      exact ⟨z - 0, by rw [aff_sub, hz, add_sub_cancel_right]⟩
  rw [r, H.fields]
  simp only [aff_add, (H.zero 0).1, (H.zero 0).2, add_zero]

theorem onto' (H : TriangularSystem a b F p t d) (n : P) (τ : ∀ i, T i) :
    ∃ x, p.contLinear x = n ∧ ∀ i, (t i).contLinear x = τ i := by
  obtain ⟨x, hp, ht⟩ := H.onto n τ
  refine ⟨x - a 0, ?_, fun i => ?_⟩
  · rw [aff_sub, hp, (H.zero 0).1, sub_zero]
  · rw [aff_sub, ht, (H.zero 0).2, sub_zero]

variable {z : A} {D : X →L[ℝ] Y}

theorem next' (H : TriangularSystem a b F p t d) (hD : HasFDerivAt F D (a z)) (x : X) (i : Fin m)
    (hp : p.contLinear x = 0) (ht : ∀ j < i, (t j).contLinear x = 0) :
    d i (D x) = (t i).contLinear x := by
  have hd := (d i).hasFDerivAt.comp (a z) hD
  refine fderiv_eq_on_line hd (t i).hasFDerivAt fun r => ?_
  apply H.next
  · rw [aff_add, map_smul, hp, (H.zero z).1, smul_zero, add_zero]
  · intro j hj
    rw [aff_add, map_smul, ht j hj, (H.zero z).2, smul_zero, add_zero]

theorem detect' (H : TriangularSystem a b F p t d) (hD : HasFDerivAt F D (a z)) (x : X)
    (hp : p.contLinear x = 0) (hF : D x ∈ Set.range b) :
    x ∈ Set.range a.contLinear := by
  apply (H.fields' x).2
  refine ⟨hp, ?_⟩
  have : (fun i => (t i).contLinear x) = 0 := rows_zero fun i h =>
    (H.next' hD x i hp h).symm.trans ((H.residuals _).1 hF i)
  exact congrFun this

theorem step (H : TriangularSystem a b F p t d) (hD : HasFDerivAt F D (a z)) (i : Fin m) (e : T i) :
    ∃ x, p.contLinear x = 0 ∧ d i (D x) = e ∧ ∀ j < i, d j (D x) = 0 := by
  obtain ⟨x, hp, ht⟩ := H.onto' 0 (Pi.single i e)
  have he : ∀ j < i, (t j).contLinear x = 0 := by
    intro j hj
    rw [ht, Pi.single_eq_of_ne hj.ne]
  refine ⟨x, hp, ?_, fun j hj => ?_⟩
  · rw [H.next' hD x i hp he, ht, Pi.single_eq_same]
  · exact (H.next' hD x j hp (fun k hk => he k (hk.trans hj))).trans (he j hj)

theorem lift (H : TriangularSystem a b F p t d) (hD : HasFDerivAt F D (a z)) (n : P) (y : Y) :
    ∃ x, p.contLinear x = n ∧ D x - y ∈ Set.range b := by
  suffices h : ∃ x, p.contLinear x = n ∧ (fun i => d i (D x)) = fun i => d i y by
    obtain ⟨x, hp, h⟩ := h
    refine ⟨x, hp, (H.residuals _).2 fun i => ?_⟩
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun h i)
  apply rows_hit
  · obtain ⟨x, hp, _⟩ := H.onto' n 0
    exact ⟨x, hp⟩
  · intro x hp i e
    obtain ⟨w, hw, he, h⟩ := H.step hD i (e - d i (D x))
    refine ⟨w + x, ?_, ?_, fun j hj => ?_⟩
    · rw [map_add, hw, hp, zero_add]
    · rw [map_add, map_add, he, sub_add_cancel]
    · rw [map_add, map_add, h j hj, zero_add]

/-! ## Adding boundary rows -/

variable {U V Q : Type}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Differentiated exactness after incorporating the boundary row
(`q` is tangential trace jump, `R` is the full transmission row).
Then `p` is remaining normal jump. -/
theorem attach {q : X →ᴬ[ℝ] Q} (H : TriangularSystem a b F (p.prod q) t d)
    (c : U →L[ℝ] V) (r : V →L[ℝ] Q) (ker : ∀ v, r v = 0 ↔ ∃ u, c u = v)
    (R : X → V) (row : ∀ x, r (R x) = q x)
    (z : A) (h : DifferentiableAt ℝ (fun x => (F x, R x)) (a z)) :
    let D := fderiv ℝ (fun x => (F x, R x)) (a z)
    (∀ x, D x ∈ Set.range (b.prodMap c) → p.contLinear x = 0 →
      x ∈ Set.range a.contLinear) ∧
    (∀ y n, ∃ x, D x - y ∈ Set.range (b.prodMap c) ∧ p.contLinear x = n) := by
  intro D
  let DF := ContinuousLinearMap.fst ℝ Y V ∘L D
  let DR := ContinuousLinearMap.snd ℝ Y V ∘L D
  have hF : HasFDerivAt F DF (a z) := h.hasFDerivAt.fst
  have hR : HasFDerivAt R DR (a z) := h.hasFDerivAt.snd
  have qr : q.contLinear = r ∘L DR := by
    have := r.hasFDerivAt.comp (a z) hR
    rw [show r ∘ R = q from funext row] at this
    exact q.hasFDerivAt.unique this
  constructor
  · rintro x ⟨bu, hbu⟩ hp
    apply H.detect' hF
    · refine Prod.ext hp ?_
      change q.contLinear x = 0
      rw [qr]
      exact (ker _).2 ⟨bu.2, congrArg Prod.snd hbu⟩
    · exact ⟨bu.1, congrArg Prod.fst hbu⟩
  · intro y n
    obtain ⟨x, hx, bb, hb⟩ := H.lift hF (n, r y.2) y.1
    have rv : r (DR x - y.2) = 0 := by
      have eq : q.contLinear x = r y.2 := congrArg Prod.snd hx
      rw [map_sub, ← eq, qr]
      exact sub_self _
    obtain ⟨u, hu⟩ := (ker _).1 rv
    exact ⟨x, ⟨(bb, u), Prod.ext hb hu⟩, congrArg Prod.fst hx⟩

end TriangularSystem

/-! ## Clearing normal jumps -/

/-- A velocity giving constant shift in a leading jet clears that jet globally. -/
lemma shift_along_curve
    {p : X →ᴬ[ℝ] ∀ i, T i}
    {c : ℝ → X} {c' : ℝ → X} (hc : ∀ s, HasDerivAt c (c' s) s)
    (i : Fin m) (e : T i) (he : ∀ s, p.contLinear (c' s) i = e) :
    p (c 1) i = e + p (c 0) i := by
  let π : (∀ j, T j) →L[ℝ] T i := ContinuousLinearMap.proj i
  have h (s) : HasDerivAt (fun t => p (c t) i) e s := by
    rw [← he s]
    exact π.hasFDerivAt.comp_hasDerivAt s
      (p.hasFDerivAt.comp_hasDerivAt s (hc s))
  let l := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e
  have e1 : l 1 = e := one_smul _ _
  have h' (s) : HasDerivAt (fun t => p (c t) i - l t) 0 s := by
    have := (h s).sub l.hasFDerivAt.hasDerivAt
    rwa [e1, sub_self] at this
  have := is_const_of_deriv_eq_zero
    (fun s => (h' s).differentiableAt) (fun s => (h' s).deriv) 1 0
  change p (c 1) i - l 1 = p (c 0) i - l 0 at this
  rw [e1, map_zero, sub_zero] at this
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp this

variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- Infinitesimal inputs clearing each successive normal jet. -/
def Correction (p : X →ᴬ[ℝ] ∀ i, T i) (vel : X → L →L[ℝ] X) : Prop :=
  ∀ i e, ∃ ξ, ∀ x, p.contLinear (vel x ξ) i = e ∧
    ∀ j < i, p.contLinear (vel x ξ) j = 0

lemma Correction.surjective {p : X →ᴬ[ℝ] ∀ i, T i} {vel : X → L →L[ℝ] X}
    (H : Correction p vel)
    (x : X) (n : ∀ i, T i) : ∃ ξ, p.contLinear (vel x ξ) = n := by
  suffices h : ∃ ξ, True ∧ p.contLinear (vel x ξ) = n from
    ⟨h.choose, h.choose_spec.2⟩
  refine rows_hit _ _ ⟨0, trivial⟩ ?_ n
  intro ξ _ i e
  obtain ⟨η, hη⟩ := H i (e - p.contLinear (vel x ξ) i)
  refine ⟨η + ξ, trivial, ?_, fun j hj => ?_⟩
  · rw [map_add, map_add, Pi.add_apply, (hη x).1, sub_add_cancel]
  · rw [map_add, map_add, Pi.add_apply, (hη x).2 j hj, zero_add]

/-- Every group component can normalize the field.

Here the orbit through each `g` has flows of the prescribed velocity;
implemented by multiplication by exponentials.
-/
lemma Correction.normalize {p : X →ᴬ[ℝ] ∀ i, T i} {vel : X → L →L[ℝ] X}
    {G : Type} [TopologicalSpace G]
    (H : Correction p vel)
    (f : G → X)
    (flow : ∀ g ξ, ∃ c : ℝ → G, c 0 = g ∧ Continuous c ∧
      ∀ s, HasDerivAt (f ∘ c) (vel (f (c s)) ξ) s)
    (g₀ : G) : ∃ g, Joined g₀ g ∧ p (f g) = 0 := by
  refine rows_hit _ _ ⟨g₀, Joined.refl _⟩ ?_ 0
  intro g hg i e
  obtain ⟨ξ, hξ⟩ := H i (e - p (f g) i)
  obtain ⟨c, c0, cc, hc⟩ := flow g ξ
  refine ⟨c 1, hg.trans ?_, ?_, fun j hj => ?_⟩
  · rw [← c0]
    exact ⟨⟨⟨_, cc.comp continuous_subtype_val⟩, rfl, rfl⟩⟩
  · have h := shift_along_curve hc i _ (fun s => (hξ (f (c s))).1)
    rwa [Function.comp_apply, Function.comp_apply, c0, sub_add_cancel] at h
  · have h := shift_along_curve hc j 0 (fun s => (hξ (f (c s))).2 j hj)
    rwa [Function.comp_apply, Function.comp_apply, c0, zero_add] at h

end Yamabe.TorusCap.Boundary.Cutting

end

end

end OAI
