module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Game
import OAI.NumberTheory.Transcendence.Shared.Einstein

/-!
# Paying for low-side recovery

Two protocols as tensor restrictions:

* When using a regular low gate, between the gauge frames the whole
  central part of the computation is obtained using the next scalar
  register. We need passive wires in addition; in particular, to let
  the input see its position, a coarse label for the active track
  takes a detour (W–A–B).
* When using a rank loss term, we send even the carrier for this track
  on that detour. Now the gate itself can be executed at the input,
  up to factoring, so this time our A–B wire is thin.

Both price estimates and asymptotics will be handled separately.
Here we check shapes and the tensor algebra.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

set_option maxSynthPendingDepth 4
open Pace Seed MvPolynomial Tiles
open scoped Matrix Kronecker

variable {L : ℕ} {t : Tiles} {p : Pace L} {Y n : Type} [Fintype Y] [DecidableEq Y]
variable [Fintype n] {e : n ↪ Lane L} {s : ℕ} {hi : Matrix n n ℂ}

open Shape

/-! ## Paying for a sum with broadcast from B -/

def broadcast (J : Type) [Fintype J] : (mesh Unit J J J).Idx → ℂ :=
  meshTensor Unit J J J

theorem res_broadcast {P : Type} [CommSemiring P] {X Z : Shape} {J : Type} [Fintype J]
    {f : X.Idx → P} {g : J → Z.Idx → P}
    (φ : ℂ →+* P) (h : ∀ j, Res f (g j)) :
    Res (tmul f (φ ∘ broadcast J)) (∑ j, g j) := by
  classical
  choose F hF using h
  let q : (X.prod (mesh Unit J J J)).Local Z P := .mk
    (fun i ↦ (F i.2.2).w i.1)
    (fun i ↦ (F i.2.2).a i.1)
    (fun i k ↦ if i.2.1 = i.2.2.1 ∧ i.2.1 = i.2.2.2 then (F i.2.1).b i.1 k else 0)
    (fun i ↦ (F i.2).c i.1)
  refine ⟨q, funext fun x ↦ ?_⟩
  simp only [hF, Finset.sum_apply, act, tmul, split, Equiv.coe_fn_mk, Local.kernel, q,
    Local.w_mk, Local.a_mk, Local.b_mk, Local.c_mk, broadcast, Function.comp_apply, meshTensor,
    map_meshTensorOver]
  simp only [meshTensorOver]
  einstein

/-! ## Resources -/

abbrev regAB (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y] :=
  Env p Y × t.Head p × t.D

abbrev regBC (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y] :=
  Env p Y × t.Deck p

abbrev regWB (t : Tiles) (L : ℕ) := t.P × t.Rest L

section
variable (t p Y)

abbrev regMesh := meshTensor t.D (regWB t L) (regAB t p Y) (regBC t p Y)

abbrev regular := tmul (regMesh t p Y) (broadcast (Rep L))

-- K₁.Idx Fintype does not need DecidableEq Y.
abbrev thinMesh (D : Type) [Fintype D] :=
  meshTensor t.Track (t.Rest L) D (Aft t p Y)

abbrev thin (D : Type) [Fintype D] := tmul (thinMesh t p Y D) (broadcast (Rep L))

end

/-- Both passive resource estimates needed by the bridge. -/
structure Allowance (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y]
    [NeZero (M p)] (s : ℕ) : Prop where
  reg : Passive L (regular t p Y) p.light (regularCost p Y (t.bundle p))
  thin {D : Type} [Fintype D]
    (h : (Fintype.card D : ℝ) ≤
      Real.exp (-100 * (R L : ℝ)) * Fintype.card (t.GateIdx p Y)) :
    Passive L (thin t p Y D) p.light (thinCost p s Y (t.bundle p))

/-! ## Expand one term of the script -/

namespace Script
variable (S : Script t p Y s (Poly L)) (j : Rep L)

local notation "GIdx" => t.GateIdx p Y
local notation "𝔽" => Fore t p Y
local notation "𝔸" => Aft t p Y
local notation "𝔹" => Call t p Y s
local notation "𝔻" => t.Deck p

local notation "fmt" => Format t p Y s
local notation "𝕡" => Poly L

section
variable (load : t.Pos → Matrix (K₀ p Y) (K₀ p Y) (Poly L))
  (mid : Call t p Y s → Matrix (Aft t p Y) (Fore t p Y) (Poly L))
  (out : Matrix (Rear t p Y) (Aft t p Y) (Poly L))

variable [NeZero (M p)]

def output : (fmt).Idx → 𝕡 :=
  exportTensor (fun b ↦ out * mid b * localAt p j load * S.feed)

def source (a : (fmt).A) (k : K₀ p Y) (d : t.D) : 𝕡 :=
  load (a.2.2.1, d) k (pack₀ a.1 a.2.1)

theorem expansion (w a b c) :
    S.output j load mid out (w, a, b, c) =
      ∑ v, ∑ k, ∑ y, S.send v w.2 * source load a k (v j).1 *
        mid b y (k, a.2.2, v) * out (rear c) y := by
  simp only [output, exportTensor, Matrix.mul_apply, localAt, Matrix.blockDiagonal_apply,
    feed, front, Matrix.kroneckerMap_apply, Matrix.one_apply, source, whereAt]
  einstein

theorem expose_symm (σ : t.Track × t.Rest L) :
    (t.expose j).symm σ j = σ.1 := by
  exact congrArg Prod.fst ((t.expose j).apply_symm_apply σ)

/-- Expansion with the active track singled out. -/
theorem expansion' (w a b c) :
    S.output j load mid out (w, a, b, c) =
      ∑ σ : t.Track × t.Rest L, ∑ k, ∑ y,
        S.send ((t.expose j).symm σ) w.2 * source load a k σ.1.1 *
        mid b y (k, a.2.2, (t.expose j).symm σ) * out (rear c) y := by
  rw [expansion, ← (t.expose j).symm.sum_comp]
  simp only [expose_symm]

theorem realize_regular {lo : Matrix n n ℂ}
    (hmid : ∀ b z z', Covered e lo (s+1) (cut (mid b) z' z)) :
    Res (tmul (raw p (s + 1) e lo) (C ∘ regMesh t p Y))
      (S.output j load mid out) := by
  classical
  choose coeff hc using hmid
  simp only [cut_apply] at hc
  let wires := mesh t.D (regWB t L) (regAB t p Y) (regBC t p Y)
  let refill (d : t.D) (l : regWB t L) := (t.expose j).symm ((d, l.1), l.2)
  let q : ((scalarShape p (s+1)).prod wires).Local fmt 𝕡 := .mk
    (fun w w' ↦ S.send (refill w.2.1 w.2.2) w'.2)
    (fun a a' ↦ ∑ i,
      if a.1 = s₀ i ∧ a.2.2 = (y₀ i, a'.2.2, a.2.1) then source load a' i a.2.1 else 0)
    (fun b b' ↦
      let ab := b.2.1
      let wb := b.2.2.1
      let bc := b.2.2.2
      coeff b' (ab.2.1, refill ab.2.2 wb) bc.2 bc.1 ab.1 b.1)
    (fun c c' ↦ ∑ i, if c.1 = s₁ i ∧ c.2.1 = y₁ i then out (rear c') (i, c.2.2) else 0)
  refine ⟨q, ?_⟩
  funext x
  rcases x with ⟨w, a, b, c⟩
  rw [expansion']
  simp_rw [Fintype.sum_prod_type (α₁ := K₁ p Y), hc]
  simp only [Shape.act, tmul, split, Equiv.coe_fn_mk, Local.kernel, q, Local.w_mk, Local.a_mk,
    Local.b_mk, Local.c_mk, Function.comp_apply, regMesh, meshTensor, map_meshTensorOver]
  simp only [meshTensorOver, wires, refill]
  einstein

variable {D : Type} [Fintype D]

theorem realize_thin (V : Matrix D GIdx 𝕡) (U : 𝔹 → 𝔸 → t.Rest L → D → 𝕡)
    (hs : ∀ b y k h σ,
      mid b y (k, h, (t.expose j).symm σ) = ∑ d, U b y σ.2 d * V d (k, h, σ.1)) :
    Res (C ∘ thinMesh t p Y D) (S.output j load mid out) := by
  let q : (mesh t.Track (t.Rest L) D 𝔸).Local fmt 𝕡 := .mk
    (fun w w' ↦ S.send ((t.expose j).symm w) w'.2)
    (fun a a' ↦ ∑ i, source load a' i a.1.1 * V a.2 (i, a'.2.2, a.1))
    (fun b b' ↦ U b' b.2.2 b.2.1 b.1)
    (fun c c' ↦ out (rear c') c)
  refine ⟨q, ?_⟩
  funext x
  rcases x with ⟨w, a, b, c⟩
  rw [expansion']
  simp only [hs, Shape.act, Local.kernel, q, Local.w_mk, Local.a_mk, Local.b_mk,
    Local.c_mk, Function.comp_apply, thinMesh, meshTensor, map_meshTensorOver]
  simp only [meshTensorOver]
  einstein

end

variable [NeZero (M p)]

theorem term_thin {D : Type} [Fintype D] (e : n ↪ Lane L)
    (U : Matrix GIdx D 𝕡) (V : Matrix D GIdx 𝕡) :
    Res (C ∘ thinMesh t p Y D) (exportTensor (S.playOne e (U * V) j)) := by
  refine S.realize_thin j S.pre (fun b ↦ S.step e j b * play j (U * V)) (S.finish j)
    V (fun b y r d ↦ ∑ i : 𝔽, S.step e j b y i *
      if (activeSplit j i).2 = r then U (activeSplit j i).1 d else 0) ?_
  intro b y k h σ
  have hsplit : activeSplit j (k, h, (t.expose j).symm σ) = ((k, h, σ.1), σ.2) := by
    simp [activeSplit, layer]
  simp only [Matrix.mul_apply, play_apply, hsplit]
  einstein

theorem sum_terms (e : n ↪ Lane L) (A : Matrix GIdx GIdx 𝕡) :
    exportTensor (S.playAll e A) = ∑ j, exportTensor (S.playOne e A j) := by
  funext x
  simp only [exportTensor, playAll, Matrix.sum_apply, Finset.sum_apply]

theorem sum_thin {D : Type} [Fintype D] (e : n ↪ Lane L)
    (U : Matrix GIdx D 𝕡) (V : Matrix D GIdx 𝕡) :
    Res (C ∘ thin t p Y D) (exportTensor (S.playAll e (U * V))) := by
  rw [thin, map_tmul, sum_terms]
  exact res_broadcast _ (fun _ ↦ S.term_thin ..)

theorem sum_regular {lo : Matrix n n ℂ} {G : t.Pos → StageGauge L Y} {F : Matrix GIdx GIdx 𝕡}
    (h : ∀ j b x y, Covered e lo (s+1) (cut (S.between G e j b * play j F) x y)) :
    Res (tmul (raw p (s+1) e lo) (C ∘ regular t p Y))
      (exportTensor (S.playAll e (gauged t p G F))) := by
  rw [regular, map_tmul, sum_terms]
  apply (res_assoc' ..).trans
  apply res_broadcast
  intro i
  rw [funext (S.gauged_one G F e i)]
  exact S.realize_regular i (S.loadAt G) (fun b ↦ S.between G e i b * play i F)
    (S.unload G i) (fun _ _ _ ↦ h ..)

variable {S}

open scoped Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

theorem Legal.low {E : Exchange t p Y e s hi} (hS : S.Legal E)
    (room : Room p s) (allow : Allowance t p Y s)
    {lo : Matrix n n ℂ} {A : Matrix GIdx GIdx 𝕡}
    (hA : LowExchange p e s lo E.move A) :
    ∃ B : Matrix GIdx GIdx 𝕡, ‖A - B‖ ≤ gateError p ∧
      LowModel p s Y (t.bundle p) e lo (exportTensor (S.playAll e B)) := by
  obtain ⟨G, F, X, hG, hF, hX, he⟩ := hA
  obtain ⟨D, i, hc, U, V, rfl⟩ := hX
  refine ⟨_, he, _, _, ?_, ⟨_, _, allow.reg, S.sum_regular (hS.covered room hG hF)⟩,
    ⟨_, _, allow.thin hc, S.sum_thin e U V⟩⟩
  funext x
  simp only [exportTensor, playAll, playOne_add, Finset.sum_add_distrib, Pi.add_apply,
    Matrix.add_apply]

end Script
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
