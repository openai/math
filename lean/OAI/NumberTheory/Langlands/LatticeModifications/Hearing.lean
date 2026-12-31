module

public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.Fr.Clear
public import OAI.NumberTheory.Langlands.Fr.Bridge
public import OAI.NumberTheory.Langlands.Digit.FiberAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI

/-!
# Hearing a single row

Explicit non-vacuity and digit recipe, at **any** precision and rate.
Uses theorem APIs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Matrix EN Digit Compression ArithmeticIntersections.Meters
open Traj (Env)

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  {H : Geo finiteKit} {A : Lab finiteKit}

/-- Single row played using the actual digit input and compression. -/
structure Heard (P : PhysicalModel p H) (w : ℝ) (z : Msg ι Unit A)
    (Λ : Period ι) (M : ℝ → Fr p ι) (t : ℝ) : Prop where
  bounds : ∃ E : Env p ι, E.Λ = Λ ∧ Fr.Bounds E.g E.b M t
  plays (E : Env p ι) : E.Λ = Λ → Fr.Bounds E.g E.b M t →
    IsShell (E.path M t) ∧ OK w z E.dest t (E.point P M t) ∧
    played P z Λ M t = compress z E.dest t (P.read E.lab (E.path M t))

theorem Player.heard [Fr.API p] [PlayedAPI] {P : PhysicalModel p H} {w : ℝ}
    (k : Player P w) (Λ : Period ι) {z : Msg ι Unit A} (hz : z.Valid)
    {M : ℝ → Fr p ι} (hM : StepOn M (slit p)) {t : ℝ} (ht : 0 ≤ t) :
    Heard P w z Λ M t where
  bounds := by
    obtain ⟨_,h⟩ := (Fr.eventually_bounds 1 hM t).exists
    exact ⟨⟨Λ,_,_⟩,rfl,h⟩
  plays E e h := e ▸ ⟨((Fr.path_ray h).window ⟨ht,le_rfl⟩).valid, (k.play ι).ok E hz ht h,
    (k.play ι).played_eq E hz ht h⟩

namespace Traj.Env
open Fr

/-- Test along the rational columns is precisely membership at that depth. -/
theorem dp_mem_path [ShapeAPI p] (E : Env p ι) {M : ℝ → Fr p ι} {t : ℝ}
    (h : Bounds E.g E.b M t) {u : ℝ} (hu : u ∈ slit p) (a : ι → AinfC p) :
    dp E.g E.b a ∈ E.path M t u ↔
    cols (rat E.g).val a ∈ span (t * Real.exp (-u)) (M u) := by
  refine ⟨?_, fun ha => ⟨a, ha,rfl⟩⟩
  rintro ⟨b,hb,he⟩
  have hker : a - b ∈ LinearMap.ker (dp E.g E.b) :=
    LinearMap.mem_ker.mpr ((map_sub ..).trans (sub_eq_zero.mpr he.symm))
  rw [ker_dp h.le] at hker
  have hb' : cols (rat E.g).val (a - b) ∈ span (t * Real.exp (-u)) (M u) :=
    (h.lower u hu).span (Submodule.mem_sup_left hker)
  simpa using add_mem hb' hb

/-- Thus using a real depth `d` also gives the value-group limit **in length**
(from shallower depths). -/
theorem near_raw [FiberAPI] [ShapeAPI p] (E : Env p ι) [PPower p E.Rel] {x : Fr p ι}
    {d d' : ℝ} (hd' : 0 ≤ d') (he : d' ≤ d) (h : SubAt d x (rat E.g)) :
    (fiber p _).rank (raw E.g E.b x d') (raw E.g E.b x d) ≤
    |d' - d| * slope p (DA p E.Rel) := by
  let F := fiber p (DA p E.Rel)
  let X := raw E.g E.b x d
  have hv : F.valid X := (raw_between _ _ (hd'.trans he)).isLat
  have eq {u : ℝ} (hu : 0 ≤ u) (hs : u ≤ d) :
      raw E.g E.b x u = F.delta u F.std ⊔ X :=
    (raw_clip E.g E.b hu hs h).trans (sup_comm _ _)
  rw [eq hd' he, eq (hd'.trans he) le_rfl]
  exact (F.rank_sup_le (F.valid_delta _ F.valid_std) (F.valid_delta _ F.valid_std) hv).trans
    (F.rank_delta_delta_same F.valid_std _ _).le

end Traj.Env

end OAI.NumberTheory.Langlands.LatticeModifications
