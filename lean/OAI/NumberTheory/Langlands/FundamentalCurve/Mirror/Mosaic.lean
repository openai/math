module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.CurveOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Full
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Collect

/-! A direct sum of badges with elliptic grids. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


open Filter Fold

variable {C : Ac.{0}} [Space C] [Phases]

/-- A direct sum of tiles, sharing one probe space L. -/
structure Mosaic (L : Type) [AddCommGroup L] (X : C) where
  ι : Type
  [fin : Fintype ι]
  piece : ι → C
  tile : ∀ i, Tile L (piece i)
  split : BiproData.On piece X

attribute [instance] Mosaic.fin

variable [Abel C] [Division] [TorsionData] [UnaryLaws]
variable {X : C} {L : Type} [AddCommGroup L]

namespace Mosaic

variable (a : Mosaic L X)

def curve (x : L) (d : ℤ) (u : P) : Tape P X :=
  Tape.collect a.split (fun i => (a.tile i).roll x d u)

def ribbon (x : L) : Ribbon X := ⟨a.curve x⟩

lemma mem_curve {x d u f} : f ∈ a.curve x d u ↔
    ∀ i, (fun s => a.split.proj i (f s)) ∈ (a.tile i).roll x d u :=
  Tape.mem_collect ..

lemma proj {x d u f} (hf : f ∈ a.curve x d u) (i) :
    (fun s => a.split.proj i (f s)) ∈ (a.tile i).roll x d u :=
  a.mem_curve.mp hf i

lemma scale {x d u f} (hf : f ∈ a.curve x d u) (k : ℤ) :
    (fun s => f (k*s)) ∈ a.curve (k • x) (k^2*d) (k*u) :=
  a.mem_curve.mpr (fun i => (a.tile i).roll_scale (a.proj hf i) k)

lemma law [PhaseLaws] (x : L) : (a.ribbon x).Law where
  deck hf s _ hl := Fold.ext a.split (fun i => by
    rw [Space.map_smul]
    exact (a.tile i).roll_deck (a.proj hf i) s hl)
  shift hf s := a.mem_curve.mpr (fun i => (a.tile i).roll_shift (a.proj hf i) s)
  mul hf _ _ _ hg := a.mem_curve.mpr (fun i => by
    simp only [Space.map_smul]
    exact (a.tile i).roll_mul_code (a.proj hf i) hg)
  div {d u f} hf {b} hz := by
    choose g hg hg' using fun i =>
      (a.tile i).roll_div (a.proj hf i) (a := b) (by simp [hz])
    exact ⟨_, Tape.tuple_collect (D := a.split) hg, fun s =>
      Fold.ext a.split (fun i => by simp [hg'])⟩

lemma detect {J : Type} [Fintype J] {e : J → P} (he : Function.Injective (red ∘ e))
    {x d u} (hd : ∀ i, d + (a.tile i).q x < Fintype.card J)
    {f} (hf : f ∈ a.curve x d u) (hz : ∀ j, f (e j) = 0) : f = 0 := by
  funext s
  exact Fold.ext a.split (fun i => by
    simpa using congrFun ((a.tile i).roll_detect he (hd i) (a.proj hf i) (by simp [hz])) s)

variable [Measured C]

omit [Division] [TorsionData] [UnaryLaws] in
lemma len_sum : len C X = ∑ i, len C (a.piece i) :=
  ((len C).iso a.split.data.iso).trans ((len C).apply_bipro _)

def total (x : L) : ℝ := ∑ i, ((a.tile i).q x : ℝ) * len C (a.piece i)

lemma mass {x d} (hd : ∀ i, 0 < d + (a.tile i).q x) (u) :
    (a.curve x d u).mass = d * len C X + a.total x := by
  rw [curve, Tape.mass_collect, a.len_sum, Finset.mul_sum, total, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by rw [← add_mul]; exact (a.tile i).roll_mass (hd i) u)

lemma full [PhaseLaws] (x : L) : (a.ribbon x).Full (a.total x) where
  toLaw := a.law x
  high := by
    have : ∀ᶠ d in atTop, ∀ i, 0 < d + (a.tile i).q x :=
      eventually_all.mpr (fun i => (eventually_gt_atTop (-((a.tile i).q x))).mono
        (fun _ h => by omega))
    exact this.mono (fun _ hd => a.mass hd)

omit [Division] [TorsionData] [UnaryLaws] in
lemma total_scale (x : L) (k : ℤ) : a.total (k • x) = (k:ℝ)^2 * a.total x := by
  simp [total,Tile.q,Badge.q_smul,mul_assoc,Finset.mul_sum]

end Mosaic

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
