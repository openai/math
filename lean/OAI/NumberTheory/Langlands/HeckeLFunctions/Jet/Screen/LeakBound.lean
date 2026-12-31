module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Leaks.Leak
public import OAI.NumberTheory.Langlands.SbFactor
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import Mathlib.Tactic.LinearCombination

/-!
# Intersection leak bound

We compare:
* a pencil of mixed tapes,
* a pencil of double jets,
* evaluation map between these,
* intersections: a *subdiagram* in double jets.

At split widths evaluation image is intersection exactly. At larger
widths evaluation image is contained therein, by surjective pencils.
We bound the discrepancy in rank by an error from one large split
kernel. Between successive widths only need inequalities.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ED
open scoped Ac

variable {C : Ac.{0}} [Abel C] {d : ℕ}
variable [Division] {D : Set (Width (Spread d))} {T : Target C}
variable {A B : Diagram (Spread d) C} {v : ∀ W, Mor (A W) (B W)}
variable {I : ∀ W, Sb (B W)}

structure Screen (T : Target C) (D : Set (Width (Spread d)))
    (A B : Diagram (Spread d) C) (v : ∀ W, Mor (A W) (B W))
    (I : ∀ W, Sb (B W)) : Prop where
  mem {W} : W.Nonneg → W ∈ D
  effective : T.Effective
  short {X Y Z : C} {i : Mor X Y} {p : Mor Y Z} : T.short i p → ShortExactA i p
  source : IsPencil T D A
  target : IsPencil T D B
  natural : A.Natural B D v
  sends : ∀ ⦃W V⦄, W ∈ D → V ∈ D → ∀ f : Division.Arrow W V, (B.map f).Sends (I W) (I V)
  split (r : ℚ) : 0 ≤ r → I (r • major d) = (v _).range

namespace Screen

variable (h : Screen T D A B v I)
variable {W Y Z : Width (Spread d)}
include h

private theorem nat {W Y} (hW : W ∈ D) (hY : Y ∈ D)
    (f : Division.Arrow W Y) (x : El (A W)) :
    v Y (A.map f x) = B.map f (v W x) := by
  rw [← Mor.seq_apply, h.natural hW hY, Mor.seq_apply]

open bip

private theorem onto (hY : Y ∈ D) (hZ : Z ∈ D) (inc : (v Y).range ≤ I Y)
    {s t : Division.Arrow Y Z} (epi : (desc (-A.map t) (A.map s)).Epic) :
    (v Z).range ≤ (desc (-B.map t) (B.map s)).push ((I Y).prod (I Y)) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := epi x
  refine ⟨pair (v Y (fst.act y)) (v Y (snd.act y)), ?_, ?_⟩
  · rw [Sb.mem_prod, fst_pair, snd_pair]; exact ⟨inc ⟨_,rfl⟩, inc ⟨_,rfl⟩⟩
  · simp [h.nat hY hZ]

variable [PencilExtension.{0}]

theorem reaches (x : Spread d → GaussRat)
    (hW : W ∈ D) (hY : W + twice x ∈ D) (hZ : W + twice x + twice x ∈ D)
    (inc : (v (W + twice x)).range ≤ I _) :
    (v (W + twice x + twice x)).range ≤ I _ := by
  refine le_trans (h.onto hY hZ inc
    (h.short (h.source.pencil_sq h.effective hW x hY hZ)).epic) ?_
  rintro _ ⟨y,⟨h₁,h₂⟩,rfl⟩
  simp only [desc_apply, Mor.neg_apply]
  exact (I _).add_mem ((I _).neg_mem (h.sends hY hZ _ h₁)) (h.sends hY hZ _ h₂)

variable (ℓ : Length C ℝ)

omit [PencilExtension] in
private theorem ker (hW : W ∈ D) (hY : Y ∈ D)
    {s t : Division.Arrow W Y} (ha : (bip.lift (A.map s) (A.map t)).Monic) :
    ℓ.sb (v W).ker ≤ 2 * ℓ.sb (v Y).ker := by
  rw [← ℓ.sb_push_monic ha, two_mul, ← ℓ.sb_prod]
  apply ℓ.sb_mono
  rintro _ ⟨x,hx,rfl⟩
  simp [h.nat hW hY, show v W x = 0 from hx]

omit [PencilExtension] in
private theorem exc (hW : W ∈ D) (hY : Y ∈ D) (hZ : Z ∈ D)
    (inc : (v Y).range ≤ I Y)
    {s t : Division.Arrow W Y} {s' t' : Division.Arrow Y Z}
    (ha : ShortExactA (bip.lift (A.map s) (A.map t)) (desc (-A.map t') (A.map s')))
    (hb : ShortExactA (bip.lift (B.map s) (B.map t)) (desc (-B.map t') (B.map s'))) :
    ℓ.sb (I W) - ℓ.rk (v W) ≤
      2 * (ℓ.sb (I Y) - ℓ.rk (v Y)) + ℓ.sb (v Z).ker := by
  let ip := (I Y).prod (I Y)
  let p := desc (-B.map t') (B.map s')
  have e : ℓ.rk (v Z) ≤ ℓ.sb (p.push ip) :=
    ℓ.sb_mono (h.onto hY hZ inc ha.epic)
  have n : ℓ.sb (I W) ≤ ℓ.sb (ip ⊓ p.ker) := by
    rw [← ℓ.sb_push_monic hb.monic]
    apply ℓ.sb_mono
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨?_,(hb.exact _).mpr ⟨_,rfl⟩⟩
    simpa [ip] using And.intro (h.sends hW hY s hx) (h.sends hW hY t hx)
  have b : ℓ.sb (p.push ip) + ℓ.sb (ip ⊓ p.ker) = ℓ.sb (I Y) + ℓ.sb (I Y) := by
    rw [ℓ.sb_push_add]; exact ℓ.sb_prod _ _
  have a := ℓ.add ha
  rw [ℓ.bip] at a
  linear_combination n + e + b + h.ker ℓ hW hY ha.monic + a - ℓ.ker_add_rk (v W)
    + 2 * ℓ.ker_add_rk (v Y) - ℓ.ker_add_rk (v Z)

theorem leaks (inc : ∀ W : Width (Spread d), W.Nonneg → (v W).range ≤ I W) :
    Leaks (fun W => ℓ.sb (v W).ker) (fun W => ℓ.sb (I W) - ℓ.rk (v W)) where
  kernel_nonneg _ := ℓ.sb_nonneg _
  excess_nonneg hW := sub_nonneg.mpr (ℓ.sb_mono (inc _ hW))
  kernel hX x := by
    have hY := hX.add (twice_nonneg x)
    exact h.ker ℓ (h.mem hX) (h.mem hY) (h.short
      (h.source.pencil_sq h.effective (h.mem hX) x (h.mem hY)
        (h.mem (hY.add (twice_nonneg x))))).monic
  excess hX x := by
    have hY := hX.add (twice_nonneg x)
    have hW := h.mem hX
    have hZ := h.mem (hY.add (twice_nonneg x))
    exact h.exc ℓ hW (h.mem hY) hZ (inc _ hY)
      (h.short (h.source.pencil_sq h.effective hW x (h.mem hY) hZ))
      (h.short (h.target.pencil_sq h.effective hW x (h.mem hY) hZ))
  split r hr := by rw [h.split r hr]; exact sub_self _

end Screen
end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
