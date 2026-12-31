module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Barrel
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Shines
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-!
# Through Earned cube, the bare wage is honored on eligible widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open Cube PIT Supply LongBridge Mandate
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I} {P : Site l y}
  [Serre.Available.{0}]

theorem till_complete (U : UFrame I) [U.CI] (p : Lamps M) :
    LengthComplete (till U p).C := by
  unfold till PIT.amber PIT.glass
  dsimp
  infer_instance

variable {n : ℕ}

/-- Witness chests for a mask: actually the prescribed chest, plus
mixed-price cube cleared in its β targets. We let callers supply chests by
equality so the arrows typecheck on the nose. -/
def Prize (r : Cab M P) (Ω : Worth.Mask S) (j : ℚ)
    (B : Box M n) (x : Vtx n → Qty) : Prop :=
  ∃ C : ∀ s, Chest (Worth.Mask S) (dial r) (B.obj s),
  (∀ s, C s = chest r Ω (x s) (B.obj s)) ∧
  ∃ d, NoGap (fun s => (C s).delta Ω j) d ∧
  ∀ s t (g : Edge s t) m,
    (C s).vault.map (C t).vault r.U (B.edge s t g) ≫ₐ (C t).beta Ω j m =
      (C s).beta Ω j m ≫ₐ d s t g

variable {r : Cab M P} {c : CurtainFor r}
  {j : ℚ} {f raw : Book r} {B : Box M n} {x : Vtx n → Qty} {k : ℝ}

/-- Any bare swell cube with prize witnesses is honored. -/
theorem Merit.honors (h : Merit r c j f raw)
    (ladle : HasLadle r.U r.bare.lamp (Worth.Mask S))
    (g : Swells (station r) B x k) (w : ∀ s, Snow P j (x s))
    (ok : ∀ Ω, 0 < Worth.mass Ω Ω → Prize r Ω j B x)
    (wide : Qty → Prop) (b : Vtx n → ℚ) :
    (f.wage wide).Honors B x b := by
  let := h.fair.ci
  let := bowl_complete r.U r.bare.lamp
  let := till_complete r.U r.lamp
  have sold := g.sold h.good w
  apply sold.honors
  intro Ω
  by_cases zero : Worth.mass Ω Ω = 0
  · apply sold.clear_zero ladle
    intro
    simp only [fee, zero, zero_mul, mul_zero]
  have pos : 0 < Worth.mass Ω Ω := lt_of_le_of_ne MeasureTheory.measureReal_nonneg (Ne.symm zero)
  obtain ⟨C, eqn, d, clear, nat⟩ := ok Ω pos
  choose mark sw using g.swell
  have pc s := h.earns pos (w s) (sw s) (eqn s)
  let α := h.fair.toGlass
  let i s := (pc s).ray.iso
  have prize : BillCube Ω
      (fun s => (C s).cash)
      (fun s m => α.α.atSub (i s) (f.k (x s) (B.obj s) m))
      (fun s t g => (C s).vault.map (C t).vault r.U (B.edge s t g))
      (fun s => (C s).delta Ω j)
      d
      (fun s => (C s).beta Ω j) :=
    ⟨fun s => ⟨_, (pc s).assembly⟩, nat⟩
  intro layer
  refine ((sold.bill ladle Ω).clears_iff prize α.scales i (fun _ _ => rfl) ?_).mpr (clear layer)
  intro s t g
  exact (α.α.atMor_eq_iff _ _).mp ((pc s).ray.natural (pc t).ray (B.edge s t g))

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
