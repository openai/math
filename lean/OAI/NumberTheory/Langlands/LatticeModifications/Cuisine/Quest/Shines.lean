module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Ray
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Dues
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab.Wheel
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Coffer
public import OAI.NumberTheory.Langlands.Revenue

/-!
# Bare-mask contact at Era

At displayed positive widths the issue is NOT that a single summand Δ is epic;
the joint summands assemble exact income. We state the barometer independently
of layouts: only widths (Snow), and aperture.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open PIT Supply LongBridge Mandate Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I} {P : Site l y}

variable (r : Cab M P)

abbrev station : PIT.Station I := r.station P.F
abbrev CurtainFor := Curtain r.lamp r.bare.lamp

structure Fair (c : CurtainFor r) : Prop extends Glass r.U c where
  ci : r.U.CI
  full : ∀ᶠ i in r.U.f, (r.bare.lamp i).Full
  fits {x a ys m k} (z : Swell M (station r) x a ys m k) :
    (plank r.U r.bare.lamp).ok (glow r.bare.lamp a)

def dial : WheelDial r.U r.lamp where
  W := r.W
  key i k := (r.h i).alpha ((r.h i).width * (k / r.W))

variable [Serre.Available.{0}]

def chest (Ω : Worth.Mask S) (x : Qty) (a : Batch M.N) :
    Chest (Worth.Mask S) (dial r) a :=
  Clerk.coffer (s := P.s) r.wheel (dial r) r.screen Ω 0 x a

abbrev Book := Recipe r.U r.bare.lamp (Worth.Mask S)

variable {r} {c : CurtainFor r} {a : Batch M.N}

/-- Earned at a displayed chest, by exact agreement with the effective contact. -/
structure Earned (g : Glass r.U c) (Ω : Worth.Mask S) (j : ℚ)
    (C : Chest (Worth.Mask S) (dial r) a)
    (k : Worth.Mask S → Sb (meal r.U r.bare.lamp a))
    (μ : Worth.Mask S → ℝ) : Prop where
  ray : Ray g C.vault a
  assembly : Assembly Ω (fun m => g.α.atSub ray.iso (k m)) μ (C.beta Ω j)

/-- What a real bare Era deserves, per each Swell of admission mass k. -/
structure Deserves (g : Glass r.U c) (j : ℚ) (x : Qty) (a : Batch M.N)
    (K K₀ : Worth.Mask S → Sb (meal r.U r.bare.lamp a))
    (μ : Worth.Mask S → ℝ) : Prop where
  raw_le : K₀ ≤ K
  bound : MaskBound K₀ μ
  earned {Ω} (h : 0 < Worth.mass Ω Ω) : Earned g Ω j (chest r Ω x a) K μ
  record (fits : (plank r.U r.bare.lamp).ok (glow r.bare.lamp a))
    (m : Worth.Mask S) {t : ℝ} (ht : 0 ≤ t)
    (R : Receipts M a) (hR : Receipts.Valid r.U R)
    (Y : ∀ i, Sb (glow r.bare.lamp a i))
    (red : ∀ᶠ i in r.U.f, (c i).Reduces
      ((r.screen (Worth.link P.s m j t)).claim R i) (Y i)) :
    ((plank r.U r.bare.lamp).totalIso _ fits).hom.push (K₀ m) ≤
      (plank r.U r.bare.lamp).sub _ Y

variable (r) (c : CurtainFor r)

structure Merit (j : ℚ) (B B₀ : Book r) : Prop where
  fair : Fair r c
  good : Recipe.Good (station r) B (Snow P j) (fee P j)
  deserves {x a ys mark k}
    (w : Snow P j x) (swell : Swell M (station r) x a ys mark k) :
    Deserves fair.toGlass j x a (B.k x a) (B₀.k x a)
      (fun m => k * fee P j x m)

def book (j : ℚ) : Book r × Book r :=
  have : Nonempty (Book r) := ⟨⟨fun _ _ _ => ⊥⟩⟩
  Classical.epsilon (fun b => Merit r c j b.1 b.2)

def recipe (j : ℚ) : Book r := (book r c j).1

def raw (j : ℚ) : Book r := (book r c j).2

abbrev Shines (j : ℚ) := Merit r c j (recipe r c j) (raw r c j)

lemma shines_of_merit {j : ℚ} (e : ∃ B B₀, Merit r c j B B₀) : Shines r c j := by
  obtain ⟨B, B₀, h⟩ := e
  have e : ∃ b : Book r × Book r, Merit r c j b.1 b.2 := ⟨⟨B, B₀⟩, h⟩
  exact Classical.epsilon_spec e

variable {r} {c}

lemma Merit.earns {j : ℚ} {B B₀ : Book r} (h : Merit r c j B B₀)
    {Ω} (pos : 0 < Worth.mass Ω Ω) {x ys mark k}
    (w : Snow P j x) (swell : Swell M (station r) x a ys mark k)
    {C} (e : C = chest r Ω x a) :
    Earned h.fair.toGlass Ω j C (B.k x a) (fun m => k * fee P j x m) :=
  e.symm ▸ (h.deserves w swell).earned pos

lemma Merit.good_on {j : ℚ} {B B₀ : Book r} (h : Merit r c j B B₀)
    {wide : Qty → Prop} (w : ∀ x, P.F.White x → wide x → Snow P j x) :
    Recipe.Good (station r) B wide (fee P j) where
  earns p z := h.good.earns (w _ z.white p) z
  sends p z p' z' := h.good.sends (w _ z.white p) z (w _ z'.white p') z'

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
