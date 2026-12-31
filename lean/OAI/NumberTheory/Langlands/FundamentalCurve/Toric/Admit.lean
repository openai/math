module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Fleet.FleetOps

/-!
# One active outputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}

/-- Eligible devices for every interval of positive test parameters. -/
structure Bank (R : Arith) [Coherent R] (rel : ι → ι → Prop) where
  ok : Device R rel → ℝ → ℝ → Prop
  supply : ∀ l u : ℝ, 0 < l → l ≤ u → ∃ d, ok d l u

structure Cell (rel : ι → ι → Prop) (A : Reg R) where
  x : Fleet rel A
  lo : ℝ
  hi : ℝ

namespace Cell

variable (S : Cell rel A)

structure Legal : Prop where
  box : S.x.Box S.hi
  pos : 0 < S.lo
  le : S.lo ≤ S.hi

instance : Zero (Cell rel A) := ⟨⟨0, 1, 1⟩⟩

def scale (r : ℝ) : Cell rel A :=
  ⟨S.x.scale r, if 0 < r then r*S.lo else 1, if 0 < r then r*S.hi else 1⟩

def tensor [NeutralTensor R] (T : Cell rel B) : Cell rel (A ⊗ᵣ B) :=
  ⟨S.x.tensor T.x, min S.lo T.lo, S.hi+T.hi⟩

end Cell

variable [NeutralTensor R]

open Link

def BS.widen (F : BS (B ⊗ᵣ A)) (C : Reg R) : BS ((C ⊗ᵣ B) ⊗ᵣ A) :=
  ((0 : BS C) ⊗ₛ F).mv (assoc ..).symm

def Device.emit (d : Device R rel) (S : Cell rel A) (r : ℝ) (Y : Fleet rel B) :
    BS ((d.aux ⊗ᵣ B) ⊗ᵣ A) :=
  ((d.put (Y.tensor (S.x.scale r))).scale r⁻¹).mv (assoc ..).symm

/-- Flags on spectator ⊗ cell built from one active probes in eligible tests,
by convex interpolation and spectating. -/
inductive Admit (p : Bank R rel) (S : Cell rel A) :
    ∀ {B : Reg R}, BS (B ⊗ᵣ A) → Prop where
  | seed {B : Reg R} {l u t r : ℝ} {Y : Fleet rel B} {d : Device R rel} :
      p.ok d l u → 0 < r → Y.Box t →
      l ≤ r * S.lo → t + r * S.hi ≤ u →
        Admit p S (d.emit S r Y)
  | mix {B : Reg R} {F G : BS (B ⊗ᵣ A)} {t : ℝ} :
      Admit p S F → Admit p S G → t ∈ Set.Icc (0:ℝ) 1 →
        Admit p S (F.mix G t)
  | widen {B : Reg R} {F : BS (B ⊗ᵣ A)} :
      Admit p S F → (C : Reg R) → Admit p S (F.widen C)
  | move {B C : Reg R} {F : BS (B ⊗ᵣ A)} :
      Admit p S F → (e : Link B C) → Admit p S (F.mv (e.after A))

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
