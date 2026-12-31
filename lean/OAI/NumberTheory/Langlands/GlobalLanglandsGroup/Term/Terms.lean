module

public import OAI.NumberTheory.Langlands.AutRealization
public import OAI.NumberTheory.Langlands.AutDefs
public import OAI.NumberTheory.Langlands.HilbRepTensor
public import OAI.NumberTheory.Langlands.Blocks.ParabolicDefs

/-!
# Stages of the cuspidal support proof

Internal interfaces. Throughout, positive-size blocks and the
**lower** parabolic. Maximize the number of blocks with an invariant
distribution. At a maximum we get cuspidality, and can arrange split
exponents. Both properties are needed when projecting into the
cuspidal spectrum of the Levi.

The last stage `Packets` feeds the local argument to prove existence
of `CuspSupport`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {ι : Type} [Fintype ι] [LinearOrder ι]

local notation "G" => MGL n (Adele F)

/-- Invariance conditions on the distribution. -/
structure Invariant (π : HilbRep G) (s : Blocks n ι) (L : π.ASmooth →ₗ[ℂ] ℂ) : Prop where
  unip (u) : u ∈ s.lowerUnipotent (Adele F) → ∀ v, L (π.aρ u v) = L v
  rat (γ : ∀ i, MGL (s.size i) F) (v) :
    L (π.aρ (rat (s.block γ)) v) = L v
  bound : ∃ d C, 0 < C ∧ π.IsSobolev d C L

/-- Feasible number of blocks. -/
def Feasible (π : HilbRep G) (r : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι) (s : Blocks n ι), ∃ L,
    Fintype.card ι = r ∧ (∀ i, 0 < s.size i) ∧ Invariant π s L ∧ L ≠ 0

/-- Vanishing further constant terms. -/
def Cuspidal (π : HilbRep G) (s : Blocks n ι) (L : π.ASmooth →ₗ[ℂ] ℂ) : Prop :=
  ∀ (v) (i : ι),
    IsCuspidal (fun g => L (π.aρ (s.block (Pi.mulSingle i g)) v))

/-- Split exponents on individual blocks. -/
def Exponents (π : HilbRep G) (s : Blocks n ι) (L : π.ASmooth →ₗ[ℂ] ℂ)
    (z : ι → ℂ) : Prop :=
  ∀ (i : ι) t v, L (π.aρ (s.block (Pi.mulSingle i (split _ F t))) v) =
    Complex.exp (z i * (t.toAdd : ℝ)) * L v

/-- A projection into the cuspidal spectrum of the Levi. Imaginary exponents
absorbed into the cusps. Here we use raw real shifts (the local argument
determines the shifts in normalized induction). -/
structure Packet (π : HilbRep G) (s : Blocks n ι) where
  τ (i) : UCusp F (s.size i)
  c : ι → ℝ
  T : π.ASmooth →ₗ[ℂ] HilbRep.tensor (fun i => (τ i).rep)
  ne : T ≠ 0
  continuous (m : ℕ) : 0 < m → Continuous (fun v : π.aLevel m => T v)
  unip (u) : u ∈ s.lowerUnipotent (Adele F) → ∀ v, T (π.aρ u v) = T v
  levi (g v) :
    T (π.aρ (s.block g) v) = (∏ i, nu (c i) (g i)) •
      (HilbRep.tensor (fun i => (τ i).rep)).ρ g (T v)

variable (σ : HilbDual (MGL n (Adele F)))

def Refine : Prop :=
  ∀ {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι),
    (∀ i, 0 < s.size i) →
    (∀ r, Feasible σ.rep r → r ≤ Fintype.card ι) →
    ∀ L, Invariant σ.rep s L → Cuspidal σ.rep s L

def Diagonalize : Prop :=
  ∀ {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι),
    (∀ i, 0 < s.size i) →
    ∀ L, Invariant σ.rep s L → L ≠ 0 →
    ∃ L' z, Invariant σ.rep s L' ∧ L' ≠ 0 ∧ Exponents σ.rep s L' z

def Project : Prop :=
  ∀ {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι),
    (∀ i, 0 < s.size i) →
    ∀ L z, Invariant σ.rep s L → L ≠ 0 →
    Cuspidal σ.rep s L → Exponents σ.rep s L z → Nonempty (Packet σ.rep s)

def Packets : Prop :=
  ∀ r : AutoRealization σ.rep, r.eval ≠ 0 →
    ∃ (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι) (s : Blocks n ι),
      (∀ i, 0 < s.size i) ∧ Nonempty (Packet σ.rep s)

private lemma feasible_one [NeZero n] (r : AutoRealization σ.rep) (hr : r.eval ≠ 0) :
    Feasible σ.rep 1 := by
  let s : Blocks n Unit := ⟨fun _ => n, by simp⟩
  refine ⟨Unit, inferInstance, inferInstance, s, r.eval, by simp, fun _ => NeZero.pos n,
    ⟨fun u hu v => ?_, fun γ v => r.rational_eval _ v, r.bound⟩, hr⟩
  rw [s.mem_lowerUnipotent_iff_contragredient, s.mem_unipotent] at hu
  have : u = 1 := contragredient.injective <| by
    rw [map_one]
    exact Units.ext (Matrix.ext fun i j => hu (by exact le_rfl))
  rw [this, map_one]
  rfl

theorem packets [NeZero n] (h : Refine σ) (h' : Diagonalize σ) (h'' : Project σ) :
    Packets σ := by
  intro r hr
  let S := {m | Feasible σ.rep m}
  have hS : BddAbove S := by
    use n
    rintro m ⟨ι, f, o, s, L, rfl, hs, -⟩
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => show 1 ≤ s.size i from hs i)
    simpa [s.total] using hh
  obtain ⟨ι, f, o, s, L, he, hs, hi, hn⟩ :=
    Nat.sSup_mem (s := S) ⟨1, feasible_one σ r hr⟩ hS
  obtain ⟨L', z, hi', hn', hz⟩ := h' s hs L hi hn
  exact ⟨_, f, o, s, hs, h'' s hs L' z hi' hn'
    (h s hs (by rw [he]; exact fun _ => le_csSup hS) L' hi') hz⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term
