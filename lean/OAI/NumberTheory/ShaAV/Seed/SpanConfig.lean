module
public import OAI.NumberTheory.ShaAV.Seed.SpanAPI

/-!
# Configuration for the switch spanning argument

We package the data for one application of the spanning lemma.
All cost estimates are uniform in this configuration.
-/

@[expose] public section
noncomputable section

namespace SAV.Span

open OAI.NumberTheory.ShaFiniteness Real OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable {X : AV} {F : Amb}

/-- Data for a switch spanning request. We leave some "sufficiently large"
hypotheses to be made on use (a prime bound, degree bound, and hardness). -/
structure Config (hF : X.Defined F) where
  K : Amb
  [numberFieldK : NumberField K]
  le : F ≤ K
  T : Twist (X.auto hF)
  u : X
  uDef : T.Defined K u
  uAlg : X.Rat alg u
  uHeight : X.height u ≤ 1
  killed : ∃ M, 0 < M ∧ T.Killed M
  τ : X
  τRat : X.Rat K τ
  D : ℕ
  Dpos : 0 < D
  torsion : D • τ = 0
  L : ℕ
  Lpos : 0 < L
  cost : adelicCost K ≤ L
  p : Nat.Primes
  good : ∀ e : Pad p, X.slack (.fin e) = 1
  m : ℕ
  mpos : 0 < m
  coupling : log p.val * ((m : ℝ) / L)^(X.g+1) ≤ 2
  log_le : log p.val ≤ L

attribute [instance] Config.numberFieldK

namespace Config

variable {hF : X.Defined F} (c : Config hF)

/-- Pull back a point by the twisted action, using `u` as origin. -/
def back (g : fixer F) (x : X) : X :=
  c.T.act g⁻¹ (c.u + x) - c.u

def threshold (C : ℕ) : ℝ := ((c.L : ℝ) * c.D + 2)^C

/-- Translation needed to compensate for moving the origin by conjugation. -/
def shift (g : fixer F) : X := c.u - c.T.act g c.u

lemma hK : X.Defined c.K := hF.mono c.le

lemma one_lt : (1 : ℝ) < c.p.val := by exact_mod_cast c.p.property.one_lt
lemma pos : (0 : ℝ) < c.p.val := zero_lt_one.trans c.one_lt

def radius : ℝ := (c.p.val : ℝ)⁻¹

lemma radius_pos : 0 < c.radius := inv_pos.mpr c.pos

variable [NNData]

def j : ℕ := c.m * X.e
def target : ℝ := c.radius ^ c.j

lemma target_pos : 0 < c.target := pow_pos c.radius_pos _
lemma target_le : c.target ≤ 1 := pow_le_one₀ c.radius_pos.le (inv_le_one_of_one_le₀ c.one_lt.le)

def InTube (e : Pad c.p) (x : X) : Prop :=
  ∃ t, (t = 0 ∨ t = c.τ) ∧ X.chord (.fin e) x (c.T.ctr e - c.u + t) ≤ c.radius

/-- A small section meeting the two-mark condition. -/
def Tight (E : Amb) (d : ℕ) (B : ℝ) (f : X → ℂ) : Prop :=
  X.SmallSec 1 d X.act E B f ∧
  ∀ e x, c.InTube e x → X.fee 1 d (.fin e) f x ≤ c.target

lemma tight_iff (E : Amb) (d : ℕ) (B : ℝ) (f : X → ℂ) :
    c.Tight E d B f ↔
      X.SmallSec 1 d X.act E B f ∧ TubeBound c.T c.u c.τ c.p c.j d f := by
  apply and_congr_right
  intro _
  exact ⟨fun h e t ht x hx => h e x ⟨t,ht,hx⟩,
    fun h e x ⟨t,ht,hx⟩ => h e t ht x hx⟩

def tightSpan (d : ℕ) (B : ℝ) : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ {f | c.Tight c.K d B f}

lemma tightSpan_le (d : ℕ) (B : ℝ) : c.tightSpan d B ≤ X.sec 1 d :=
  Submodule.span_le.mpr fun _ hf => hf.1.mem

end Config
end SAV.Span
