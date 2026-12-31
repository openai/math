module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Near
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.TailAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Honor
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Assay

/-!
# Economic interface for model prices

One base model's Lamp and horizontal price for the mixed gallery,
and a trial menu for its vertical prices.
Interface for the rank analysis, agnostic as to the
specific models and how we represent their marks.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall AG

open Campaign
attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

variable {a : Trial w} {O : Layer (w.shape w.base)} {M : Farm O}

abbrev Piece.Label (w : Piece l) (s : w.Face) :=
  Sticker w.setting.plaques (w.sheet s).Strings

def Trial.quote (a : Trial w) {s} (h : w.Label s) : Price a.Pose :=
  fun x => h (w.stone (a.sites x.2)) (w.back s (a.sites x.2))

/-- The menu as seen from one orientation. -/
structure Shows (s : w.Face) (b : Price a.Pose) (h : w.Label s) : Prop where
  steady : ∃ c, (w.lens s).Steady c
  regular : ∃ c, h.Regular (w.sheet s).ball c
  trap : (w.lens s).Trap h
  sync : ∀ᶠ i in a.U.f, ∀ x, b ⟨i, x⟩ = a.quote h ⟨i, x⟩

structure Slate (a : Trial w) (M : Farm O) where
  rules : Statute M (w.sheet w.base) w.setting.plaques
  L : EPicR M.special.gd
  prices : VDivR M.param → Price a.Pose

namespace Slate

variable (m : Slate a M)

/-- Dispatch-sale criterion to compare the two divisors. -/
abbrev Claim (d e) :=
  m.rules.Ask m.L d e (m.rules.charge d e (m.L - M.cl d))

structure Licensed : Prop where
  proper : m.rules.Proper
  pass : m.rules.pass m.L (w.lens w.base)
  weak : m.L ∈ M.special.gd.weak
  claim (d e) : M.cl d = 0 → m.Claim d e
  bounded (d) : ∃ K, ∀ x, |m.prices d x| ≤ K
  sync (d) : ∀ᶠ i in a.U.f, ∀ x, m.prices d ⟨i, x⟩ = a.quote (m.rules.post d) ⟨i, x⟩
  oriented (d s) : ∃ h, Shows s (m.prices d) h

def bill (d e : VDivR M.param) (u : ℝ) : ℝ :=
  ∑ i, if u < m.rules.depth * (m.rules.crop.row i).eval (d - e)
    then w.sigma * m.rules.crop.load (m.L - M.cl d) i else 0

structure Read {Ω : Type} [MeasurableSpace Ω] (x : Assay a.Pose Ω) : Prop where
  relative (r d e) : x.Relative a.U.f r (m.prices d) (m.prices e)
  nonneg (r d e) : 0 ≤ x.difference a.U.f r (m.prices d) (m.prices e) 0
  absolute (r) : x.Upper a.U.f r (w.sigma * m.rules.crop.gross m.L)
  rank (r d e u) :
    m.Claim (d + m.rules.flat (-u)) e →
    x.Rank a.U.f r (m.prices d) (m.prices e) u (m.bill d e u)

end Slate

/-- Economic result with dispatch-sale rank condition. -/
structure Reads (a : Trial w) {Ω : Type} [MeasurableSpace Ω] (x : Assay a.Pose Ω) : Prop where
  sound : x.Sound a.U.f
  prices {O : _} {M : Farm O} (m : Slate a M) : m.Licensed → m.Read x

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
