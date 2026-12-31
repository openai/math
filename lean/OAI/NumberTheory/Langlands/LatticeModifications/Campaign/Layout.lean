module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Landing
public import OAI.NumberTheory.Langlands.LatticeModifications.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.Viewlet
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch

/-!
# A port layout

Common cone across trial stands. Cost, intended as the setback required
of plinths, is allowed to depend on the slot. A simple existence law from
legal limiting venues suffices even with arbitrary (fixed) cost.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Set Filter _root_.Topology MulOpposite
open FieldSetup MGL Sampling

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {I D X : Type}

variable {y : ℕ → S.QuakeShape} {Z : Finset ℕ} {T : Type*}

structure Layout (_l : S.Scope p) (_y : ℕ → S.QuakeShape) (Z : Finset ℕ) where
  reading : Z → S.Reading
  base : Z → S.clock.Osc → ℝ
  gap : ℝ

namespace Layout

variable (M : Layout l y Z)

def cone : Set (Z × S.clock.Osc → ℝ) :=
  {z | ∀ k : Z, Function.curry z k ∈ (y k).cone (M.reading k) p}

structure Good (cost : ℕ → ℝ) : Prop where
  accepts (k : Z) (s) : (y k).Accepts (M.reading k) s
  base (k : Z) :
    ((y k).Ordinary ∧ M.base k = 0) ∨
    (y k).Clear (M.reading k) p (cost k) (M.base k)
  one : 1 ∈ closure M.cone
  gap_nonneg : 0 ≤ M.gap

/-- Accuracy at one venue. -/
structure Ready (v : Venue l y) : Prop where
  complete (k : Z) : (v.quake k).Complete
  push (k : Z) (X : (v.quake k).Loupe (M.reading k)) {t : ℝ} (ht : 0 < t)
    {x} (hx : x ∈ X.shell (M.base k + fun _ => t)) (s) :
    Tags.String.Synch t (X.center.string s) (x.string s)
  pull (k : Z) (X : (v.quake k).Loupe (M.reading k)) {t : ℝ} (ht : 0 < t)
    {x : (v.quake k).Pair} (s)
    (hx : Tags.String.Synch (t + M.gap) (X.center.string s) (x.string s)) :
    x ∈ X.shell (M.base k + fun _ => t)
  bounded (k : Z) (x : (v.quake k).Pair) {s} {n}
    (hb : (x.string s).Bounded n) (s') : (x.string s').Bounded n

structure Active (cost : ℕ → ℝ) (U : UFrame T) (v : T → Venue l y) : Prop
    extends M.Good cost where
  ready : ∀ᶠ j in U.f, M.Ready (v j)

/-- Accuracy for all venues near a limit. -/
structure At (cost : ℕ → ℝ) (v₀ : Venue l y) : Prop extends M.Good cost where
  ready : ∃ d, ∀ v : Venue l y,
    (∀ k : Z, TagSynch d (v.tag k) (v₀.tag k)) → M.Ready v

lemma At.active {M} {cost} {v₀ : Venue l y} (h : At (Z := Z) M cost v₀)
    {U : UFrame T} {v : T → Venue l y}
    (hv : Venue.Limit U Z v v₀) :
    M.Active cost U v := by
  obtain ⟨d,hd⟩ := h.ready
  exact ⟨h.toGood, (eventually_all.mpr (fun k : Z => eventually_all.mpr
    (fun i => hv _ k.2 i d))).mono fun j => hd _⟩

lemma Active.reindex {cost} {v : T → Venue l y} {U : UFrame T}
    {M : Layout l y Z} (h : M.Active cost U v)
    {T' : Type*} {U' : UFrame T'} (f : U'.Reindex U) :
    M.Active cost U' (v ∘ f) :=
  ⟨h.toGood, f.tendsto.eventually h.ready⟩

end Layout

class HaveLayout : Prop where
  make {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    (Z : Finset ℕ) (cost : ℕ → ℝ) (v₀ : Venue l y)
    (h : ∀ k ∈ Z, (v₀.quake k).Legal) :
    ∃ M : Layout l y Z, M.At cost v₀

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
