module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Account
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge

/-!
# Local supplies from Unary Primed
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide XP Stereo
open scoped Ac

variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {σ : Theme I} {τ : Theme J}
variable {x : Years K σ} {y : Years K τ}
variable {U : UFrame I} {V : UFrame J}
variable {F : Face} {t : Twin} {p : x.Buttons} {s : ℕ → ℕ} {m : σ.Records}
variable {S T : Finset ℕ}

theorem Adapted.primed (a : Adapted t S T) (h : Tide.Ready U p s t m) :
    Tide.Primed U p s (t.face.onSlots S) m := by
  rcases a with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rw [h.good.fx]
    exact h.l
  rw [h.good.fy]
  exact h.r

theorem solo_slot (h : Tide.Ready U p s t m) :
    (x.machine m).SoloSlot U := by
  apply (h.onTokens.and h.split).mono
  exact fun i ⟨o,d⟩ => Graded.soloSlot o d

theorem split_primed (h : Tide.Primed U p s (F.onSlots S) m)
    (solo : (x.machine m).SoloSlot U) (d : Disjoint S T)
    (cover : F.slots ⊆ S ∪ T) :
    Split (x.harbor U F m) S T := by
  refine ⟨solo,d,cover,?_⟩
  obtain ⟨v,hv,_⟩ := h.calories
  refine ⟨v,hv.pad,hv.scale,hv.pos,?_⟩
  intro q a stamp c ha w ok
  have sw : Shoal (m.station U (F.onSlots S)) q a := by
    obtain ⟨_,n,e⟩ := ha.width
    exact ⟨⟨_, {n with}, e⟩, ha.allowed, ha.spare⟩
  exact hv.iff sw w ok

theorem Adapted.layout (a : Adapted t S T) (good : t.Good) :
    Disjoint S T ∧ t.face.slots ⊆ S ∪ T := by
  suffices Disjoint ({t.x} : Finset ℕ) {t.y} ∧ t.face.slots ⊆ {t.x} ∪ {t.y} by
    rcases a with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact this
    rw [Finset.union_comm]
    exact ⟨this.1.symm,this.2⟩
  simp [good.ne,good.slots]

theorem Adapted.split (a : Adapted t S T) (h : Tide.Ready U p s t m) :
    Split (x.harbor U t.face m) S T :=
  split_primed (a.primed h) (solo_slot h) (a.layout h.good).1 (a.layout h.good).2

variable [Serre.Available.{0}]

/-- Supply interface from investments through unilateral signals.
Does not export Salad volume normalizer. -/
def Whistle : Prop :=
  ∀ {K : Ac.{0}} [Tensor K] {I : Type} {σ : Theme I} {x : Years K σ} {t : Narrow x}
    {U : UFrame I} {F : Face} {m : σ.Records} {S : Finset ℕ} {k : ℚ}
    {p : x.Buttons} {s : ℕ → ℕ},
    Tide.Primed U p s (F.onSlots S) m →
    t.Backed U (F.onSlots S) k m p s → Signal t U F m S k

theorem whistle (law : SignalLaw)
    (salad : ∀ {K : Ac.{0}} [Tensor K] {I : Type} {σ : Theme I} {x : Years K σ} {t : Narrow x}
      {U : UFrame I} {F : Face} {m : σ.Records} {k : ℚ} {p : x.Buttons} {s : ℕ → ℕ},
      Tide.Primed U p s F m → t.Backed U F k m p s →
      ∃ vol, Salad (m.station U F) (x.lamp m) vol) : Whistle :=
  fun h b => by
    obtain ⟨_,d⟩ := salad h b
    exact law b d

/-- Paid-axes Era seed permit on the joint face. -/
def Permit (u : Narrow x) (U : UFrame I) (F : Face) (m : σ.Records) (p : x.Buttons)
    (s : ℕ → ℕ) (S : Finset ℕ) (pose : Qty → ℚ → Prop) : Prop :=
  ∃ k, u.Backed U (F.onSlots S) k m p s ∧ ∀ q b, pose q b → opening F S k q b

theorem Permit.account (law : Whistle) {u : Narrow x} {pose}
    (ok : Permit u U t.face m p s S pose) (h : Tide.Ready U p s t m)
    (a : Adapted t S T) :
    Account u U t.face m S T pose := by
  obtain ⟨_,b,o⟩ := ok
  exact ⟨a.split h, _, law (a.primed h) b, o⟩

/-- The faces of a twin can be erased freely on conditions involving Tandems. -/
def shape (t : Twin) : Twin :=
  ⟨t.x,t.y,∅,∅⟩

def Bank.shape [GeneralizedBooleanAlgebra Z] {r : Recipe U (x.lamp m) Z} {wide : Qty → Prop}
    (h : Bank (x.harbor U F m) t r wide) :
    Bank (x.harbor U F m) (Terminus.shape t) r wide where
  toGeo := h.toGeo
  white := h.white
  moored := h.moored
  switches := h.switches
  ci := h.ci
  av := h.av
  live := h.live

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
