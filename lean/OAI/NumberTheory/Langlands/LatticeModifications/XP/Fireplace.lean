module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flue
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Sprinkle

/-!
# Solver interface (incoming)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply PIT Emission Lab

section
variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I J : Type} {U : UFrame I} {W : UFrame J} {H : J → Type} {Z : ∀ i, UFrame (H i)}
    {S : Theme I} {x : Years K S} {π : (W.bind Z).Reindex U} {p : x.Buttons}
    {s : ℕ → ℕ} {t : Narrow x} {F : Face} {a : ℚ} {m : S.Records}

structure SamplePrep (x : Years K S) (π : (W.bind Z).Reindex U)
    (F : Face) (m : S.Records) : Prop where
  truss : Nonempty (Heart.Truss W Z U (Torches.dyes x) π.piece)
  valid : (x.clips π F m).Valid

def Sheltered (π : (W.bind Z).Reindex U) (t : Narrow x)
    (F : Face) (a : ℚ) (m : S.Records) :=
  ∀ c z, ∃ r q, (((x.scene U F m).gen c).curry r).ResolvesPair
    (((t.scene U F a m).gen z).curry q) (x.clips π F m).erase
end

class Sweep : Prop where
  boost {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {t : Narrow x}
    {U p s F a m n r d e} (i : (x.stage U).Includes F m F n) :
    Boost U p s F a t m n r →
    x.Age U p s d F m → x.Age U p s e F n → d ⊆ e →
    (∃ j ∈ d, ∀ k ∈ e, k.tempo ≤ j.tempo) →
    ∀ z, (t.bill U F a n).Resolved (wedge F a).cone z i.graph
  clips {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {U : UFrame I} {S : Theme I} {x : Years K S} {t : Narrow x}
    {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {π : (W.bind Z).Reindex U} {p s F a m} :
    Spread π p s F a t m →
    SamplePrep x π F m ∧ Sheltered π t F a m

variable [Sweep] [DayLaw] [Service] [Forge.DialLaw] [CanvasLaw] [CastLaw]
    [Test.RFLaw] [HarborCore] [OpenWater] [SwitchgearAPI] [BookLaw] [SealLaw]

lemma boostLaw [LoginLaw] : BoostLaw where
  forth c z g := g.forth c z
  back c z _ g l r sub cofinal := g.back c z (Sweep.boost _ g l r sub cofinal z)

lemma spreadLaw [BareLaw] [Bare.Hand] [PackLaw] [PileLaw] : SpreadLaw where
  takes {_ _ _ _ U _ x t _ _ _ _ π _ _ F a m} c z g := by
    obtain ⟨p,h⟩ := Sweep.clips g
    obtain ⟨r,q,j⟩ := h c z
    have s : (t.bill U F a m).Resolved (wedge F a).cone z (x.clips π F m).erase :=
      ⟨q,j.snd⟩
    obtain ⟨_,w⟩ := g.casts p.truss.some p.valid (s.dense g.left.life.polished.toProduction)
    exact ⟨_,g.takes c w p.valid s.span (j.box r q (relief.reindex 0 (fun _ _ => le_rfl)))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.XP
