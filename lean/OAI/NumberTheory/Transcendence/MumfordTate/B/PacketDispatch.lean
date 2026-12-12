module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketLetter
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketImpossible

/-!
# Dispatch

At the final local-vertical step of extracting impossible richer and
richer packets, we are left with letters at a valid address, and need
cancelling vertical clouds with a vertical theorem available.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Matrix
open MeasureET Curves L Filter Arith.Local Deep

variable {T U F : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
    [Fintype F] [DecidableEq F] {C : Core T F} {ρ : GQ →* GL T ZHat}
    {R : TraceRep C ρ} {p : Nat.Primes}

def Test.Echo (s : Test p T U) (D : Address R p) : Prop :=
  ∃ (J : ℕ) (flavor : Flavor p.val C.line),
    0 < J ∧ Vertical p C.toBase flavor ∧
    ∀ (K : ℝ) (l : ℕ) [NeZero l], ∃ c : ℕ, 1 ≤ c ∧ ∀ᶠ m : ℕ in atTop,
      ∀ (A₀ : Cover C.line), Stamp R p m 0 A₀ →
      ∀ (d : Offset s.c s.α K m) (t : Tag C p m) (S : Stamp R p m (J*m) t.A),
        s.Letter D d t S →
        ∃ g : Cloud p l t.A (F ⊕ U),
          t.Cancels s.W g c ∧ g.Traces c ∧ g.Fair m c ∧ flavor m c l t.A _ g

def Dispatch : Prop :=
  ∀ {T U F : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
    [Fintype F] [DecidableEq F] {C : Core T F} {ρ : GQ →* GL T ZHat}
    {R : TraceRep C ρ} {p : Nat.Primes} (s : Test p T U) (D : Address R p),
    Function.Surjective (cycQ p) → s.Arch C.P.val → s.CarriesAll ρ →
    Decaying p C → D.Valid → ¬s.Echo D

theorem Dispatch.assemblyStep (hs : ServiceTheorem) (hl : LetterTheorem)
    [PacketImpossible] : Dispatch := by
  intro T U F _ _ _ _ _ _ C ρ R p s D hp ha hr dec hd echo
  obtain ⟨bad, fin, service⟩ := hs D hd
  obtain ⟨J, flavor, jpos, vert, hev⟩ := echo
  obtain ⟨H, K, hH, hk⟩ := hl s D bad J hp ha hr service jpos
  apply PacketImpossible.spec C p s.W flavor dec s.S.card s.pos vert
  refine ⟨bad, H, fin, hH, hk.mono ?_⟩
  intro k hk w l lpos
  obtain ⟨c,hc,hev⟩ := hev K l
  refine ⟨c,hc,fun N hN => ((hk w N hN).and_eventually hev).mono ?_⟩
  rintro m ⟨⟨d,t,S,hL,hF,hG,hT,hM⟩,hev⟩
  obtain ⟨A₀,_,S₀,_⟩ := service m 0 0
  obtain ⟨g,h₁,h₂,h₃,h₄⟩ := hev A₀ S₀ d t S hL
  exact ⟨t,g,hF,hM,hG,hT,h₁,h₂,h₃,h₄⟩

end OAI.NumberTheory.Transcendence.MumfordTate.B
