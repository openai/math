module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.FundAPI

/-!
# Funding on a boundary face

For inversion, only need weak positivity of widths, plus one warm
color per slot for the desired margin. We keep compatibility with
the earlier sunny API, for clients.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight

open Supply PIT Filter _root_.CategoryTheory
open scoped Ac Topology

variable {I : Type}

namespace Farm

variable {M : Machine I} (b : Farm M)

structure Fair : Prop where
  aboard : Aboard b.st b.p
  clear i : (b.p i).τ = 0
  scale : ∃ σ, 0 < σ ∧ Tendsto (fun i => (b.p i).eye.scale) b.U.f (𝓝 σ)
  active : b.F.Nonempty
  weather : b.F.supports b.c ∧ 0 ≤ b.c ∧ ∀ s ∈ b.F.slots, ∃ k, (s,k) ∈ b.F ∧ 0 < b.c (s,k)
  delta : b.F.supports (b.x - b.c) ∧ 0 ≤ b.x - b.c
  finalMark : FinalMarker b.U b.st.K b.F b.mark
  frozenNorm : b.Normalized b.frozen b.mark 1
  frozenWidth : HasWidth b.U b.F b.frozen.w b.frozen.width
  frozenAllowed : Allowed b.U b.st.K b.F b.frozen.w
  frozenMark : ∀ᶠ i in b.U.f, (b.mark i).word ⊆ b.frozen.w i
  frozenSpare : Spare b.U (fun i => b.frozen.w i \ (b.mark i).word)
  reserve_spare : Spare b.U b.reserve
  reserve_valid : ∀ᶠ i in b.U.f, b.reserve i ⊆ (b.st.K i).tokens
  has_role : HasRole b.U b.roles
  bank : BankZone b.U b.region
  tends : Tendsto (fun i => (M.bench i).rank (b.P i)) b.U.f (𝓝 b.h)

lemma Stable.fair {b : Farm M} (s : b.Stable) : b.Fair := by
  have n {x} (h : Sunny b.F x) : 0 ≤ x := by
    intro a
    by_cases p : a ∈ b.F
    · exact (h.2 a p).le
    · exact (h.1 a p).ge
  refine { s with
    weather := ⟨s.weather.1,n s.weather,?_⟩
    delta := ⟨s.delta.1,n s.delta⟩ }
  intro _ h
  obtain ⟨a,p,rfl⟩ := Finset.mem_image.mp h
  exact ⟨a.2,p,s.weather.2 a p⟩

end Farm

class FairFundAPI : Prop where
  relates [Serre.Available.{0}] {I : Type} {M : Machine I}
    {ι : Type} {C D : TriCat.{0}} {E L : Ac.{0}} [Abel E] [Measured E] [Abel L] [Measured L]
    {b : Farm M} {s : Sky ι D E} {F : C ⥤ D}
    (stable : b.Fair) (path : s.Path F)
    {e : AF E L} {z : AF b.G L} {r l} (he : e.Scales r) (hr : 0 < r) (hz : z.Scales l)
    {k X T} {q : F.obj X ⟶ T}
    (source : s.Lit 0 (F.obj X)) (target : s.Lit 0 T)
    (pay : b.Funds s F e z k q)
    {liability}
    (budget : len E (s.val 0 (F.obj X)) ≤ liability + l / r * (k * b.h)) :
    s.Relates F q liability

lemma fundAPI_of_fair [FairFundAPI] : FundAPI where
  relates s := FairFundAPI.relates s.fair

end OAI.NumberTheory.Langlands.LatticeModifications.Flight
