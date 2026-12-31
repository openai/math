module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Breeze
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw

/-!
# Resize compatibility with echo and scan eligibility
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Filter ArithmeticShtukas.Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
variable {S : Theme I} {T : Theme J}
variable {x : Years K S} {b : U.Branch V} {y : Years K T}

variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records}

namespace Years

abbrev Layouts.pull (a : x.Layouts) (f : J → I) : (x.pull f).Layouts :=
  fun j => a (f j)

theorem Again.resize {f : V.Reindex U} (h : x.Again f p s F m)
    (a : x.Layouts) (ha : ∀ᶠ i in U.f, (a i).Valid) :
    (x.resize a).Again f p s F m :=
  ⟨h.src.resize a ha, h.tgt.resize (a.pull f) (f.tendsto.eventually ha)⟩

theorem Choir.resize {π : (W.bind Z).Reindex U} (h : x.Choir π p s F m)
    (a : x.Layouts) (ha : ∀ᶠ i in U.f, (a i).Valid) :
    (x.resize a).Choir π p s F m where
  ci := h.ci
  bij := h.bij
  full := h.full.resize a ha
  rows := (h.rows.and (W.eventually_bind.mp (π.tendsto.eventually ha))).mono
    fun i h => h.1.resize (a.pull (π.piece i)) h.2

variable {a c : x.Layouts}

theorem Growth.pull (h : x.Growth U a c) (f : V.Reindex U) :
    (x.pull f).Growth V (a.pull f) (c.pull f) where
  roles := f.tendsto.eventually h.roles
  region := f.tendsto.eventually h.region
  common := by
    obtain ⟨n,e⟩ := h.common
    exact ⟨n,f.tendsto.eventually e⟩

theorem Growth.rows (h : x.Growth U a c) (π : (W.bind Z).Reindex U) :
    ∀ᶠ i in W.f,
      (x.pull (π.piece i)).Growth (Z i)
        (a.pull (π.piece i)) (c.pull (π.piece i)) := by
  have k := h.pull π
  obtain ⟨n,e⟩ := k.common
  filter_upwards [W.eventually_bind.mp k.roles, W.eventually_bind.mp k.region,
    W.eventually_bind.mp e] with _ s r t
  exact ⟨s,r,n,t⟩

end Years
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
