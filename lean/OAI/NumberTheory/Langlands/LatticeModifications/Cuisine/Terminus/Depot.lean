module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Train
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.CatClimb

/-!
# Bank and Stop from Era reservations

Closes Bank assuming Coast. No station-specific obligations
besides width domain, Era standing and bare recipe laws
(Live and Switching).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide XP Stereo
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {σ : Theme I} {τ : Theme J}
variable {x : Years K σ} {y : Years K τ}
variable {U : UFrame I} {V : UFrame J}
variable {F : Face} {t : Twin} {p : x.Buttons} {s : ℕ → ℕ} {m : σ.Records}
variable {α : Type}

theorem available {M : Machine I} (U : UFrame I) [U.CI] (w : Lamps M) :
    Availability U w :=
  U.ranked_climb _

variable [Coast]

theorem moored (h : Tide.Primed U p s F m) (t : Twin) (q : Qty) :
    Moored (x.harbor U F m) t q := by
  obtain ⟨_,cal,-⟩ := h.calories
  intro a w d c b w' d' u v _
  obtain ⟨i,g⟩ := h.punt u v
  exact ⟨i,Current.mono id (fun _ e => cal.tandem e _ _) g⟩

variable [GeneralizedBooleanAlgebra Z]

theorem bank (h : Tide.Primed U p s F m) {wide : Qty → Prop} (white : ∀ q, wide q → F.White q)
    {r : Recipe U (x.lamp m) Z}
    (live : Tide.Live (m.station U F) r wide)
    (swap : Switching (m.station U F) t r wide) :
    Nonempty (Bank (x.harbor U F m) t r wide) := by
  let := h.ci
  exact ⟨{
    toGeo := h.geo
    white w := white _ w
    moored _ := moored h t _
    switches := swap
    ci := h.ci
    av := available U (x.lamp m)
    live := live
  }⟩

/-- Stop synthesis. -/
theorem depot (law : Whistle)
    {D : Map α} {a : Cart x U t.face m Z α}
    (sh : shape t = D.twin)
    (h : Tide.Ready U p s t m)
    (white : ∀ q, D.wide q → t.face.White q)
    (live : Tide.Live (m.station U t.face) a.recipe D.wide)
    (swap : Switching (m.station U t.face) t a.recipe D.wide)
    (ok : ∀ i, Permit (a.torch i) U t.face m p s (D.S i) (D.pose i)) :
    Stop D a :=
  .make law sh h (bank h.xy white live swap) ok

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
