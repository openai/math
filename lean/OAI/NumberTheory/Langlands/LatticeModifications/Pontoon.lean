module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Twinkle
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dock

/-! # The dock comparison along the calendar -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT Filter Emission
open scoped Topology

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J}
  {x : Years K S} {y : Years K T} {b : U.Branch V}
  {c : Calendar x b y} {m : S.Records} {n : T.Records} {F : Face}

namespace Theme.Records

/-- Along each branch, cost units on allowed markers are unchanged in the
limit. Sufficient criterion for comparing ordinary payers. -/
def SteadyUnits (b : U.Branch V) (m : S.Records) (n : T.Records) (F : Face) : Prop :=
  ∀ᶠ i in U.f, ∀ z : Marker, z.slots = F.slots →
    z.word ⊆ (m.kit i).tokens → z.word.Fits F →
      Tendsto (fun j => (n.scale j).unit z) (b.over i).f (𝓝 ((m.scale i).unit z))

end Theme.Records

namespace Emission.Calendar

def dock (c : Calendar x b y) (m : S.Records) (n : T.Records) (F : Face) :
    Dock (m.station U F) (n.station V F) b (x.lamp m) (y.lamp n) where
  good := (c.scope m n).good
  lens i h := ((c.scope m n).foot i h).lens
  grade i h := ((c.scope m n).foot i h).grade

lemma Match.dock_safe (a : c.Match m n)
    (old : ∀ᶠ i in U.f, (x i).lamp.Balanced)
    (new : ∀ᶠ j in V.f, (y j).lamp.Balanced)
    (st : m.SteadyUnits b n F) :
    (c.dock m n F).Safe where
  good := a.accepts
  oldLamp := old.mono fun _ h => ⟨h.toGood,h.dark,h.unit⟩
  newLamp := new.mono fun _ h => ⟨h.toGood,h.dark,h.unit⟩
  face := rfl
  pad := le_rfl
  batch := le_rfl
  trim := by
    rintro A ⟨f,t,g⟩
    exact ⟨f,t,b.tendsto.eventually g⟩
  kit := a.tray.mono fun j h => le_of_eq (congrArg (·.kit) h.symm)
  scale := by
    intro w A z h
    refine ⟨2,b.eventually_iff.mpr ?_⟩
    filter_upwards [st,h.marked,h.allowed.valid,h.allowed.fits] with i g hi k f
    have t := g _ hi.2 (hi.1.subset.trans k) (f.mono hi.1.subset)
    have lt : (m.scale i).unit (z i) < 2 * (m.scale i).unit (z i) := by
      rw [two_mul]
      exact lt_add_of_pos_left _ (Scale.unit_pos ..)
    filter_upwards [t.eventually (gt_mem_nhds lt), b.back i] with j hj e
    subst i
    exact le_of_lt hj

end Emission.Calendar

namespace XP

variable {t : Narrow x} {u : Narrow y}

lemma Twinkles.version (h : Twinkles c F t u m n) (a : ℚ) :
    (c.dock m n F).Version (t.duo F a m) (u.duo F a n) where
  zone := rfl
  cut d k := h.mono fun _ hi w A kit fit plain => (hi w).coupon d k A kit fit plain

end XP

end OAI.NumberTheory.Langlands.LatticeModifications
