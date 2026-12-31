module

public import OAI.NumberTheory.Langlands.LatticeModifications.Freeze
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.DayRadio
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Clear

/-! # Focusing and the single-mark tray -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape}
  {v : I → Venue l y} {z : ℕ}

open Drift Filter

namespace Fleck
variable {f : Fleck v z} {x : l.RootDay (y z)} {h : Neutral l.perm ((y z).profile false).word}
  {c : ((y z).one false h).Coast}

lemma FirstLight.radio (a : f.FirstLight U x)
    (eq : l.field.station x = c ()) : f.FirstLight U (Drift.radio c) := by
  have e : l.field.station (Drift.radio c) = l.field.station x :=
    (l.field.station_radio _).trans eq.symm
  obtain ⟨s,hs,r⟩ := Wall.FieldOver.station_eq.mp e
  obtain ⟨t,ht,k⟩ := a.near
  refine ⟨?_,_,lt_min hs ht,?_⟩
  · have g : l.dayK (Drift.radio c) = l.dayK x := by
      erw [l.dayK_eq, l.dayK_eq, e]
    unfold Blot.Reads
    rw [g]
    exact a.reads
  filter_upwards [k] with i hi
  obtain ⟨y,p,q⟩ := hi
  exact ⟨y,p,(r.mono (min_le_left ..)).trans (q.mono (min_le_right ..))⟩


lemma FirstLight.focus (a : f.FirstLight U x)
    {Z v₀} (lim : Venue.Limit U Z v v₀) (hz : z ∈ Z) :
    ∃ d, f.Focus U x d := by
  obtain ⟨s,hs,r⟩ := TagSynch.residual (v₀.tag z)
  obtain ⟨t,ht,k⟩ := a.near
  refine ⟨_,lt_min hs ht,?_,?_⟩
  · have e : ∀ᶠ i in U.f, TagSynch s ((v i).tag z) (v₀.tag z) :=
      eventually_all.mpr fun _ => lim _ hz _ _
    exact e.mono fun _ g => (g.trans r).mono (min_le_left ..)
  filter_upwards [k] with i hi
  obtain ⟨y,p,q⟩ := hi
  exact ⟨y,p,q.symm.mono (min_le_right ..)⟩

abbrev solo (f : Fleck v z) (c : ((y z).one false h).Coast) :
    Tray l ((y z).one false h) where
  ι := Unit
  root _ := c
  foot _ := f.blot.foot l

lemma solo_spaced [HaveLocale] (a : f.blot.Reads (radio c)) :
    ∃ V, (f.solo c).Spaced {c} V := by
  refine (f.solo c).spaced_of (fun _ => ?_) (fun ne => (ne (Subsingleton.elim ..)).elim)
    (fun _ => Finset.mem_singleton_self _)
  unfold Blot.Reads at a
  rw [l.dayK_radio] at a
  exact a

end Fleck
end OAI.NumberTheory.Langlands.LatticeModifications

