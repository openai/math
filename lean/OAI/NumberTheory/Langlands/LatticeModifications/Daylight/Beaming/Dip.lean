module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Realm
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Circle
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleck.Soaked.Soak
public import OAI.NumberTheory.Langlands.LatticeModifications.Ewer

/-!
# Daylight through the provincial economy

`Beaming` certifies the chosen rates. For each residual footprint,
compact palette and fitted crown we produce a fiscal point site.
Its fee endorses the actual Fleck and pays (at nearby rational
speeds if desired).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Daylight

open Filter KH
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

/-- Positive yaw aperture backed by a well.
No rationality condition on the prescribed displacement weights w;
when making the offer we can use nearby weights w' for rent accounting.
The fee in each offer is valid simultaneously for all colors in K.
See `Beaming.site` to request a site at w itself when rational.
-/
structure Beaming (D : Daylight S) (c : Census) : Prop where
  flash {p : Nat.Primes} {l : S.Scope p}
    {g : Rise l Unit} {d : Diadem g} {k : Crown d}
    (o : g.Ordinary) (a : c.accept k)
    {y : ℕ → S.QuakeShape} {j : ℕ} (eq : g.y () = y j)
    {I : Type} {U : UFrame I} {v : I → Venue l y} {v₀}
    (lim : Venue.Limit U {j} v v₀)
    (fit : d.Fits (fun _ => v₀.tag j))
    {x : l.RootDay (y j)} {f : Fleck v j} (dawn : f.FirstLight U x)
    {r : ℝ} (hr : 0 < r) (lb : ∀ i, r ≤ f.blot.w i)
    {K} (hK : Compact p (y j) K) :
    ∃ b > 0, ∀ᶠ w in 𝓝 f.blot.w,
      S.clock.Native p ((y j).order false) w → AllQuot w → f.blot.w ≤ w →
      ∃ s : Site k.province, s.D = b ∧
        s.R = (fun _ => {f.blot with w}.rent) ∧
        s.Pays K (D.rate l x K * r) ∧ f.Soaked U k.province s.e

lemma Beaming.site {D : Daylight S} {c} (beam : D.Beaming c)
    {p : Nat.Primes} {l : S.Scope p}
    {g : Rise l Unit} {d : Diadem g} {k : Crown d}
    (o : g.Ordinary) (a : c.accept k)
    {y : ℕ → S.QuakeShape} {j : ℕ} (eq : g.y () = y j)
    {I : Type} {U : UFrame I} {v : I → Venue l y} {v₀}
    (lim : Venue.Limit U {j} v v₀)
    (fit : d.Fits (fun _ => v₀.tag j))
    {x : l.RootDay (y j)} {f : Fleck v j} (dawn : f.FirstLight U x)
    {r : ℝ} (hr : 0 < r) (lb : ∀ i, r ≤ f.blot.w i)
    {K} (hK : Compact p (y j) K)
    (nw : S.clock.Native p ((y j).order false) f.blot.w)
    (rat : AllQuot f.blot.w) :
    ∃ s : Site k.province,
      s.R = (fun _ => f.blot.rent) ∧
      s.Pays K (D.rate l x K * r) ∧ f.Soaked U k.province s.e := by
  obtain ⟨_,_,h⟩ := beam.flash o a eq lim fit dawn hr lb hK
  obtain ⟨s,-,hs⟩ := h.self_of_nhds nw rat le_rfl
  exact ⟨s,hs⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Daylight
