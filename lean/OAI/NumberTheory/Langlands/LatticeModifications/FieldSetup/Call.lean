module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.YearWeather
public import OAI.NumberTheory.Langlands.LatticeModifications.YearBooth
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# A ledger call at each trigger

The argument of RingLaw uses one common label h. The ledger call for
a trigger uses h times the archimedean offset, up to an internal
window in the J-factor (which commutes with the offset).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
open EN Supply _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {J I : Type}

namespace Scope.Quake.Site

lemma commute [HaveLocale] {q : l.Quake} {s : Bool} (x : q.Site s) (j : l.J) (g) :
    (x.window (1,j,1)).offset g = (x.offset g).window (1,j,1) := by
  refine Site.ext rfl ?_
  let := l.action
  change l.geometry.shift (l.geometry.view x.label (1,j,1)) g =
    l.geometry.view (l.geometry.shift x.label g) (1,j,1)
  rw [l.geometry_OK.as_smul, l.geometry_OK.as_smul, l.geometry_OK.shift_smul]

end Scope.Quake.Site

namespace Maple

variable {M : S.Maple J} {f : Face} {α : S.CMPlan} {h : S.Ink} {ban : Finset Nat.Primes}

public lemma Still.ledger (hs : M.Still f α) (h : S.Ink) (τ : Trigger S f) :
    ((M.ink h).offset τ.offset).Static (α τ.col τ.variant) := by
  obtain ⟨a,b,c,d⟩ := hs τ.col τ.col.prop τ.variant
  exact ⟨a,b,c,d⟩

public lemma Weather.call [GenericKit.{0}] [HaveLocale] [HaveTrajectory]
    {B : Backdrop} {o : Outpost B} {l : S.Scope o.p} {W : WireSys B.N}
    {r : l.Rigging J I} {i : I}
    {x : Mission W o l (fun _ => r.nest.shape)} {θ}
    (weather : M.Weather f α r i x.U.f x.terrain θ)
    (ok : M.OK) (write : S.Writable ban h) (fresh : o.p ∉ ban) (law : S.RingLaw)
    (hr : r.nest.Ready) (A)
    (τ : Trigger S f) :
    let center : x.Seat f := x.center hr (r.label M i h) A
    let ledger := (M.ink h).offset τ.offset
    ∃ s dial, ledger.At (r.stop i s) (α τ.col τ.variant) dial ∧
      ∀ᶠ k in x.U.f, ∃ (q : l.Quake) (z : q.Pair),
        ledger.Call (r.stop i s) (θ k) q z ∧
        (τ.path (center k) none).Fully ((z.site s).path dial none τ.shift) 1 := by
  intro center ledger
  obtain ⟨s, color, atc, hk⟩ := weather.at_col τ.col τ.col.prop
  refine ⟨s, S.dial color τ.variant, ?_, ?_⟩
  · obtain ⟨a,b,c,d,e,g,h⟩ := atc τ.variant
    exact ⟨a,b,c,d,e,g,h⟩
  filter_upwards [hk] with k hk
  obtain ⟨rfl, rfl, contact⟩ := hk
  obtain ⟨j, call⟩ := law ok weather.reads contact write fresh hr A
  refine ⟨_, _, call.offset τ.offset, ?_⟩
  let u := (center k τ.slot).site (τ.side (x.terrain k))
  change (τ.path (center k) none).Fully
    (((u.window (1,j,1)).offset τ.offset).path _ none _) 1
  rw [u.commute]
  have hs := l.detection.window (u.offset τ.offset) (1,j,1) (τ.dial (x.terrain k)) none τ.shift
  simp only [map_one, inv_one] at hs
  exact hs

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Maple
