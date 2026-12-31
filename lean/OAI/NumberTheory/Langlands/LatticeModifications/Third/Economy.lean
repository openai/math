module

public import OAI.NumberTheory.Langlands.LatticeModifications.Third.Deep
public import OAI.NumberTheory.Langlands.LatticeModifications.SailWide
public import OAI.NumberTheory.Langlands.Lot
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Files
import OAI.NumberTheory.Langlands.LatticeModifications.Quota
import OAI.NumberTheory.Langlands.LatticeModifications.Census.Radiant.Warrant

/-!
# Saturation using the economic machinery

Supply saturation from a radiant census (giving a warrant; also
gives the covers for cofinally wide windows)
and shelf law. Compare `../PressureRoots/Sonata`, `../PressureRoots/Prize`.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third

open Filter Program Campaign Wall FieldSetup.Scope

variable [GenericKit.{0}] [Serre.Available.{0}] [WarrantLaw.{0,0}]
  {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {f : Fleet R p} {c : Census}

public theorem saturation
    (rankLaw : ∀ e : f.Single, e.D.RankLaw)
    (radio : f.Radio.{0} l)
    (vital : f.Vital.{0} l)
    (basic : c.Basic)
    (rad : c.Radiant)
    (law : f.ShelfLaw l Quake.InSeason) : Saturation f l Quake.InSeason := by
  rintro _ I U _ y ⟨r, a, P, v, tier, hm⟩ hr ho (rfl : P = ⊤) unary one bounds
  let j : Program f U l y := ⟨r, a, ⊤, v, tier, hm⟩
  have valid : j.Valid := fun e => hr.capsule_valid (fun i => rankLaw (e i)) _ _
  have hot (e) : r.Hot U a ⊤ v (sheet valid e).surface :=
    (vital r (fun i => (e i).D) (fun i => (e i).has) v ⊤ hr (valid e)).1
      ((funext one).symm ▸ tendsto_const_nhds)

  let g : Rise l a.slots := ⟨fun i => y i, fun i => (hr.legal i i.prop).neutral⟩
  let G : g.Guard y a.slots := ⟨.refl _, fun _ => rfl⟩
  obtain ⟨_, k, hk, fit⟩ :=
    PressureRoots.files basic (ok := Quake.InSeason) (fun _ h => h.divided) g (G.tags r.v0)
      (fun i => hr.legal i i.prop) (fun i => hr.standard i i.prop) (fun i => ho i i.prop)
  obtain ⟨X, hx⟩ := k.nonempty

  obtain ⟨_, pos, sub⟩ := bounds.lower
  refine saturated (hv := valid) (fun e => rad.warrant hk X hx G G.views fit (hot e)) ?_ ?_
    radio hr one (Watcher.below _ _ _ _ _ pos) sub
  · intro e
    exact law r (fun i => (e i).D) (fun i => (e i).has) hr ho (r.live_top U a) one (valid e)
  · intro e target
    obtain ⟨w, hi, z, cov, le⟩ := rad.sailWide basic vital r
      (fun i => (e i).D) (fun i => (e i).has) hr ho unary (valid e) target
    exact ⟨w, hi, z, cov.subdomain bounds.upper, le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Third
