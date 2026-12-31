module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Day.Kindling
import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Day.Priming

/-!
# Sconce ignition

Major seams and activation after assembly. No closure imports.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open FieldSetup Scope Wall Ordnance Campaign

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}
variable [Serre.Available.{0}]

structure Lights (f : Fleet R p) (l : S.Scope p) : Prop where
  passage {u : Fixture f} {h : Hall u l} (d : h.Day) :
    d.Tenor → ∀ {n ap}, d.Piano n ap → d.Passage n
  pace {u : Fixture f} {h : Hall u l} (d : h.Day) :
    ∀ {n ap}, d.Piano n ap → d.Paced n
  radius {u : Fixture f} (h : Hall u l) : h.Spark → h.Radius
  kit {u : Fixture f} (h : Hall u l) : KitLaw h.shape
  parade : ∃ c : Census, c.Parade l
  heart (u : Fixture f) (h : Hall u l) (P) : h.r.Hot u.U h.A P u.v (h.tone P)
  seller : SellerLaw f l
  covers : Drift.Covers l
  pin : f.SinglePinLaw l

variable [BT.AptAPI.{0}] [WarrantLaw.{0,0}] [HaveLocale]

omit [BT.AptAPI] in
lemma Lights.beam
    (light : Lights f l) (h : Hall u l) (div : h.q.Divided)
    (P : Reserve) (live : h.r.Live u.U P h.A) :
    h.Top P ∧ (h.Spark ∨ h.HotAsh → h.Beam P) := by
  obtain ⟨c,hc⟩ := light.parade
  obtain ⟨d,yes⟩ := h.daylight hc.toBasic div
  have tenor := d.tenor hc.toRadiant yes (light.heart u h)
  refine ⟨tenor.top P, fun how => ?_⟩
  obtain ⟨_,pianos⟩ := hc.piano h.g
  obtain ⟨_,hp⟩ := pianos yes
  have pass := light.passage d tenor hp
  refine Hall.Day.beam light.seller (light.kit h) hc.toFanfare yes tenor hp pass
    (Hall.Day.Kerosene.wick light.covers ?_) live
  rcases how with spark | ash
  · have ord : h.g.Ordinary := fun _ => spark.ord
    exact Hall.Day.kerosene hp tenor pass ord (light.pace d hp) (light.radius h spark)
  · exact Hall.Day.kerosene_hot ash tenor

theorem Lights.shelfSingle
    (light : Lights f l) (rig : f.Rigorous) : f.ShelfSingle l Quake.Divided := by
  refine Sconce.shelfSingle rig light.pin (fun u => ⟨?_,?_⟩)
  · intro h div P live
    exact (light.beam h div P live).1
  · intro h div how P live
    obtain ⟨top,b⟩ := light.beam h div P live
    exact (b how).lower top

end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
