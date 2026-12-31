module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bell
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Brunch
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.BareFluent
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Margin
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Catch

@[expose] public section

/-!
# Paid plan

Issue renewal on both axes. Given sprint terms, first catch up to
the invoice via wet trajectories; then both auctions are in business.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply

variable {I : Type} {M : Machine I}

/-- A route that can arrive before each normal stamp. -/
def Sprinkles (s : Station I) (r : Route M) :=
  ∀ t : Stamp M, Stamp.Normal t s →
    Abundance s.U r (fun _ _ _ φ => s.Before φ.all t.text)

variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {s : Station I} {v : Viewer M} {w : Wage s.U v.lamp Z} {r : Route M}

lemma Sprinkles.early {X : Station I} (e : Sprinkles X r) (eq : X.U = s.U)
    (l : Wage.Lasts s v w r) {t : Stamp M} (n : Stamp.Normal t X) (pin) :
    Wage.EarlySeeds s v w r r.pitch pin X t := by
  have a := e t n
  rw [eq] at a
  intro u g pitch R many A sp
  obtain ⟨_,_,p,f,before⟩ := a u g pitch R many A sp
  exact ⟨_,_,⟨pitch,p⟩,f,l _ _ _ _ _ ⟨pitch,p⟩,before⟩

lemma demand_bid {m} (d : Wage.Demand s v w r m) :
    Wage.Bids s v w r := by
  intro u g pitch R many A sp
  obtain ⟨_,_,p,f,t⟩ := d u g pitch R many A sp
  exact ⟨_,_,p,f,m,t⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Stereo Emission Tide

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {T : Theme I} {x : Years K T}
variable {U : UFrame I} {m : T.Records} {F G H : Face} {u : Twin}
variable {p : x.Buttons} {s : ℕ → ℕ}
variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]

omit [Serre.Available] in
lemma dry_sprinkles (e : Primed U p s F m) :
    Sprinkles (m.station U F) (along x m U F) := by
  rintro t n u g ⟨sun,rfl⟩ R many A sp
  obtain ⟨_,w,d,f,-⟩ := dawn e.age.choose_spec sun many sp
  refine ⟨_,_,w.2,f,?_⟩
  filter_upwards [d,n.allowed.valid] with i h using h (t.mark i)

namespace PaidPlan

variable {wide : Qty → Prop} {r : Recipe U (x.lamp m) Z}
variable {b : Bay F} {d : Bay G} {τ : XP.Narrow x} {k : ℚ}

namespace Brass
variable (h : Brass p s m H wide r b d τ k)
include h

local notation "W" => wage m wide b τ k r
local notation "S" => m.station U H
local notation "E" => τ.decree U F k m
local notation "O" => τ.office F k m
local notation "r₁" => first m τ k U F
local notation "r₂" => second m x U G

variable [OpenWater] [HarborCore]

/-!
# Paired fee stations
-/

lemma wet_tower {g : (m.station U F).Fork (m.station U G) S}
    {t y a v n c l}
    (nt : Stamp.Normal t (m.station U F))
    (wy : d.Wide y) (z : Swell (x.machine m) (m.station U G) y a v n c)
    (sync : g.Sync t.mark n l) (dir) :
    (Ambo.pair t dir y a v c l id).Tower S E O W r₁ id (XP.Live F k) where
  plays := Ambo.pair_plays _ nt z sync dir
  sends gd :=
    (h.wet_cover wy (Ambo.pair_plays _ nt z sync dir)).air gd (h.mirror rfl rfl z)
  step _ _ := rfl
  tall := by
    refine aim_tall h.av.run h.pos (fun w => ⟨w.live h.av.run h.pos,?_⟩)
    change Aim _ _ _ ((Watch.pair ..).width _) _
    rw [watch_width]
    exact h.av.aim_sum w wy

lemma dry_tower {g : (m.station U G).Fork (m.station U F) S}
    {t y fee a v n c l}
    (nt : Stamp.Normal t (m.station U G))
    (wy : Aim b.Wide b k y fee) (z : Swell (x.machine m) (m.station U F) y a v n c)
    (sync : g.Sync t.mark n l) (dir) :
    DryTower m H G W (dryRay G) (.pair t dir y a v c l (fun _ => fee)) where
  plays := Ambo.pair_plays _ nt z sync dir
  sends gd :=
    (h.dry_cover wy.1 (Ambo.pair_plays _ nt z sync dir) gd).air gd
      (h.symm.mirror rfl rfl z)
  step pitch _ := by change fee = fee + _; rw [pitch.2,add_zero]
  tall := by
    refine (sector h.av.side).tall (dryTall ⟨_,h.av.side.mem⟩) (fun w => ⟨w.1,?_⟩)
    change Aim _ _ _ ((Watch.pair ..).width _) _
    rw [watch_width,add_comm]
    exact h.av.aim_sum wy w

section
variable {t : Stamp (x.machine m)}

lemma wet_array (f : t.Final S) :
    Arrayed S E O W r₁ id (XP.Live F k) t.mark := by
  refine array_split h.fork h.stock (fun z c pose => ?_) f
  have l := Aim.project pose h.av
  have r := h.av.symm.project pose.1
  exact ⟨_,_,_,id,l.live h.av.run h.pos,r.1,h.av.recombine (h.av.white pose.1).supports,rfl,
    fun n k sync => h.wet_tower n r k sync true⟩

lemma dry_array (f : t.Final S) :
    Arrayed S (x.edict m U G) (engine x m G) W r₂ (fun _ => 0) (dryRay G) t.mark := by
  refine array_split h.fork.symm h.symm.stock (fun z c pose => ?_) f
  have l := h.av.symm.project pose.1
  have r := Aim.project pose h.av
  exact ⟨_,0,_,fun _ => c,l.1,r.1.1,h.av.symm.recombine (h.av.white pose.1).supports,rfl,
    fun n k sync => h.dry_tower n r k sync true⟩

end

/-!
# Wet drive
-/

section
variable [XP.Service]
lemma wet_guardian : Guardian E O :=
  let dock := h.front.age.choose_spec.dock
  let flat := h.funds.choose_spec.lit.pledge.flat
  ⟨(XP.Service.beats h.funds).keystone,
    fun t => XP.live_zero h.pos t.1,
    flat.zero,fun g => (flat.low g).trans (dock.push _),
    dock,⟨_,era_salad h.front h.front.calories.choose_spec.1⟩⟩
end

variable [Crosswind] [Haul.Ready]

section
variable [XP.Service]

lemma wet_drive : Drive S E O W r₁ id where
  toStanding := h.standing
  stride pitch := fun w => h.av.advance w pitch
  valid a := a.2.1.enlarge ⟨rfl,rfl,h.av.subset⟩
  guardian := h.wet_guardian
  motion _ _ := Or.inr
  advance pg xx := XP.Live.add xx pg
  axis a := a.2

variable [KeystoneLaw] [Upper.Theorem]

lemma wet (bid : Wage.Bids S (x.viewer m) W r₁) :
    Wage.Lasts S (x.viewer m) W r₁ :=
  h.wet_drive.lasts h.swing.mobile (h.wet_array (primed_final h.joint).choose_spec) bid

end

variable [Bare.Hand] [Forge.BurstLaw]

lemma dry_drive : DryDrive m H G W :=
  Cuisine.dry_drive h.standing h.back h.av.symm.subset fun sun => by
    intro _ _ w
    rw [add_zero]
    exact h.av.keep w sun.supports sun.nonneg

variable [KeystoneLaw] [Upper.Theorem]

lemma dry (bid : Wage.Bids S (x.viewer m) W r₂) :
    Wage.Lasts S (x.viewer m) W r₂ :=
  h.dry_drive.lasts h.swing.mobile (h.dry_array (primed_final h.joint).choose_spec) bid


/-! # The plan -/

variable [XP.Service]

local notation "X" => m.station U F
local notation "Y" => m.station U G

theorem plan (rain : Sprinkles X r₁) :
    Plan m H wide b d τ k r where
  seats := h.seats
  uniform := h.uniform
  wet := h.wet
  dry := h.dry
  wet_read l n wy w sync dir :=
    h.wet_drive.broadcast (h.wet_tower n wy w sync dir) (rain.early (s := S) rfl l n _)
  dry_read l n wy w sync dir :=
    h.dry_drive.broadcast (h.dry_tower n wy w sync dir)
      ((dry_sprinkles h.back).early (s := S) rfl l n _)
  spring := by
    intro post pin fee cues _ _ real res smooth offer L R
    have := h.standing.ci
    have ax : AddRoom X S := ⟨rfl,rfl,h.av.subset⟩
    have ay : AddRoom Y S := ⟨rfl,rfl,h.av.symm.subset⟩
    have wx : Wage.Runway W X (r₁).pitch :=
      ⟨h.wet_drive.stride,fun t => t.1.supports,fun t => t.1.nonneg,fun t => t.2⟩
    have wy : Wage.Runway W Y (r₂).pitch :=
      ⟨h.dry_drive.stride,fun t => t.1.supports,fun t => t.1.nonneg,fun t => t.2.ge⟩
    have head := h.av.headStart (w := W) (pitch := (r₁).pitch)
      rfl h.pos (fun _ _ g => g.live)
    have C : Wage.Charges S W fee :=
      L.supply.charges h.seats h.uniform real res wx (head _) h.symm.stock ax offer smooth
    have Match : Wage.Matches W post cues := offer.matches_of_charges C real
    have f : FloatsBox (x.machine m) S := h.swing.reel.floats
    exact ⟨⟨C,
      h.wet (demand_bid (L.demand h.seats f real res wx h.symm.stock ax Match)),
      h.dry (demand_bid (R.demand h.seats f real res wy h.stock ay Match))⟩,Match⟩

end Brass
end PaidPlan
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
