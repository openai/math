module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Burst
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Sunrise
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ambo.Mirror
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Brunch
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Crest
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.BareFluent
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Land
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ambo.Glass
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest

@[expose] public section
noncomputable section

/-!
# Dry drive

Endow a total-palette standing wage and stride with an active lane's
bare guardian from a primed axis.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Stereo Emission Tide

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {T : Theme I} {x : Years K T}
variable {U : UFrame I} {m : T.Records} {F G H : Face} {u : Twin}
variable {p : x.Buttons} {s : ℕ → ℕ}

abbrev engine (x : Years K T) (m : T.Records) (F : Face) :=
  bareOffice F (x.viewer m)

abbrev along (x : Years K T) (m : T.Records) (U : UFrame I) (F : Face) :=
  dry (m.station U F) (x.viewer m)

variable [Serre.Available.{0}] {Z : Type}
variable {w : Wage U (x.lamp m) Z}

lemma dry_cover {j : Ambo (x.machine m) Idle} {R}
    (k : Guardian (rerole (x.edict m U F) R) (engine x m F))
    (t : ∀ p, j.credit w p = ⊤) :
    j.Covers (rerole (x.edict m U F) R) (engine x m F) w :=
  .frozen (fun h => k.tip_top ⟨h.lit.1,h.2.1⟩ (Subsingleton.elim ..))
    (fun _ _ _ => le_top.trans (t _).ge)

variable [GeneralizedBooleanAlgebra Z]

abbrev DryDrive (m : T.Records) (H F : Face) (w : Wage U (x.lamp m) Z) :=
  Drive (m.station U H) (x.edict m U F) (engine x m F) w (along x m U F) (fun _ => 0)

omit [GeneralizedBooleanAlgebra Z] in
abbrev DryTower (m : T.Records) (H F : Face) (w : Wage U (x.lamp m) Z) :=
  Ambo.Tower (M := x.machine m) (D := Idle) (s := m.station U H) (e := x.edict m U F)
    (o := engine x m F) (w := w) (r := along x m U F) (yaw := fun _ => 0)

lemma dry_early
    (b : w.Bounty (m.station U H) (x.viewer m) (m.station U F))
    (k) {t : Stamp (x.machine m)} (h : t.Normal (m.station U F)) :
    w.EarlySeeds (m.station U H) (x.viewer m) (along x m U F) (dryRay F) k (m.station U F) t := by
  intro u g pitch R many A sp
  obtain ⟨_,_,a,f,l,d⟩ := b _ _ pitch _ many _ sp
  refine ⟨_,_,⟨pitch,a⟩,f,d k,?_⟩
  filter_upwards [l.1,h.allowed.valid] with i h using h (t.mark i)

variable [OpenWater] [HarborCore] [Bare.Hand] [Forge.BurstLaw]

lemma dry_guardian (ax : Primed U p s F m) :
    Guardian (x.edict m U F) (engine x m F) := by
  obtain ⟨_,a⟩ := ax.age
  exact ⟨a.keystone, fun w => w, rfl, fun _ => a.dock.push _,
    a.dock,⟨_,era_salad ax ax.calories.choose_spec.1⟩⟩

lemma dry_drive (h : w.Standing (m.station U H) (x.viewer m))
    (ax : Primed U p s F m) (sub : F ⊆ H)
    (step : ∀ {y}, F.Sunray y → w.Stride y 0) :
    DryDrive m H F w where
  toStanding := h
  stride := by rintro _ _ ⟨sun,rfl⟩; exact step sun
  valid a := a.2.1.enlarge ⟨rfl,rfl,sub⟩
  guardian := dry_guardian ax
  motion _ _ e := e
  advance pg xx := white_plus xx pg.1.supports pg.1.nonneg
  axis a := a.2

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

/-!
# Era patio for paired stations
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Stereo Emission Tide

variable {I : Type}

section
variable {M : Machine I}

lemma watch_width (d : Bool) (y : Qty) (b : Batch M.N) (x : Qty) :
    (Watch.pair (M := M) d y b).width x = x+y := by
  cases d
  · exact add_comm ..
  · rfl

variable {D ι : Type} [AddCommGroup D]
variable [Serre.Available.{0}] {Z : Type}
variable {e : Edict M D ι} {s Y : Station I}
variable {o : Office M D} {w : Wage s.U o.lamp Z}
variable {r : Cuisine.Route M} {yaw : ℚ → D} {ray : Qty → ℚ → Prop}

lemma array_split (g : e.st.Fork Y s) (stock : WellStocked Y.U Y.K Y.F)
    (k : ∀ z c, w.pose z c → ∃ x b y, ∃ pay : D → ℚ,
      e.head.live x b ∧ Y.F.White y ∧ x+y=z ∧ pay b=c ∧
      ∀ {a v n d t l}, Stamp.Normal t e.st → Swell M Y y a v n d → g.Sync t.mark n l →
        (Ambo.pair t true y a v d l pay).Tower s e o w r yaw ray)
    {t} (f : Stamp.Final (M := M) t s) :
    Arrayed s e o w r yaw ray t.mark := by
  obtain ⟨i,j,L,R,sync⟩ := split_final g f
  intro z c pose
  obtain ⟨_,_,_,_,w,h,rfl,rfl,T⟩ := k z c pose
  obtain ⟨_,p,-⟩ := land_swell stock R.1 .empty (.of_forall fun _ => Kit.empty_before _ _)
    h zero_le_one
  exact ⟨_,_,_,T L.1 p sync,rfl,rfl,L,w,rfl,rfl⟩

end

variable {K : Ac.{0}} [Tensor K] {T : Theme I} {x : Years K T}
variable {U : UFrame I} {m : T.Records} {F G H : Face} {u : Twin}
variable {p : x.Buttons} {s : ℕ → ℕ}

lemma primed_final (a : Primed U p s F m) :
    ∃ t : Stamp (x.machine m), t.Final (m.station U F) :=
  let ⟨_,k⟩ := a.age
  ⟨_,k.scenery.final k.decks⟩

structure Patio (U : UFrame I) (p : x.Buttons) (s : ℕ → ℕ)
    (m : T.Records) (H : Face) (wide : Qty → Prop) (b : Bay F) (d : Bay G) : Prop where
  av : Avenue H wide b d
  front : Primed U p s F m
  back : Primed U p s G m
  joint : Primed U p s H m
  solo : (x.machine m).SoloSlot U

namespace Patio
variable {wide : Qty → Prop} {b : Bay F} {d : Bay G}
variable (h : Patio U p s m H wide b d)
include h

lemma symm : Patio U p s m H wide d b :=
  ⟨h.av.symm,h.back,h.front,h.joint,h.solo⟩

lemma sep : Disjoint F.slots G.slots := by
  rw [h.av.run.slots,h.av.side.slots]
  exact h.av.apart

lemma fork : (m.station U F).Fork (m.station U G) (m.station U H) :=
  ⟨⟨h.sep,h.av.face.symm⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

lemma stock : WellStocked (m.station U G).U (m.station U G).K (m.station U G).F :=
  h.back.age.choose_spec.decks.wellStocked

variable {D ι : Type} [AddCommGroup D]
variable [Serre.Available.{0}] {Z : Type}
variable {e : Edict (x.machine m) D ι} {o : Office (x.machine m) D}
variable {w : Wage e.st.U o.lamp Z}

lemma mirror (eq : e.st = m.station U F)
    {j : Ambo (x.machine m) D}
    {dir y a v n c}
    (r : j.watch = .pair dir y a)
    (k : Swell (x.machine m) (m.station U G) y a v n c) (l) :
    Nonempty (j.Mirror e o w l) := by
  have cal := h.back.calories.choose_spec.1
  apply Ambo.mirror_pair (A := G.slots) r
  · rw [eq]; exact h.solo
  · rw [eq]; exact h.sep.symm
  · rw [eq]; exact k.marked.toClear.stays
  · rw [eq]; exact cal.rank_bound (cal.holds k)

end Patio

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
