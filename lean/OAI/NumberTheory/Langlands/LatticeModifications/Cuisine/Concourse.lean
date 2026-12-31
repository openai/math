module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bonanza
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Patio
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Swing
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ambo.Glass

@[expose] public section

/-!
# Sector court

The total palette as its own active lane.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Stereo Emission Tide

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {T : Theme I} {x : Years K T}
variable {U : UFrame I} {m : T.Records} {F G H : Face} {u : Twin}
variable {p : x.Buttons} {s : ℕ → ℕ}
variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]

namespace BarePlan

variable {wide : Qty → Prop} {r : Recipe U (x.lamp m) Z} {ray : Qty → ℚ → Prop}

structure Court (p : x.Buttons) (s : ℕ → ℕ) (m : T.Records)
    (H : Face) (wide : Qty → Prop) (r : Recipe U (x.lamp m) Z) : Prop where
  era : Primed U p s H m
  sector : Sector H wide
  live : Live (m.station U H) r wide

abbrev Bays (m : T.Records) (H F : Face) (w : Wage U (x.lamp m) Z) :=
  Arrayed (m.station U H) (x.edict m U F) (engine x m F) w (along x m U F) (fun _ => 0)

namespace Court
variable (h : Court p s m H wide r)
include h

lemma tall : Tall H (bareHead H) (dryRay H) (fun _ => 0) :=
  dryTall h.era.age.choose_spec.nonempty

section
variable [OpenWater] [HarborCore]

lemma tower (k : Tall H (bareHead H) ray (fun _ => 0)) {t}
    (n : Stamp.Normal t (m.station U H)) :
    DryTower m H H (r.wage wide) ray (.full t (fun _ => 0)) where
  plays := Ambo.full_plays _ n
  sends g := (dry_cover g (fun _ => rfl)).air g (Ambo.mirror_full rfl)
  step pitch _ := (zero_add _).trans pitch.2 |>.symm
  tall := h.sector.tall k (fun a => ⟨h.sector.white a,a,rfl⟩)

lemma array (k : Tall H (bareHead H) ray (fun _ => 0)) {t : Stamp (x.machine m)}
    (f : Stamp.Final t (m.station U H)) :
    Bays m H H (r.wage wide) ray t.mark :=
  fun _ _ a => ⟨_,_,0,h.tower k f.1,rfl,rfl,f,h.sector.white a.1,rfl,a.2.symm⟩

end

variable [Crosswind] [Haul.Ready]

lemma standing : Wage.Standing (m.station U H) (x.viewer m) (r.wage wide) :=
  backed h.era h.live h.sector.white

lemma mobile (sw : Toss m H r wide) :
    Wage.Mobile (m.station U H) (x.viewer m) (r.wage wide) :=
  bare_mobile h.era h.standing.seats sw

variable [OpenWater] [HarborCore] [Bare.Hand] [Forge.BurstLaw]

lemma via (a : Primed U p s F m) (sub : F ⊆ H) :
    DryDrive m H F (r.wage wide) :=
  dry_drive h.standing a sub fun sun => by
    intro _ _ w
    exact ⟨h.sector.add w.1 (sun.supports.mono sub) sun.nonneg,(add_zero _).trans w.2⟩

lemma drive : DryDrive m H H (r.wage wide) :=
  h.via h.era (Finset.Subset.refl H)

lemma reads (b : Bounty m H wide r H)
    {t} (n : Stamp.Normal t (m.station U H)) :
    Reads m wide r H .full t :=
  h.drive.broadcast (h.tower h.tall n) (dry_early b _ n)

variable [KeystoneLaw] [Upper.Theorem]

lemma lasts (sw : Toss m H r wide) (b : Bids m H wide r H) :
    Lasts m H wide r H :=
  h.drive.lasts (h.mobile sw) (h.array h.tall (primed_final h.era).choose_spec) b

end Court

section
variable [OpenWater] [HarborCore] [Bare.Hand] [Forge.BurstLaw] [Crosswind] [Haul.Ready]
variable [KeystoneLaw] [Upper.Theorem]

theorem single {σ : Bay F} (e : Primed U p s F m) (k : σ.Sound)
    (l : Live (m.station U F) r σ.Wide) :
    Single m σ r :=
  have h := Court.mk e (sector k) l
  ⟨h.lasts,h.reads⟩

end

/-!
# Bare pair lounge

Cover one axis at a time by parking static watches in the other.
-/

variable {b : Bay F} {d : Bay G}

structure Lounge (p : x.Buttons) (s : ℕ → ℕ) (m : T.Records)
    (H : Face) (wide : Qty → Prop) (r : Recipe U (x.lamp m) Z)
    (b : Bay F) (d : Bay G) : Prop extends Patio U p s m H wide b d where
  live : Live (m.station U H) r wide

namespace Lounge
variable (h : Lounge p s m H wide r b d)
include h

lemma swap : Lounge p s m H wide r d b :=
  ⟨h.symm,h.live⟩

lemma court : Court p s m H wide r :=
  ⟨h.joint,h.av.sector_joint,h.live⟩

variable [OpenWater] [HarborCore]

lemma tower {g : (m.station U F).Fork (m.station U G) (m.station U H)}
    {t y a v n c l} (nt : Stamp.Normal t (m.station U F))
    (wy : d.Wide y) (k : Swell (x.machine m) (m.station U G) y a v n c)
    (sync : g.Sync t.mark n l) (dir) :
    DryTower m H F (r.wage wide) (dryRay F) (.pair t dir y a v c l (fun _ => 0)) where
  plays := Ambo.pair_plays _ nt k sync dir
  sends gd := (dry_cover gd (fun _ => rfl)).air gd (h.mirror rfl rfl k)
  step pitch _ := ((zero_add _).trans pitch.2).symm
  tall := by
    refine (sector h.av.run).tall (dryTall ⟨_,h.av.run.mem⟩) (fun {z _} w => ⟨w.1,?_,rfl⟩)
    change wide ((Watch.pair (M := x.machine m) dir y a).width z)
    rw [watch_width]
    exact h.av.sum w wy

lemma array {t : Stamp (x.machine m)} (f : t.Final (m.station U H)) :
    Bays m H F (r.wage wide) (dryRay F) t.mark := by
  refine array_split h.fork h.stock (fun z c pose => ?_) f
  have l := h.av.project pose.1
  have r := h.av.symm.project pose.1
  exact ⟨_,0,_,fun _ => 0,l.1,r.1,h.av.recombine (h.av.white pose.1).supports,pose.2.symm,
    fun n k sync => h.tower n r k sync true⟩

variable [Bare.Hand] [Forge.BurstLaw] [Crosswind] [Haul.Ready]

lemma drive : DryDrive m H F (r.wage wide) :=
  h.court.via h.front h.av.subset

variable [KeystoneLaw] [Upper.Theorem]

lemma lasts (sw : Toss m H r wide) (b : Bids m H wide r F) :
    Lasts m H wide r F :=
  h.drive.lasts (h.court.mobile sw) (h.array (primed_final h.joint).choose_spec) b

lemma side {switch : Prop} (sw : switch → Toss m H r wide) : Side m H wide r F d switch where
  lasts k := h.lasts (sw k)
  reads b nt wy k sync dir := h.drive.broadcast (h.tower nt wy k sync dir) (dry_early b _ nt)

end Lounge


/-!
# Joint concourse

One lane's bounty seeds the joint at a final stamp along that lane.
Regenerate on that lane first, now licensing arbitrary bright dawns there,
which can be requested also eligible for the joint. Combined, the two
lanes suffice to climb there.
-/

private lemma seeds (b : Bounty m H wide r F) (l) :
    Wage.Seeds (m.station U H) (x.viewer m) (r.wage wide)
      (along x m U F) (dryRay F) l := by
  intro u g pitch R many A sp
  obtain ⟨_,_,a,f,_,d⟩ := b u g pitch R many A sp
  exact ⟨_,_,⟨pitch,a⟩,f,d l⟩

namespace Lounge
variable (h : Lounge p s m H wide r b d)
include h

private lemma combines {l}
    (L : Wage.Renews (m.station U H) (x.viewer m) (r.wage wide) (along x m U F) l) :
    Wage.Seeds (m.station U H) (x.viewer m) (r.wage wide)
      (along x m U H) (dryRay F) l := by
  rintro y _ ⟨sun,rfl⟩ R many A sp
  obtain ⟨_,w,_,f,j⟩ := dawn h.front.age.choose_spec sun many sp
  exact ⟨_,_,j H h.av.subset h.joint.age.choose_spec.sun,f,L _ _ _ _ w⟩

private lemma joint_seeds {l}
    (L : Wage.Renews (m.station U H) (x.viewer m) (r.wage wide) (along x m U F) l)
    (R : Wage.Renews (m.station U H) (x.viewer m) (r.wage wide) (along x m U G) l) :
    Wage.Seeds (m.station U H) (x.viewer m) (r.wage wide)
      (along x m U H) (twoRay F G) l :=
  fun y g pitch => pitch.elim (h.combines L y g) (h.swap.combines R y g)

variable [OpenWater] [HarborCore] [Bare.Hand] [Forge.BurstLaw] [Crosswind] [Haul.Ready]
variable [KeystoneLaw] [Upper.Theorem]

lemma joint_lasts (sw : Toss m H r wide) (L : Bids m H wide r F) (R : Bids m H wide r G) :
    Lasts m H wide r H := by
  obtain ⟨_,f⟩ := primed_final h.joint
  exact h.court.drive.regen_all (h.court.mobile sw) (h.court.array h.av.tall f)
    (h.joint_seeds (h.lasts sw L _) (h.swap.lasts sw R _))

lemma joint_reads (L : Bounty m H wide r F) (R : Bounty m H wide r G)
    {t} (f : Stamp.Final t (m.station U H)) :
    Reads m wide r H .full t :=
  h.court.drive.broadcast_final (h.court.tower h.av.tall f.1)
    (h.joint_seeds
      (h.drive.regen (h.array f) (seeds L _))
      (h.swap.drive.regen (h.swap.array f) (seeds R _))) f

end Lounge
end BarePlan

variable [OpenWater] [HarborCore] [Bare.Hand] [Forge.BurstLaw] [Crosswind] [Haul.Ready]
variable [KeystoneLaw] [Upper.Theorem]

theorem bonanza_main : Bonanza where
  single := BarePlan.single
  pair e k l :=
    have h := BarePlan.Lounge.mk
      ⟨strait_avenue k,e.l,e.r,e.xy,
        (e.onTokens.and e.split).mono fun _ a => Graded.soloSlot a.1 a.2⟩ l
    ⟨h.side (toss_pair e.xy),h.swap.side (toss_pair e.xy),
      fun sw => h.joint_lasts (toss_pair e.xy sw),
      h.court.reads,h.joint_reads⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
