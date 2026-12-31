module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Tray
public import OAI.NumberTheory.Langlands.LatticeModifications.Brisk
public import OAI.NumberTheory.Langlands.LatticeModifications.IcingPlus
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Placing patches on residual centers

The placements can vary through the year as tags move.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Drift

open FieldSetup Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

abbrev yaw (q : l.Quake) (s : Bool)
    (h : Neutral l.perm (q.profile s).word) :=
  q.shape.one s h

namespace Tray

variable {q : l.Quake} {s : Bool} {h : Neutral l.perm (q.profile s).word}
  (r : Tray l (yaw q s h))

structure Placed (P : r.ι → SeedPatch q s) (d : ℝ) : Prop where
  pos : 0 < d
  foot (i) : (P i).footing = r.foot i
  synch (i) : Tags.String.Synch d ((P i).root.center.string s) (radio (r.root i))

namespace Placed

variable {r} {P : r.ι → SeedPatch q s} {d : ℝ} (hP : r.Placed P d)

include hP

lemma base (i) : (P i).root.center.label = (r.foot i).base :=
  congrArg (·.base) (hP.foot i)

lemma mask (i) : (P i).mask = (r.foot i).mask :=
  congrArg (·.mask) (hP.foot i)

lemma area (i) : (P i).area = (r.foot i).area :=
  congrArg (·.area) (hP.foot i)


lemma addr (i) : (P i).root.addr = r.addr i := by
  unfold Tray.addr
  rw [← hP.base i]
  rfl

lemma room (hq : q.Ahead) {i u v} {x : q.Pair}
    {z : (q.profile s).BoxIdx → ℝ} (hz : (q.profile s).Native p z)
    (le : ∀ j, z j ≤ d)
    (he : q.outDepth s z = u • v) :
    x ∈ (P i).room u v ↔
      Tags.String.LinkBox z (x.string s) (radio (r.root i)) ∧
      x.label ∈ (r.foot i).trace := by
  have sh := hq.native s (P i).root x hz
  rw [he] at sh
  rw [SeedPatch.room, Set.mem_ofPred, sh, ← Tags.String.link_iff, hP.mask, hP.addr]
  have e := Tags.String.LinkBox.mono (hP.synch i) le
  exact and_congr_left fun _ => ⟨fun p => p.symm.trans e, fun p => e.trans p.symm⟩

lemma bounded {i n} (hp : (radio (r.root i)).Bounded n) (t) :
    ((P i).root.center.string t).Bounded n := by
  have hs := ((hP.synch i).bounded_iff hP.pos).mpr hp
  have e (a b : Bool) : ((P i).root.center.string a).lat 0 =
      ((P i).root.center.string b).lat 0 := by
    have h0 := (P i).root.center.compat.2 0 0 (by simp)
    cases a <;> cases b
    exacts [rfl,h0,h0.symm,rfl]
  exact Tags.String.bounded_iff_zero.mpr (e t s ▸ Tags.String.bounded_iff_zero.mp hs)

end Placed


def Level {B} (r : Tray l B) (n : ℕ) : Prop :=
  ∀ i, (radio (r.root i)).Bounded n ∧ (r.foot i).trace ⊆ S.levels n

lemma Placed.snug {r : Tray l (yaw q s h)}
    {P : r.ι → SeedPatch q s} {d} (hP : r.Placed P d)
    {n} (hn : r.Level n) (i) : (P i).Snug n n Set.univ := by
  refine ⟨hP.bounded (hn i).1, ?_, fun _ _ _ _ => Set.mem_univ _⟩
  rw [hP.mask, hP.addr]
  exact fun _ hx => (hn i).2 ⟨_,hx,rfl⟩

open Filter

private lemma foot_bound {J D H : Type} [MeasurableSpace J] [MeasurableSpace D]
    [MeasurableSpace H] [TopologicalSpace D] [TopologicalSpace H]
    (L : CompactExhaustion D) (G : Plaque.Geo J D H)
    (hc : Continuous (Function.uncurry G.shift)) (f : G.Foot) :
    ∀ᶠ n in atTop, f.trace ⊆ L n := by
  have c : Continuous (G.shift f.base) :=
    hc.comp ((continuous_const (y := f.base)).prodMk continuous_id')
  obtain ⟨k,hk⟩ := L.exists_superset_of_isCompact (f.mask.isJordan.compact.image c)
  exact (eventually_ge_atTop k).mono fun _ hn =>
    (Set.image_mono subset_closure).trans (hk.trans (L.subset hn))

lemma eventually_foot [HaveLocale] (f : l.geometry.Foot) :
    ∀ᶠ n in atTop, f.trace ⊆ S.levels n := by
  let := l.action
  exact foot_bound S.levels l.geometry l.geometry_OK.continuous_shift f

lemma eventually_root {B : Shape (l.roster Unit)} (y : B.Coast) :
    ∀ᶠ n : ℕ in atTop, (radio y).Bounded n := by
  obtain ⟨a,ha⟩ := (radio y).exists_bounded
  exact (eventually_ge_atTop a.toNat).mono fun _ hn => ha.weaken (by omega)

lemma eventually_level [HaveLocale] {B} (r : Tray l B) :
    ∀ᶠ n in atTop, r.Level n :=
  eventually_all.2 fun _ => (eventually_root _).and (eventually_foot _)

end Tray
end Drift
end OAI.NumberTheory.Langlands.LatticeModifications

