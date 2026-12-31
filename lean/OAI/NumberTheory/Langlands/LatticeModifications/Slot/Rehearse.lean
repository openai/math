module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Tracks
public import OAI.NumberTheory.Langlands.Fr.Travel
import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Coast

/-!
# Analytic rehearsal of an array sample
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open scoped Ac
open Filter BLine Cyc
open FieldSetup
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
open Scope.Quake
local notation "o" => Cyc.base p 0
variable {a : S.QuakeShape}
  {T δ D : ℝ} {target : Set (Cyc.K p)}
  {H : Chamber (base p 0) target T δ D}
variable {L : Lot S} {n : ℕ} {t : ℤ → S.clock.Panel → StringTag p} {dc : ℝ}
  (e : Engine a t dc)
open MGL Rates

private lemma plates
    {τ : H.Point → S.clock.Panel → StringTag p}
    (c : Canvas l a L n H τ) (i : L.roll.Index) :
    ∃ X, Scope.Family H.root_spec.ring X ∧ ∀ z, L.Tracks i (c.pose z) (X z) := by
  obtain ⟨Y,g,hy⟩ := c.reg.presents (L.side i)
  let u := H.origin
  let x := ((c.pose u).site L.s i.1)
  refine ⟨fun z => { Y z with h := x.base },
    ⟨fun _ _ => rfl,g.shallow,g.tag,g.vertex,g.aux⟩,fun z => ⟨?_, ?_⟩⟩
  · exact ⟨(hy z).1.z,(hy z).1.vertex,(hy z).1.aux⟩
  · refine x.toAuto_base.trans ?_
    change (Offset.adel ((c.pose u).offset i.1))⁻¹ • (c.pose u).pair.label =
      (Offset.adel ((c.pose z).offset i.1))⁻¹ • (c.pose z).pair.label
    rw [c.fixed u z, ← (hy u).2, ← (hy z).2, g.const u z]

namespace Lot

private lemma see (hk : l.Kinematics)
    (hl : L.Ready l a n) (i : L.roll.Index) (r : (L.Jobs i).Row)
    {τ σ : S.clock.Panel → StringTag p}
    {P : Pose (a.play l τ)} {Q : Pose (a.play l σ)}
    {d : ℝ} (hd : 0 < d) (hs : Pose.Seen d P Q)
    {X} (hx : L.Tracks i P X) {t : ℝ} (ht : 0 < t)
    (big : ∀ j, t * Real.exp ((L.Jobs i).shift r) *
      S.clock.speed (L.dial i r).color j ≤ d) :
    (L.track i r X).See (L.song Q i r) 1 t := by
  have hy := L.tracks_player i Q
  have hh : toAuto X.h = toAuto (L.player i Q).h := by
    rw [hx.label, hy.label]
    change (Offset.adel (P.offset i.1))⁻¹ • P.pair.label =
      (Offset.adel (Q.offset i.1))⁻¹ • Q.pair.label
    rw [hs.offset, hs.grip.label]
  exact hk.near hx.realized hy.realized hh (hl.sorted i r) ht
    (hs.grip.toTouch.plate_near hd hs.grip.tag hx.presents hy.presents)
    big (L.part i r)

private lemma sane (hk : l.Kinematics)
    (hl : L.Ready l a n) (i : L.roll.Index) (r : (L.Jobs i).Row)
    {τ : S.clock.Panel → StringTag p} {P : Pose (a.play l τ)}
    {X} (hx : L.Tracks i P X) :
    (L.track i r X).Sane :=
  hk.sane hx.realized (hl.sorted i r).toReady _ _

variable [Fr.API p] [Digit.ShellAPI]

private lemma plays (hlaw : l.FamilyLaw)
    (s : Study (Cyc.K p))
    (hr : ∀ m, s.WRegOn H.openSet (fun z => H.root m (H.proj z)))
    (i : L.roll.Index) (r : (L.Jobs i).Row)
    {X : H.Point → l.Plate a (L.side i)} (hx : Scope.Family H.root_spec.ring X)
    {t : ℝ} (ht : 0 ≤ t) :
    PlaysOn s H.openSet t (fun z => L.track i r (X (H.proj z))) := by
  obtain ⟨const, ana⟩ := hx.analytic hr (fun _ h => h) H.root_spec.uniformRing hlaw
    (L.dial i r) (L.part i r) ((L.Jobs i).shift r)
  obtain ⟨m,hm⟩ := (ana.charts ht).exists
  exact ⟨⟨(L.track i r (X (H.proj o))).Λ, _, _⟩,
    fun z _ => ⟨const o z, hm.bounds z⟩, hm.movesOn ht⟩

/-- A canvas yields analytic paths to use in blade comparisons. One fixed
depth factor suffices to see actual jobs for times up to `B` times width. -/
lemma Ready.rehearse (hl : L.Ready l a n)
    (hk : l.Kinematics) (hlaw : l.FamilyLaw)
    (B : ℝ) (hb : 0 < B) :
    ∀ᶠ k in atTop, ∀ {target T δ D} (H : Chamber o target T δ D)
      (s : Study (Cyc.K p))
      (_ : ∀ m, s.WRegOn H.openSet (fun z => H.root m (H.proj z)))
      {τ : H.Point → S.clock.Panel → StringTag p}
      (c : Canvas l a L n H τ),
      ∃ routes : Cyc.K p → Routes L.Jobs p,
        (∀ A ≥ 0, BladeOn L.Jobs s H.openSet A routes) ∧
        ∀ z : H.Point,
          let h := H.width (pt z.1)
          ∀ {σ} (Q : Pose (a.play l σ)), Pose.Seen (k*h) (c.pose z) Q →
          ∀ i r,
            (routes z.1 i r).See (L.song Q i r) 1 (B*h) ∧
            (L.song Q i r).Sane ∧ (L.song Q i r).Bounded (L.Jobs i).m.coarse := by
  have big : ∀ᶠ k in atTop, ∀ (i : L.roll.Index) (r : (L.Jobs i).Row) j,
      B * Real.exp ((L.Jobs i).shift r) * S.clock.speed (L.dial i r).color j ≤ k :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr
      fun _ => eventually_ge_atTop _
  filter_upwards [big, eventually_gt_atTop 0] with k bg hp target T δ D H s hr τ c
  choose X hx tr using plates c
  refine ⟨fun z i r => L.track i r (X i (H.proj z)), fun A hA => ⟨?_,?_,?_⟩, ?_⟩
  · exact fun z _ i r => sane hk hl i r (tr ..)
  · exact fun z _ i r => hl.bounded (c.has _) i r (tr ..)
  · exact fun i r => plays hlaw s hr i r (hx i) (by unfold Micro.long; positivity)
  · intro z h σ Q hs i r
    have hpw : 0 < h := H.width_pos _ z.2
    have pos := mul_pos hp hpw
    have hm := hs.has pos (c.has z)
    have play := L.tracks_player i Q
    refine ⟨?_, sane hk hl i r play, hl.bounded hm i r play⟩
    dsimp only
    rw [H.proj_mem z.2]
    refine see hk hl i r pos hs (tr _ _) (mul_pos hb hpw) (fun j => ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (bg i r j) hpw.le)
    ring

end Lot
end OAI.NumberTheory.Langlands.LatticeModifications.Slot
