module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Warp

/-!
# Deformation of admissible poses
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

namespace Pose.Seen

variable {τ σ : S.clock.Panel → StringTag p} {u : ℝ}
  {P : Pose (a.play l τ)} {Q : Pose (a.play l σ)}

lemma mark (h : Seen u P Q) : P.Mark Q :=
  ⟨h.grip.label, h.offset⟩

lemma mono (h : Seen u P Q) {v} (hv : v ≤ u) : Seen v P Q :=
  ⟨h.grip.mono hv, h.offset⟩

lemma symm (h : Seen u P Q) : Seen u Q P :=
  ⟨h.grip.symm, h.offset.symm⟩

lemma refl (u : ℝ) (P : Pose (a.play l τ)) : Seen u P P :=
  ⟨⟨Touch.refl .., .of_assoc fun _ => Associated.refl _⟩, rfl⟩

lemma has (h : Seen u P Q) (hu : 0 < u) (hP : L.Has n P) : L.Has n Q where
  tier := {
    label := by rw [← h.grip.label]; exact hP.tier.label
    bound := fun s => ((h.grip.lat s _).bounded_iff hu).mp (hP.tier.bound s)
  }
  inside := by rw [← h.offset]; exact hP.inside

end Pose.Seen

/-- A canvas extending the given admissible pose. -/
structure Canvas.Extends (e : Engine a t dc)
    (P : Pose (a.play l (t 0))) (c : Canvas l a L n H (fun z => e.tag z.1)) : Prop where
  center (u : ℝ) : Pose.Seen u (c.pose H.origin) P
  mark (z : H.Point) : P.Mark (c.pose z)

/-- Make a canvas from a regular family with positive-depth agreement. -/
private lemma extend {P : Pose (a.play l (t 0))} (hp : L.Has n P)
    {M : ∀ z : H.Point, (a.play l (e.tag z.1)).Pair}
    (hr : RegularPairs H.root_spec.ring M)
    (h0 : ∀ u : ℝ, Grip u P.pair (M H.origin))
    (hg : ∀ z, ∃ u > 0, Grip u P.pair (M z)) :
    ∃ c : Canvas l a L n H (fun z => e.tag z.1),
      c.Extends e P ∧ ∀ z, (c.pose z).pair = M z := by
  choose u up gr using hg
  exact ⟨⟨fun z => ⟨M z, P.offset⟩, fun _ _ => rfl,
      fun z => Pose.Seen.has ⟨gr z, rfl⟩ (up z) hp, hr⟩,
    ⟨fun v => ⟨(h0 v).symm, rfl⟩, fun z => ⟨(gr z).label, rfl⟩⟩,
    fun _ => rfl⟩

private lemma hasLinear :
    HasLinear (p := p) H.root_spec.ring Subtype.val :=
  regular_teich_sub (fun z => (H.good z.2).disk)

theorem extendSolo (law : DeformLaw) {P : Pose (a.play l (t 0))} (hp : L.Has n P) :
    ∃ c : Canvas l a L n H (fun z => e.tag z.1), c.Extends e P ∧
      ∀ z, Grip (e.depth z.1) P.pair (c.pose z).pair := by
  obtain ⟨M, hr, h0, hg, _⟩ := e.warp (z₀ := H.origin) law
    H.root_spec.uniformRing hasLinear H.root_B H rfl (fun z => z.2) P.pair
  obtain ⟨c,hc,eq⟩ := extend e hp hr h0
    (fun z => ⟨_, e.depth_pos (H.good z.2), hg z⟩)
  exact ⟨c,hc,fun z => by rw [eq]; exact hg z⟩

def Stages (B : (a.play l (t 0)).Pair)
    (B' : ∀ z : H.Point, (a.play l (e.tag z.1)).Pair) : Prop :=
  ∀ (b : Depths p a) {L : Lot S} {N n : ℕ} {P : Fin N → Pose (a.play l (t 0))},
    L.Staged n T b.f B P →
      ∃ c : Fin N → Canvas l a L n H (fun z => e.tag z.1),
        (∀ i, (c i).Extends e (P i)) ∧
        ∀ z, L.Staged n (H.width (pt z.1)) b.g (B' z) (fun i => (c i).pose z)

theorem extendStage (law : DeformLaw) (ord : a.Ordinary) (B : (a.play l (t 0)).Pair) :
    ∃ B' : ∀ z : H.Point, (a.play l (e.tag z.1)).Pair,
      (∀ z, Grip (e.depth z.1) B (B' z)) ∧ Stages e B B' := by
  obtain ⟨B', _, _, hg, st⟩ := e.warp (z₀ := H.origin) law
    H.root_spec.uniformRing hasLinear H.root_B H rfl (fun z => z.2) B
  refine ⟨B', hg, ?_⟩
  intro b L N n P hp
  have low : ∃ u > 0, ∀ i, u ≤ b.g i := by
    have : ∀ᶠ u in nhdsWithin 0 (Set.Ioi (0 : ℝ)), ∀ i, u ≤ b.g i :=
      eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (b.nativeG.pos i))
    exact (eventually_mem_nhdsWithin.and this).exists
  specialize st _ _ b.nativeF b.nativeG low b.lt ord
  choose M hr h0 hgr box using fun i => st _ (hp i).2
  choose c hc eq using fun i => extend e (hp i).1 (hr i) (h0 i)
    (fun z => by obtain ⟨u,up,hu⟩ := hgr i; exact ⟨u,up,hu z⟩)
  exact ⟨c,hc,fun z i => ⟨(c i).has z, by rw [eq]; exact box i z⟩⟩

/-- At a tall point over the j-th visit we can actualize every pose. -/
structure Landing (e : Engine a t dc) (l : S.Scope p) (z : H.Point)
    (j : ℤ) (k : ℝ) : Prop where
  deep : dc ≤ e.depth z.1
  enough : 0 < k * H.width (pt z.1)
  land (B : (a.play l (e.tag z.1)).Pair) :
    ∃ C : (a.play l (t j)).Pair,
      Grip dc B C ∧ Grip (k * H.width (pt z.1)) B C

lemma eventually_land (l : S.Scope p) (ht : 0 < T) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ D in atTop, ∀ {target δ} (H : Chamber o target T δ D)
      (z : H.Point) (j : ℤ),
      T ≤ H.width (pt z.1) → v o ≤ v z.1 →
      Contact (D * H.width (pt z.1)) z.1 (base p j) →
      Landing e l z j k := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (dc / T / e.c), eventually_ge_atTop (k / e.c)]
    with D pos big eff target δ H z j tall deep touch
  refine ⟨e.depth_ge deep, mul_pos hk (ht.trans_le tall), fun B => ?_⟩
  obtain ⟨C,hg⟩ := e.retag (H.good z.2) (mul_pos pos (ht.trans_le tall)) touch B
  rw [← mul_assoc] at hg
  rw [div_le_iff₀' e.positive, div_le_iff₀ ht] at big
  rw [div_le_iff₀' e.positive] at eff
  exact ⟨C,hg.mono (big.trans (mul_le_mul_of_nonneg_left tall (mul_pos e.positive pos).le)),
    hg.mono (mul_le_mul_of_nonneg_right eff (ht.le.trans tall))⟩

variable {e} {z : H.Point} {j : ℤ} {k : ℝ}

lemma Landing.exists_seen (h : Landing e l z j k)
    {c : Canvas l a L n H (fun z => e.tag z.1)}
    {P : Pose (a.play l (t 0))} (hc : c.Extends e P) :
    ∃ Q : Pose (a.play l (t j)),
      Pose.Seen (k * H.width (pt z.1)) (c.pose z) Q ∧
      Grip dc (c.pose z).pair Q.pair ∧ L.Has n Q ∧ P.Mark Q := by
  obtain ⟨b,hb,hg⟩ := h.land (c.pose z).pair
  exact ⟨⟨b, (c.pose z).offset⟩, ⟨hg,rfl⟩, hb,
    Pose.Seen.has ⟨hg,rfl⟩ h.enough (c.has z),
    ⟨(hc.mark z).label.trans hb.label, (hc.mark z).offset⟩⟩

lemma Landing.stage (h : Landing e l z j k)
    {N : ℕ} {c : Fin N → Canvas l a L n H (fun z => e.tag z.1)}
    {P : Fin N → Pose (a.play l (t 0))} (hc : ∀ i, (c i).Extends e (P i))
    {g : (a.profile false).BoxIdx → ℝ} {k' : ℝ} (hk : k' ≤ k) (hg : ∀ i, g i ≤ k)
    {B : (a.play l (e.tag z.1)).Pair} {C : (a.play l (t j)).Pair}
    (hB : Grip (k * H.width (pt z.1)) B C)
    (hp : L.Staged n (H.width (pt z.1)) g B (fun i => (c i).pose z)) :
    ∃ Q : Fin N → Pose (a.play l (t j)),
      (∀ i, Pose.Seen (k' * H.width (pt z.1)) ((c i).pose z) (Q i)) ∧
      L.Staged n (H.width (pt z.1)) g C Q ∧
      ∀ i, (P i).Mark (Q i) := by
  choose Q seen _ has mark using fun i => h.exists_seen (hc i)
  have hw := (H.width_pos _ z.2).le
  refine ⟨Q, fun i => (seen i).mono (mul_le_mul_of_nonneg_right hk hw), fun i => ⟨has i, ?_⟩, mark⟩
  have small x := (mul_le_mul_of_nonneg_left (hg x) hw).trans_eq (mul_comm ..)
  exact Scope.Quake.Box.transfer (hp i).2 (fun x => hB.mono (small x))
    (fun x => (seen i).grip.mono (small x))

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
