module

public import OAI.NumberTheory.Langlands.DisplayAPI
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Endpoint replay

Any Gauss or reindexed endpoint reading of countably many gap tests
is already a reading at some family of endpoints (before reindexing).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

@[simp]
lemma Cloud.Test.gap_map [Wires.ExtensionKit.{0,0}] {A B : Cloud} (t : A.Test) (e : A.Emb B) :
    (t.map e).gap = t.gap := by
  simp only [gap, map, ← e.sub_inf, e.sb_sub]

namespace ArithmeticShtukas.Display.Slide

open Cloud Wires Filter
open scoped Topology

variable [Serre.Available.{0}] [Brew] [Blend] [ExtensionKit.{0,0}]
variable {I J L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I} {W : UFrame J}
variable [U.CI] [W.CI] {P : Pod B D} {Lid : Slide S a}

namespace ReindexOk

variable {r : W.Reindex U} (h : Lid.ReindexOk r)
include h

lemma gap_ep (t : (Lid.rig U).actor.Test) (z : a.Ends I) :
    ((t.map (Lid.incl r)).sp ((Lid.rig W).ep (fun j => z (r j)))).gap =
      (t.sp ((Lid.rig U).ep z)).gap := by
  simp only [Test.map, Test.sp, Test.gap, h.ep]
  exact (t.sp ((Lid.rig U).ep z)).gap_map (r.brook fun _ => B)

lemma gap_slot (t : (Lid.rig U).actor.Test) {K} (s : Shot S a U K) :
    ((t.map (Lid.incl r)).sp ((Lid.rig W).slot (s.reindex r))).gap =
      (t.sp ((Lid.rig U).slot s)).gap := by
  simp only [Test.map, Test.sp, Test.gap, h.slot]
  exact (t.sp ((Lid.rig U).slot s)).gap_map (r.brook fun _ => V.brew fun _ => B)

end ReindexOk

variable [B.Central]

namespace Certifies

variable {t : (Lid.rig U).actor.Test} {w : I → Witness P} (hc : Lid.Certifies t w)
include hc

lemma ep_self (h : Lid.Valid P) (z : a.Ends I) :
    Tendsto (fun i => (w i).read (z i)) U.f (𝓝 (t.sp ((Lid.rig U).ep z)).gap) := by
  rw [← (h.reindex (.id U)).gap_ep]
  exact hc.ep (.id U) z

lemma slot_self (h : Lid.Valid P) {K} (s : Shot S a U K) :
    Tendsto (fun i => (w i).slot S a.c (s.z i) (s.t i)) U.f
      (𝓝 ((t.sp ((Lid.rig U).slot s)).gap / s.scale)) := by
  rw [← (h.reindex (.id U)).gap_slot]
  exact hc.slot (.id U) (s.reindex (.id U))

end Certifies

omit [Serre.Available.{0}] [Brew] [Blend] [ExtensionKit.{0,0}] in
private lemma realize {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    {Y : I → Type*} [∀ i, Nonempty (Y i)] (g : ∀ i, Y i → T) (b : T)
    (h : ∀ s, IsOpen s → b ∈ s → ∀ᶠ i in U.f, ∃ y, g i y ∈ s) :
    ∃ y : ∀ i, Y i, Tendsto (fun i => g i (y i)) U.f (𝓝 b) := by
  obtain ⟨s, hs⟩ := (𝓝 b).exists_antitone_basis
  have he (n : ℕ) : ∀ᶠ i in U.f, ∃ y, ∀ k < n, g i y ∈ s k := by
    obtain ⟨t, ht, ho, hb⟩ := mem_nhds_iff.mp (hs.mem n)
    filter_upwards [h t ho hb] with i hi
    exact hi.imp fun y hy _ hk => hs.antitone hk.le (ht hy)
  obtain ⟨y, hy⟩ := U.saturation_nat (P := fun i k y => g i y ∈ s k) he
  refine ⟨y, fun t ht => ?_⟩
  obtain ⟨k, hk⟩ := hs.mem_iff.mp ht
  exact (hy k).mono fun _ hi => hk hi

namespace Valid

variable (h : Lid.Valid P) {N : Type*} [Countable N] (t : N → (Lid.rig U).actor.Test)
include h

lemma replay_family (r : W.Reindex U) {Y : I → Type*} [∀ i, Nonempty (Y i)]
    (z : ∀ i, Y i → N → a.End) (x : ∀ j, Y (r j)) :
    ∃ y : ∀ i, Y i, ∀ n,
      (((t n).map (Lid.incl r)).sp ((Lid.rig W).ep fun j => z (r j) (x j) n)).gap =
        ((t n).sp ((Lid.rig U).ep fun i => z i (y i) n)).gap := by
  choose w hw using fun n => h.cert U (t n)
  let g (i : I) (u : Y i) (n : N) := (w n i).read (z i u n)
  let b n := (((t n).map (Lid.incl r)).sp ((Lid.rig W).ep fun j => z (r j) (x j) n)).gap
  have hj : Tendsto (fun j => g (r j) (x j)) W.f (𝓝 b) :=
    tendsto_pi_nhds.mpr fun n => (hw n).ep r (fun j => z (r j) (x j) n)
  have hu : ∀ s, IsOpen s → b ∈ s → ∀ᶠ i in U.f, ∃ y, g i y ∈ s := by
    intro s ho hb
    rw [← r.eventually_iff]
    exact (hj.eventually (ho.eventually_mem hb)).mono fun j h => ⟨x j,h⟩
  obtain ⟨y, hy⟩ := realize g b hu
  exact ⟨y, fun n => tendsto_nhds_unique (tendsto_pi_nhds.mp hy n)
    ((hw n).ep_self h (fun i => z i (y i) n))⟩

lemma replay (r : W.Reindex U) (x : a.Ends J) :
    ∃ y : a.Ends I, ∀ n,
      (((t n).map (Lid.incl r)).sp ((Lid.rig W).ep x)).gap =
        ((t n).sp ((Lid.rig U).ep y)).gap :=
  h.replay_family t r (Y := fun _ => a.End) (fun _ z _ => z) x

lemma replay_gauss :
    ∃ z : a.Ends I, ∀ n, (t n).gap = ((t n).sp ((Lid.rig U).ep z)).gap := by
  choose w hw using fun n => h.cert U (t n)
  let g (i : I) (z : D.Pt) (n : N) := (w n i).read z
  let f (i : I) (n : N) := (w n i).gauss a.c
  have hi (i : I) : Tendsto (g i) a.g.f (𝓝 (f i)) := by
    refine tendsto_pi_nhds.mpr fun n => ?_
    exact tendsto_const_nhds.add (h.slots.law.lim (w n i).poly a.pos (w n i).d)
  have hu : Tendsto f U.f (𝓝 fun n => (t n).gap) :=
    tendsto_pi_nhds.mpr fun n => (hw n).gauss
  obtain ⟨z,hz⟩ := realize (U := U) (fun i (z : a.End) => g i z) (fun n => (t n).gap) <| by
    intro s ho hb
    filter_upwards [hu.eventually (ho.eventually_mem hb)] with i h
    obtain ⟨z,hz,hg⟩ := (a.ae.and ((hi i).eventually (ho.eventually_mem h))).exists
    exact ⟨⟨z,hz⟩,hg⟩
  exact ⟨z, fun n => tendsto_nhds_unique (tendsto_pi_nhds.mp hz n) ((hw n).ep_self h z)⟩

end Valid
end ArithmeticShtukas.Display.Slide
end OAI.NumberTheory.Langlands
