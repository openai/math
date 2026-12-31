module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage.Wake
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Horizontal comparison on tiny intervals

We need common arrays for late matched orbits under projection from big slab to a
strip, using only the through-this-strip prefix on the source. Reset sandwich
(`Clears`) only relates horizontal prefixes to total wakes, not individual
pieces. The comparison is local on each strip.

For strip [x,z], enlarge [0,H] to wide [0,x+H]. Also consider
rear [x,x+H] and mark [z-2δ,x+H]. Take on wide the wake of width z-3δ,
killed on mark by reset.

* Each piece-fringe of this wake goes to its piece on big and rear (width H).
  On big it goes to the strip-prefix, since killed on the rest after z.
* On rear it is killed on mark, hence contained by reset in a wake of width h-δ.
  Thus it goes to the *same-piece* fringe of width h-δ there. Hence also on
  the strip itself. Now we can compare to the matched orbit by late coincidence.
* The span fills the strip up to width-loss 3δ. Indeed a vector from that wake
  projecting to zero on strip projects to zero on rear by CRT, so we lose at
  most width x.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage

open Arena

open Sparse Restr Incidence Real
open scoped Ac

variable {V A G : Type} {P : PhaseData G}
variable {C : Ac.{0}} [Abel C] [Measured C]
variable [Fintype A] {s : Sky C V A P} {b b' : Board} {h : b.High} {h' : b'.High}

/-- Reset sandwich, with margin δ. -/
def Clears (s : Sky C V A P) (m : Chart P) (I : Zone) (δ : ℝ) : Prop :=
  ∀ (p : Port s) (y : A → ℝ) (a : A), s.W.addr s.v = some a →
    y ≤ p.x → (∀ i, i ≠ a → p.x i = y i) → 0 ≤ width y →
    ∀ u, 0 < u →
      (p.x a - y a + δ ≤ u → (s.shrink I p.x y).ker ≤ p.wake m I u) ∧
      (u + δ ≤ p.x a - y a → p.wake m I u ≤ (s.shrink I p.x y).ker)

namespace Sky

variable (s : Sky C V A P)

def stop (x : A → ℝ) (H : ℝ) (pos : 0 < H) (w : width x = H) : Port s :=
  ⟨s.station H x, ⟨pos.le, w, rfl⟩, pos⟩

theorem shrink_apply (I) {x y z} (h : y ≤ x) (g : z ≤ y) (hz : 0 ≤ width z) (u) :
    s.shrink I y z (s.shrink I x y u) = s.shrink I x z u := by
  rw [← Mor.seq_apply, s.shrink_seq I h g hz]

end Sky

structure Sounding (s : Sky C V A P) where
  I : Zone
  m : Chart P
  r : Rail A
  i : Fin r.N
  addr : s.W.addr s.v = some r.a
  δ : ℝ
  pos : 0 < δ
  small : 3 * δ < r.h
  clears : Clears s m I δ

namespace Sounding

variable (t : Sounding s)

abbrev x := t.r.x t.i.val
abbrev z := t.r.x (t.i.val + 1)
abbrev R := t.x + t.r.H
abbrev y := t.z - 2 * t.δ
abbrev u := t.z - 3 * t.δ
abbrev v := t.r.h - t.δ

theorem step : t.z = t.x + t.r.h := t.r.step _
theorem x0 : 0 ≤ t.x := t.r.nonneg _
theorem xz : t.x ≤ t.z := t.r.mono (Nat.le_succ _)
theorem zH : t.z ≤ t.r.H := t.r.mono t.i.isLt
theorem hH : t.r.h ≤ t.r.H := (le_add_of_nonneg_left t.x0).trans (t.step.ge.trans t.zH)
theorem H0 : 0 < t.r.H := t.r.pos.trans_le t.hH
theorem HR : t.r.H ≤ t.R := le_add_of_nonneg_left t.x0
theorem xy : t.x ≤ t.y := by unfold y; linarith only [t.step, t.small, t.pos]
theorem yz : t.y ≤ t.z := sub_le_self _ (by linarith only [t.pos])
theorem u0 : 0 < t.u := by unfold u; linarith only [t.step, t.small, t.x0]
theorem uH : t.u ≤ t.r.H := (sub_le_self _ (by linarith only [t.pos])).trans t.zH
theorem v0 : 0 < t.v := by unfold v; linarith only [t.pos, t.small]
theorem vh : t.v ≤ t.r.h := sub_le_self _ t.pos.le

abbrev wide := s.stop (t.r.node 0 t.R) t.R (t.H0.trans_le t.HR)
  ((t.r.width_node ..).trans (sub_zero _))
abbrev big := s.stop t.r.big t.r.H t.H0 t.r.width_big
abbrev rear := s.stop (t.r.node t.x t.R) t.r.H t.H0
  ((t.r.width_node ..).trans (add_sub_cancel_left ..))
abbrev strip := s.stop (t.r.strip t.i) t.r.h t.r.pos (t.r.width_strip _)

abbrev mark := t.r.node t.y t.R
abbrev tail := t.r.node t.z t.R
abbrev rest := t.r.rest (t.i.val+1)

theorem bw : t.big.x ≤ t.wide.x := t.r.node_mono le_rfl t.HR
theorem rw_le : t.rear.x ≤ t.wide.x := t.r.node_mono t.x0 le_rfl
theorem sb : t.strip.x ≤ t.big.x := t.r.strip_le_big _
theorem sr : t.strip.x ≤ t.rear.x := t.r.node_mono le_rfl (t.zH.trans t.HR)
theorem mr : t.mark ≤ t.rear.x := t.r.node_mono t.xy le_rfl
theorem mw : t.mark ≤ t.wide.x := t.mr.trans t.rw_le

theorem m0 : 0 ≤ width t.mark := t.r.width_nonneg (t.yz.trans (t.zH.trans t.HR))
theorem tm : t.tail ≤ t.mark := t.r.node_mono t.yz le_rfl

abbrev wake := t.wide.wake t.m t.I t.u

theorem mark_ker : t.wake ≤ (s.shrink t.I t.wide.x t.mark).ker := by
  refine (t.clears t.wide _ _ t.addr t.mw (fun _ => t.r.node_same _ _ _) t.m0 _ t.u0).2 ?_
  change _ ≤ t.r.node 0 t.R t.r.a - t.r.node t.y t.R t.r.a
  rw [Rail.node_a, Rail.node_a]
  unfold u y
  linarith

theorem rear_lo : (s.shrink t.I t.rear.x t.mark).ker ≤ t.rear.wake t.m t.I t.v := by
  refine (t.clears t.rear _ _ t.addr t.mr (fun _ => t.r.node_same _ _ _) t.m0 _ t.v0).1 ?_
  change t.r.node t.x t.R t.r.a - t.r.node t.y t.R t.r.a + _ ≤ t.v
  rw [Rail.node_a, Rail.node_a]
  unfold y v
  linarith only [t.step]

theorem kill {a} (le : a ≤ t.mark) (ha : 0 ≤ width a) {x} (hx : x ∈ t.wake) :
    s.shrink t.I t.wide.x a x = 0 := by
  rw [← s.shrink_apply _ t.mw le ha, (Mor.mem_ker ..).mp (t.mark_ker hx)]
  simp

abbrev proj := s.shrink t.I t.wide.x t.strip.x

abbrev basket := t.r.basket s.base.basic t.I
abbrev pre := t.basket.split.part (Set.Iic t.i)

theorem pre_mem {x} (hx : x ∈ t.wake) :
    s.shrink t.I t.wide.x t.big.x x ∈ t.pre := by
  have le : t.rest ≤ t.big.x := t.r.rest_le_big _
  have hm : t.rest ≤ t.mark := t.r.node_mono t.yz t.HR
  have w := t.r.rest_nonneg t.i.isLt
  rw [pre, basket, Rail.prefix_kernel]
  exact (s.shrink_apply _ t.bw le w _).trans (t.kill hm w hx)

theorem kernel :
    t.wake ⊓ t.proj.ker ≤ (s.shrink t.I t.wide.x t.rear.x).ker := by
  have hi := t.zH.trans t.HR
  have cr : (s.shrink t.I t.rear.x t.strip.x).ker ⊓
      (s.shrink t.I t.rear.x t.tail).ker = ⊥ :=
    s.base.basic.crt (t.r.sup_node t.xz hi)
      (by rw [t.r.inf_node t.xz hi, t.r.width_node]; simp) _ _
  rintro x ⟨hw, hk⟩
  refine cr.le ⟨(s.shrink_apply _ t.rw_le t.sr t.strip.width_nonneg x).trans hk, ?_⟩
  have w := t.r.width_nonneg hi
  exact (s.shrink_apply _ t.rw_le (t.tm.trans t.mr) w x).trans (t.kill t.tm w hw)

theorem proj_span :
    len C (t.I.atW t.strip.slab) - (len C).sb (t.proj.push t.wake) ≤
      t.I.size * s.n * (3 * t.δ) := by
  let k := s.shrink t.I t.wide.x t.rear.x
  have epi : k.Epic := s.base.basic.shrink_epi t.rw_le t.rear.width_nonneg _ _
  have loss : (len C).sb k.ker + len C (t.I.atW t.rear.slab) = len C (t.I.atW t.wide.slab) := by
    rw [← (len C).rk_epic epi, (len C).ker_add_rk]
  have mass := (len C).sb_push_add t.proj t.wake
  have value : (len C).sb t.wake = t.I.size * s.n * (t.x + t.r.h - 3 * t.δ) := by
    rw [wake, t.wide.len_wake _ _ ⟨t.u0.le, t.uH.trans t.HR⟩, u, t.step]
  have le : (len C).sb (t.wake ⊓ t.proj.ker) ≤ (len C).sb k.ker :=
    (len C).sb_mono t.kernel
  rw [t.rear.len_at, t.wide.len_at, show t.rear.H = t.r.H from rfl,
    show t.wide.H = t.x + t.r.H from rfl] at loss
  rw [t.strip.len_at, show t.strip.H = t.r.h from rfl]
  linarith only [loss, mass, value, le]

variable [Finite G] [Nonempty G]

theorem project_big (j) {x} (hx : x ∈ t.wide.fringe t.m t.I t.u j) :
    t.proj x ∈ (t.basket.proj t.i).push ((t.big.split t.m t.I).block j ⊓ t.pre) := by
  have hw := t.wide.le_wake _ _ _ _ hx
  have hb := t.wide.shrink_fringe t.big t.m t.I t.u0 t.bw j ⟨x, hx, rfl⟩
  refine ⟨_, ⟨t.big.fringe_block _ _ ⟨t.u0.le, t.uH⟩ _ hb, t.pre_mem hw⟩, ?_⟩
  rw [basket, Rail.proj]
  exact s.shrink_apply _ t.bw t.sb t.strip.width_nonneg _

theorem project_strip (j) {x} (hx : x ∈ t.wide.fringe t.m t.I t.u j) :
    t.proj x ∈ t.strip.fringe t.m t.I t.v j := by
  have hw := t.wide.le_wake _ _ _ _ hx
  have hr := t.wide.shrink_fringe t.rear t.m t.I t.u0 t.rw_le j ⟨x, hx, rfl⟩
  refine t.rear.shrink_fringe t.strip _ _ t.v0 t.sr j ⟨_, ?_,
    s.shrink_apply _ t.rw_le t.sr t.strip.width_nonneg x⟩
  rw [← t.rear.wake_block _ _ ⟨t.v0.le, t.vh.trans t.hH⟩]
  exact ⟨t.rear_lo ((s.shrink_apply _ t.rw_le t.mr t.m0 x).trans (t.mark_ker hw)),
    t.rear.fringe_block _ _ ⟨t.u0.le, t.uH⟩ _ hr⟩

theorem through :
    (len C).Spans (fun j =>
      (t.basket.proj t.i).push ((t.big.split t.m t.I).block j ⊓ t.pre) ⊓
        t.strip.fringe t.m t.I t.v j) (t.I.size * s.n * (3 * t.δ)) := by
  intro T hT
  refine (sub_le_sub_left ((len C).sb_mono ?_) _).trans t.proj_span
  refine (t.proj.push_le_iff ..).mpr ?_
  exact Finset.sup_le (fun j _ _ hx => hT j ⟨t.project_big j hx, t.project_strip j hx⟩)

end Sounding
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage
