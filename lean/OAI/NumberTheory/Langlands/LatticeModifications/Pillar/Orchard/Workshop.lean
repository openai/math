module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Road

/-!
# Reduction of cube pairing to local geometric operations

A `Workshop` equips the orchard with auxiliary predicates capturing
properties of curvature over supports. It is an internal API to
separate cube manipulations from geometry.

* `gate d`: d a rational nonnegative fee.
* `quiet d x a`: the curvature of width x with price a is zero
  on the closed support of d.
* `shade d x a`: it is weak there.
* `rich d x a`: witnessed interior curvature on a model of d.
Where used, the fee d in these predicates is separately known to
be a gate.

The two main operations needed:

* `polish` (tie directions): given a rich density, can perturb
  the fee upward by amounts bounded even by εd. Obtain n
  densities and gates on whose supports the respective curvatures
  trivialize; where d is large enough, some gate reads positive.
* `collect`: in a cube where each axis has a gate on which
  the curvature increment is quiet and the gates cover,
  can assign selector prices realizing the gate conditions,
  satisfying mass balances.

-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar

namespace Orchard
open Cube

variable {σ τ : Type} {O : Orchard σ} {P : Orchard τ}

structure Workshop (O : Orchard σ) where
  gate : O.Fee → Prop
  quiet : O.Fee → (σ → ℝ) → O.Fee → Prop
  shade : O.Fee → (σ → ℝ) → O.Fee → Prop
  rich : O.Fee → (σ → ℝ) → O.Fee → Prop

namespace Workshop

variable (W : Workshop O)

def bead (O : Orchard σ) (c : ℝ) : O.Fee := fun _ => c
def clip (d : O.Fee) (c : ℝ) : O.Fee := fun s => min (d s) c
def gap (d : O.Fee) (c : ℝ) : O.Fee := bead O c - clip d c

structure Polish (d : O.Fee) (x : σ → ℝ) (a : O.Fee) (u ε : ℝ) (n : ℕ) where
  fee : Fin n → O.Fee
  g : Fin n → O.Fee
  le : ∀ j, a ≤ fee j
  bound : ∀ j, fee j ≤ a + ε • d
  weak : ∀ j, O.weak x (fee j)
  gate : ∀ j, W.gate (g j)
  quiet : ∀ j, W.quiet (g j) x (fee j)
  cover : ∀ s, u ≤ d s → ∃ j, 0 < g j s

/-- Geometric ties available on eligible vertices with gated increments. -/
def Collects : Prop :=
  ∀ {n} (z : Vtx n → σ → ℝ) (a : Vtx n → O.Fee)
    (lo : ℕ) (g : Fin n → O.Fee),
    (∀ s, lo ≤ level s → O.wide (z s) ∧ O.weak (z s) (a s)) →
    (∀ j, W.gate (g j)) →
    (∀ x, ∃ j, 0 < g j x) →
    (∀ s t j, Cube.Step s t j → lo ≤ level s →
      W.quiet (g j) (z t - z s) (a t - a s)) →
    ∃ (F : Fin n → O.Fee) (r : Vtx n → Fin n → ℝ),
      (∀ j x, 0 ≤ F j x ∧ F j x ≤ 1 ∧ (F j x ≠ 0 → 0 < g j x)) ∧
      (∀ x, ∃ j, F j x = 1) ∧
      (∀ s, lo ≤ level s → ∀ j, O.Tail (z s) (a s) (F j) (r s j)) ∧
      (∀ s, lo ≤ level s → ∑ j, r s j = O.gross (z s)) ∧
      (∀ s t j, Cube.Step s t j → lo ≤ level s → r t j = r s j)

structure Ready : Prop extends O.Sound where
  gate_mem {d} : W.gate d → d ∈ O.costs
  gate_nonneg {d} : W.gate d → 0 ≤ d
  shade_add {d x a y b} : W.gate d → W.shade d x a → O.weak y b →
    W.shade d (x+y) (a+b)
  shade_finish {d x a b k} :
    W.gate d → W.shade d x a → O.weak x b →
    a ≤ b → b ≤ a + (k : ℝ) • d → O.weak x a
  small {ε : ℝ} : 0 < ε → ∃ c, W.gate (bead O c) ∧ 0 < c ∧ c ≤ ε
  gap_gate {d c} : W.gate d → W.gate (bead O c) → W.gate (gap d c)
  gap_quiet {d c} :
    W.gate d → W.gate (bead O c) → W.quiet (gap d c) 0 (clip d c - d)
  rebate {d c x a} :
    W.gate d → W.gate (bead O c) →
    O.weak x a → O.weak x (a+d) → O.weak x (a + clip d c)
  rich_of_hot {x a} :
    O.hot x a → ∃ c, 0 < c ∧ W.gate (bead O c) ∧ W.rich (bead O c) x a
  polish {d x a u ε n} :
    W.gate d → W.rich d x a → 0 < u → 0 < ε → O.dim < n →
    Nonempty (W.Polish d x a u ε n)
  collect : W.Collects

structure Accepts (V : Workshop P) (R : P.Road O) : Prop extends R.Good where
  gate {d} : V.gate d → W.gate (R.pull d)
  quiet {d x a} : V.gate d → V.quiet d x a →
    W.quiet (R.pull d) (R.w x) (R.pull a)

lemma accepts_native (s : O.Sound) : W.Accepts W O.native where
  toGood := Road.native_good s
  gate := id
  quiet _ := id

lemma clip_nonneg {d : O.Fee} (hd : 0 ≤ d) {c} (hc : 0 ≤ c) :
    0 ≤ clip d c := fun _ => le_min (hd _) hc

lemma clip_le (d : O.Fee) (c) : clip d c ≤ d := fun _ => min_le_left _ _

lemma clip_small (d : O.Fee) (c) : clip d c ≤ bead O c := fun _ => min_le_right _ _

lemma gap_pos {d : O.Fee} {c s} : 0 < gap d c s ↔ d s < c := by
  change 0 < c - min (d s) c ↔ _
  simp

lemma clip_eq {d : O.Fee} {c s} (h : 0 < gap d c s) :
    clip d c s = d s := min_eq_left (gap_pos.mp h).le

/-- Root tiles packed last, for simpler typing. -/
def tile (R : P.Road O) (cap src) (H : ℝ) (lo : ℕ)
    {n} (z : Vtx n → σ → ℝ) (a : Vtx n → O.Fee)
    (axis : Fin n → Option P.Note) :
    Tile (R.yard cap src) n := ⟨H, lo, z, a, axis⟩

def Edge (R : P.Road O) (x y : σ → ℝ) (a b : O.Fee) :
    Option P.Note → Prop
 | none => x = y ∧ b ≤ a
 | some e => y = x + R.w e.x ∧ b - a = R.pull e.a

def Raise (src : WithTop ℝ) :
    Option P.Note → Option P.Note → Prop
 | none, none => True
 | some x, some y => P.Up src x y
 | _, _ => False

section
variable (R : P.Road O) (cap src : WithTop ℝ)
  (H : ℝ) (lo : ℕ) {n : ℕ}
  (z : Vtx n → σ → ℝ) (a : Vtx n → O.Fee)
  (axis : Fin n → Option P.Note)

structure Move (ε : ℝ) where
  b : Vtx n → O.Fee
  ax : Fin n → Option P.Note
  g : Fin n → O.Fee
  gate : ∀ j, W.gate (g j)
  cover : ∀ x, ∃ j, 0 < g j x
  raise : ∀ j, Raise src (axis j) (ax j)
  close : ∀ s, lo ≤ level s → a s ≤ b s ∧ b s ≤ addC (a s) ε
  weak : ∀ s, lo ≤ level s → O.weak (z s) (b s)
  along : ∀ s t j, Cube.Step s t j → lo ≤ level s →
    Edge R (z s) (z t) (b s) (b t) (ax j) ∧
    W.quiet (g j) (z t - z s) (b t - b s) ∧
    (ax j = none → ∀ x, 0 < g j x → b s x = b t x)

private lemma Edge.link {x y a b e} (h : Edge R x y a b e) :
    (R.yard cap src).Link x y a b e := by cases e <;> exact h

private lemma Raise.higher {e e' : Option P.Note} (h : Raise src e e') :
    (R.yard cap src).Higher e e' := by cases e <;> cases e' <;> exact h

lemma pairable (ready : W.Ready) (hH : 0 < H) (hn : 0 < n)
    (live : ∀ s, lo ≤ level s → O.Live (z s) (a s))
    (below : ∀ s, lo ≤ level s → O.Below cap (addC (a s) H))
    (edge : ∀ s t j, Cube.Step s t j → lo ≤ level s →
      Edge R (z s) (z t) (a s) (a t) (axis j))
    (move : ∀ ε : ℝ, 0 < ε → Nonempty (W.Move R src lo z a axis ε)) :
    (tile R cap src H lo z a axis).Pairable where
  width := hH
  axes := hn
  room s hs := (live s hs).room ready.toSound R src (below s hs)
  step h hs := (edge _ _ _ h hs).link R cap src
  perturb ε hε := by
    have cap_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s, lo ≤ level s →
        O.Below cap (addC (addC (a s) δ) H) := by
      refine eventually_all.mpr fun s => eventually_all.mpr fun hs => ?_
      obtain ⟨b, hb, hb'⟩ := (below s hs).slack
      apply mem_nhdsWithin_of_mem_nhds
      filter_upwards [ge_mem_nhds hb] with δ hδ
      rw [← addC_add, add_comm, addC_add]
      exact hb'.mono (addC_mono le_rfl hδ)
    obtain ⟨δ, ⟨hδ, hδε⟩, cap'⟩ := ((eventually_mem_nhdsWithin.and
      (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hε))).and cap_ev).exists
    obtain ⟨m⟩ := move δ hδ
    obtain ⟨F, r, hF, hc, ht, hmass, heq⟩ :=
      ready.collect z m.b lo m.g
        (fun s hs => ⟨(live s hs).wide, m.weak s hs⟩) m.gate m.cover
        (fun s t j h hs => (m.along s t j h hs).2.1)
    refine ⟨m.b, m.ax,
      ⟨hH, ?_, fun h hs => (m.along _ _ _ h hs).1.link R cap src⟩, ?_,
      fun j => (m.raise j).higher R cap src,
      F, r, ⟨fun j x => ⟨(hF j x).1, (hF j x).2.1⟩, hc, ht,
        fun s hs => (hmass s hs).le.trans (le_add_of_nonneg_right hε.le),
        fun h hs => (heq _ _ _ h hs).le.trans (le_add_of_nonneg_right hε.le),
        fun h hs hn x hne => (m.along _ _ _ h hs).2.2 hn x ((hF _ x).2.2 hne)⟩⟩
    · intro s hs
      obtain ⟨h, h'⟩ := m.close s hs
      have hl : O.Live (z s) (m.b s) := ⟨(live s hs).wide,
        (live s hs).valid.up (ready.mem (m.weak s hs)) h, m.weak s hs⟩
      exact hl.room ready.toSound R src ((cap' s hs).mono (addC_mono h' le_rfl))
    · intro s hs
      exact ⟨(m.close s hs).1, (m.close s hs).2.trans (addC_mono le_rfl hδε)⟩

end
end Workshop
end Orchard
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
