module

public import OAI.NumberTheory.Langlands.QLinear.QLinear
public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.Stored.Active

/-!
# Bench: raw wires and observations

Common core coefficient setting at **one raw component** of a supply. A
bench has passive wires, rank, and an active premonoidal system of matrices
between wires, with storage. These are integral arrows; they may be evaluated
in various abelian categories (`Eye`), with length observations.

* `Bench`: passive category `N`, active `J`, storage with handles,
  active isomorphism by rank.
* `B.Eye H`: realization in a heart `H` with its faithful length.
  We allow scaling, so that e.g. one trait can simultaneously accept
  observations from multiple windows regardless of the normalization
  chosen on the trait.
* `Eye.Rich`: lift and generation properties at the observation.
* Partial criteria concerning passivity (`Bench.Maximal` etc.).

Examples envisioned: rank systems with battery-wire amplification
(eye just observing rank), and through systems (eyes evaluating at
various widths).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

/-- Raw coefficient bench, with integral matrices as the available arrows. -/
structure Bench where
  /-- Passive category -/
  N : Ac.{0}
  /-- Integral category -/
  J : Ac.{0}
  [tensor : Tensor N]
  [qLinearN : QLinear N]
  [qLinearJ : QLinear J]
  F : AF N J
  A : Active F
  S : Store.{0}
  s : Stored S A
  rank : N → ℝ
  rank_nonneg (X : N) : 0 ≤ rank X
  rank_bip (X Y : N) : rank (bip X Y) = rank X + rank Y
  rank_unit : rank (tUnit N) = 1
  rank_tensor (X Y : N) : rank (X ⊗ₒ Y) = rank X * rank Y
  iso_iff (X Y : N) : Nonempty (IsoA (F X) (F Y)) ↔ rank X = rank Y
  has_rank (r : ℝ) (hr : 0 ≤ r) : ∃ X, rank X = r
  handles (t : S.Region) (ht : S.Tiny t) :
    ∃ E : N, rank E = 1 ∧ ∃ f : Mor (F E) (F E), s.IsHandle t f

attribute [instance] Bench.tensor Bench.qLinearN Bench.qLinearJ
attribute [simp] Bench.rank_bip Bench.rank_unit Bench.rank_tensor

/-- A measured abelian category for coefficients. -/
structure Heart where
  C : Ac.{0}
  [abel : Abel C]
  [measured : Measured C]
  [qLinear : QLinear C]

attribute [instance] Heart.abel Heart.measured Heart.qLinear

namespace Bench

variable (B : Bench)

/-- Integral arrows. -/
abbrev Arr (X Y : B.N) := Mor (B.F X) (B.F Y)

theorem rank_eq {X Y : B.N} (e : IsoA (B.F X) (B.F Y)) : B.rank X = B.rank Y :=
  (B.iso_iff ..).mp ⟨e⟩

theorem iso {X Y : B.N} (h : B.rank X = B.rank Y) : Nonempty (IsoA (B.F X) (B.F Y)) :=
  (B.iso_iff ..).mpr h

theorem iso_bank {X Y : B.N} {t : B.S.Region} (ht : B.S.Bank t) (h : B.rank X = B.rank Y) :
    ∃ e : IsoA (B.F X) (B.F Y), B.s.Supports t e.hom := by
  obtain ⟨e⟩ := B.iso h
  exact B.s.exists_iso ht e

/-- Every support-free integral arrow comes from the passive category. -/
def Maximal : Prop :=
  ∀ ⦃X Y : B.N⦄ (f : B.Arr X Y), B.s.Supports ⊥ f → ∃ g, B.F.map g = f

/-- Length observation on a bench. For convenience there is a full active
operation with storage also at the value level; in the rich case forced by
compatibility. -/
structure Eye (H : Heart) where
  view : AF B.J H.C
  active : Active (B.F.seq view)
  store : Stored B.S active
  scale : ℝ
  scale_pos : 0 < scale
  view_wr {X Y : B.N} (f : B.Arr X Y) (Z : B.N) :
    view.map (B.A.wr f Z) = active.wr (view.map f) Z
  view_move (m : B.S.Move) {X Y : B.N} (f : B.Arr X Y) :
    view.map (B.s.move m f) = store.move m (view.map f)
  len_view (X : B.N) : len H.C (view (B.F X)) = scale * B.rank X
  rk_wr {X Y : B.N} (f : Mor ((B.F.seq view) X) ((B.F.seq view) Y)) (Z : B.N) :
    (len H.C).rk (active.wr f Z) = (len H.C).rk f * B.rank Z

namespace Eye

variable {B} {H : Heart} (e : B.Eye H)

/-- Evaluation on wires. -/
abbrev eval : AF B.N H.C := B.F.seq e.view

/-- Evaluation on integral arrows. -/
def map {X Y : B.N} (f : B.Arr X Y) : Mor (e.eval X) (e.eval Y) := e.view.map f

/-- Richness at an observation. Arrows lift, and we can hit subobjects
with a column of prescribed source, as tested against a further map
(also dually). Typical instances use projective generation in a fixed
window; note the property refers only to the wiring, not all objects of
the heart. -/
structure Rich : Prop where
  onto {X Y : B.N} (f : Mor (e.eval X) (e.eval Y)) :
    ∃ g : B.Arr X Y, e.map g = f
  columns {X Y : B.N} (S : Sb (e.eval X)) (f : Mor S.obj (e.eval Y)) :
    ∃ g : Mor (e.eval Y) S.obj, (g ≫ₐ f).range = f.range
  rows {X Y : B.N} (S : Sb (e.eval X)) (f : Mor (e.eval Y) S.quot) :
    ∃ g : Mor S.quot (e.eval Y), (f ≫ₐ g).ker = f.ker

variable {X Y Z : B.N}

/-- Normalized length of the image. -/
def cost (f : B.Arr X Y) : ℝ :=
  (len H.C).rk (e.map f) / e.scale

theorem len_eval (X : B.N) : len H.C (e.eval X) = e.scale * B.rank X := e.len_view X

@[simp] theorem map_passive (f : Mor X Y) : e.map (B.F.map f) = e.eval.map f := rfl
@[simp] theorem map_aid (X : B.N) : e.map (aid (B.F X)) = aid (e.eval X) :=
  e.view.map_aid _
@[simp] theorem map_zero (X Y : B.N) : e.map (0 : B.Arr X Y) = 0 := e.view.map_zero _ _
@[simp] theorem map_seq (f : B.Arr X Y) (g : B.Arr Y Z) :
    e.map (f ≫ₐ g) = e.map f ≫ₐ e.map g := e.view.map_seq ..
@[simp] theorem map_add (f g : B.Arr X Y) : e.map (f + g) = e.map f + e.map g :=
  e.view.map_add ..
@[simp] theorem map_neg (f : B.Arr X Y) : e.map (-f) = -e.map f :=
  e.view.map_neg ..
@[simp] theorem map_sub (f g : B.Arr X Y) : e.map (f - g) = e.map f - e.map g :=
  e.view.map_sub ..

@[simp] theorem map_move (m : B.S.Move) (f : B.Arr X Y) :
    e.map (B.s.move m f) = e.store.move m (e.map f) := e.view_move ..

theorem supports_map {t : B.S.Region} {f : B.Arr X Y} (hf : B.s.Supports t f) :
    e.store.Supports t (e.map f) := by
  intro m n h
  rw [← map_move, ← map_move, hf h]

@[simp] theorem map_wr (f : B.Arr X Y) (Z : B.N) :
    e.map (B.A.wr f Z) = e.active.wr (e.map f) Z := e.view_wr ..

@[simp] theorem map_wl (X : B.N) (g : B.Arr Y Z) :
    e.map (B.A.wl X g) = e.active.wl X (e.map g) := by
  simp only [Active.wl, map_seq, map_passive, map_wr]

end Eye
end Bench
end OAI.NumberTheory.Langlands.LatticeModifications
