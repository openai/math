module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Perspective
public import OAI.NumberTheory.Langlands.Stock.Inert
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auction
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swivel
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Sounding
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Rally
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Buoyant
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Scud
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GalleryWash
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.EchoDuel
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Latch

/-!
# Transferring the Punch hypothesis: an eye criterion

For a ready strait, equipped with bare eyes for both sides (with
Perspective), the Punch hypothesis is equivalent to rectangular
credit on all the kernels for the pair of eyes.

The forward direction reuses `Punch.badge`. The reverse direction:
there are eyes at all the widths we need, hence also at the widths
of the pair of Pearls in the Punch test. Move from these eyes
to those Pearls by the same Skates (firm) mechanism, which preserves
the kernel and rectangular credit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}

open Tide Stereo Exchange.Borealis

set_option autoImplicit false

private lemma other_zero {F : Face} {x y i : ℕ} {v : Qty}
    (slot : F.slots = {y}) (ne : x ≠ y) (white : F.White v) :
    v (x,i) = 0 := by
  apply white.supports
  intro mem
  have m : x ∈ F.slots := Face.mem_slots.mpr ⟨i, mem⟩
  rw [slot, Finset.mem_singleton] at m
  exact ne m

private lemma both_wide {t : Twin} {σ : Strait t} (h : t.Good)
    {u v} (wx : t.fx.White u) (wy : t.fy.White v) (w : σ.Wide (u+v)) :
    σ.left.Wide u ∧ σ.right.Wide v := by
  obtain ⟨-,a,b⟩ := w
  rw [Pi.add_apply, other_zero h.right h.ne wy, add_zero] at a
  rw [Pi.add_apply, other_zero h.left h.ne.symm wx, zero_add] at b
  exact ⟨⟨wx,a⟩,⟨wy,b⟩⟩

variable [Serre.Available.{0}]

/-- Moving credit either way along a Swivel (e.g. between two eye pairs). -/
lemma credit_iff (e : Echo U f.W) (inert : f.W.Inert) {X X' Y Y' : f.A U}
    {α : IsoA (f.see U X) (f.see U X')} {β : IsoA (f.see U Y) (f.see U Y')}
    {b : Sb (X ⊗ₒ Y)} {b' : Sb (X' ⊗ₒ Y')}
    (k : Swivel e.d α β ((f.see U).sub b) ((f.see U).sub b'))
    {c} :
    stepBank U _ b c ↔ stepBank U _ b' c :=
  ⟨k.credit (echoLatch e inert) (echoDuel e), k.symm.credit (echoLatch e inert) (echoDuel e)⟩

variable [Db.Law] [Coast]
    {p : (f.years I).Buttons} {s : ℕ → ℕ} {t : Twin} {σ : Strait t}
    {Z : Type} [GeneralizedBooleanAlgebra Z] {r : Recipe U (f.lamp m) Z}
    {e : Spool f U} {c d : Seal.Mode}

theorem punch_iff_eye
    (x : Bare e t.fx m c σ.left.Wide)
    (y : Bare e t.fy m d σ.right.Wide)
    (px : Perspective x.focus) (py : Perspective y.focus)
    (re : Ready U p s t m)
    (inert : f.W.Inert)
    {fee} (good : r.Good (m.station U t.face) σ.Wide fee)
    (sw : Switching (m.station U t.face) t r σ.Wide) :
    Punch t U m r σ.Wide ↔
      ∀ (i : x.Eye) (j : y.Eye) (z : Z),
        stepBank U _ ((x.lens.shot i).kernel (y.lens.shot j) r z) 0 := by
  constructor
  · intro h i j z
    exact Badge.auction re (h.badge re e.toEcho inert good sw) x.lens y.lens i j
      i.ok.live j.ok.live (chamber re.good i.ok.sel j.ok.sel) z
  intro h u v w _ z k read
  obtain ⟨wu,wv⟩ := both_wide re.good u.wave.white v.wave.white w
  obtain ⟨i,ei,-⟩ := px.wide (show x.allows u.fare from ⟨wu.1,wu⟩)
  obtain ⟨j,ej,-⟩ := py.wide (show y.allows v.fare from ⟨wv.1,wv⟩)
  obtain ⟨a⟩ := scud re.l (x.focus.clicks re.l i i.ok.live)
    (show u.slate.Clicks _ _ from ei.symm ▸ u.clicks)
  obtain ⟨b⟩ := scud re.r (y.focus.clicks re.r j j.ok.live)
    (show v.slate.Clicks _ _ from ej.symm ▸ v.clicks)
  have high : σ.Wide (i.w+j.w) := by rw [ei, ej]; exact w
  have p : Swivel e.d a.arrow b.arrow
      ((f.see U).sub ((x.lens.shot i).kernel (y.lens.shot j) r z)) ((f.see U).sub k) := by
    erw [Soak.bare x.finder y.finder re (soaks e.toEcho inert good) i j
      i.ok.live j.ok.live high z, read, ← ei, ← ej]
    exact a.swivel b e.toEcho re sw high z
  exact (credit_iff e.toEcho inert p).mp (h i j z)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
