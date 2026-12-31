module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tramline.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Tramline.Boarding
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Facets
public import OAI.NumberTheory.Langlands.Stock.Inert

/-!
# Tramline: issuing grids

Use at any bare slot (`Bare`).

* It has availability of width and price instruments (`Ready`)
  provided the Age and inertia conditions hold. Can board on any ray
  that's permitted.
* `Ready.board`: board with specified `Line`, `Mesh`.
* `Ready.good`: the booth carries goodness credentials.
* `Ready.fits`: its band fits.
* Also receipts, width formulas, etc.

Availability by `Service`, closure in `Service.ServiceClosure`.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tramline
open DG Emission Supply PIT Pair Pair.Illum Exchange.Borealis

/-- Mesh and (complex) point for use with the width-price instrument. -/
structure Mesh (k : ℕ) where
  p : Plate k 0
  z : ℂ
  pos : 0 < z.im
  qualify : ∃ K b, Facets k K b ∧ p.budget = b p.top ∧ SharpGrid K 0 p.step p.top z

namespace Mesh

variable {k : ℕ}

/-- Given a choice of budgets, make any sharp mesh. -/
@[implicit_reducible]
def make {K b} (f : Facets k K b) {s n z} (h : SharpGrid K 0 s n z) :
    Mesh k where
  p := ⟨s, h.step, n, f.sizes h, b n⟩
  z := z
  pos := lt_of_lt_of_le (mul_pos f.pos (Rat.cast_pos.mpr h.step)) h.high
  qualify := ⟨K, b, f, rfl, h⟩

/-- Extra sharpness condition e.g. when using G's positive-grid price estimates. -/
abbrev Sharp (m : Mesh k) (K : ℝ) := SharpGrid K 0 m.p.step m.p.top m.z

end Mesh

section

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode} {wide : Qty → Prop}
variable (x : Bare e F m c wide)

/-- Width data permitted. -/
structure Permit (r : Ray F) (A q : ℚ) : Prop where
  valid : r.Valid x.O.venue.P
  pos : 0 < A
  left : x.allows (F.extend (r.width A q))

variable {x} in
lemma Permit.white {r : Ray F} {A q} (h : Permit x r A q) :
    F.White (A • F.extend r.v) := by
  have w := h.valid.white
  exact ⟨(by rw [← map_smul]; exact F.supports_extend _),
    fun i => mul_nonneg h.pos.le (w.nonneg i),
    fun i hi => let ⟨_, k⟩ := w.positive i hi; ⟨_, mul_pos h.pos k⟩⟩

/-- Pencil for given widths. -/
abbrev Line (r : Ray F) (A q : ℚ) (k : ℕ) :=
  Track x.O k (F.extend (r.width A q)) 0 (A • F.extend r.v) 0

/-- Available price instruments. -/
structure Ready (d : ℕ) : Prop extends Window x.focus d where
  canvas : CanvasLaw
  studio : x.O.fol.studio.Valid (Lab.orthant F) d

namespace Ready

variable {x} {d} (b : Ready x d)
variable {r : Ray F} {A q : ℚ} (h : Permit x r A q)
include b h

lemma nonempty : Nonempty (Line x r A q d) :=
  (b.tickets h.valid x.isOpen h.pos h.left).1

variable {k : ℕ} (t : Line x r A q k) (u : Mesh k)

lemma safe : t.Safe x.scope :=
  ((b.tickets h.valid x.isOpen h.pos h.left).2 t).1

/-- The chosen Boarding. -/
abbrev board : Boarding x k :=
  ⟨t.toBeamlet, u.p, (b.safe h t).on u.p, u.z, r.price A q u.z⟩

local notation "g" => b.board h t u

theorem width (i : (g).p.Point) :
    ((g).tile i).w = F.extend (r.width A (q + u.p.grade i)) :=
  ((b.tickets h.valid x.isOpen h.pos h.left).2 t).2.1 _

theorem receipt : Receipt x.focus (g).t (g).z (g).fee :=
  ((b.tickets h.valid x.isOpen h.pos h.left).2 t).2.2 _ u.pos

theorem fits : (g).band.Fits (g).p.budget (g).price := by
  have := b.canvas
  obtain ⟨_, _, fac, budget, sharp⟩ := u.qualify
  exact fac.fits b.perspective (g).t x.lens (g).safe budget sharp (b.receipt h t u).display

theorem good : (g).booth.Good :=
  x.setup.good (b.fits h t u)

end Ready
end

/-- Availability law. -/
structure Service : Prop where
  facets (k : ℕ) : ∃ K b, Facets k K b
  ready {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
      {e : Spool f U} {F m c wide} (x : Bare e F m c wide)
      {p s d} (age : (f.years I).Age U p s d F m) (inert : f.W.Inert) : Ready x (F.light s)

private lemma mesh_exists (K : ℝ) :
    ∃ s n z, SharpGrid K 0 s n z := by
  obtain ⟨n, hn⟩ := exists_nat_gt (K*K + K*K)
  refine ⟨1, n, ⟨-(K*K), K⟩, one_pos, ?_, ?_, ?_⟩
  · simp
  · push_cast
    linarith
  · simp

lemma of_sharp {K K' : ℝ} {s n z} (h : SharpGrid K 0 s n z)
    (pos : 0 < K) (le : K' ≤ K) :
    SharpGrid K' 0 s n z :=
  have ps : (0 : ℝ) ≤ s := by exact_mod_cast h.step.le
  have hz := (mul_nonneg pos.le ps).trans h.high
  have b := mul_le_mul_of_nonneg_right le hz
  ⟨h.step, b.trans h.left, b.trans h.right,
    (mul_le_mul_of_nonneg_right le ps).trans h.high⟩

theorem Service.mesh (f : Service) (k : ℕ) (L : ℝ) : ∃ u : Mesh k, u.Sharp L := by
  obtain ⟨K, _, fac⟩ := f.facets k
  have p : 0 < max K L := fac.pos.trans_le (le_max_left ..)
  obtain ⟨_, _, _, h⟩ := mesh_exists (max K L)
  exact ⟨Mesh.make fac (of_sharp h p (le_max_left ..)), of_sharp h p (le_max_right ..)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Tramline
