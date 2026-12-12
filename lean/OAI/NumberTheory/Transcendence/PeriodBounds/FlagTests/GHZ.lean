module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.GeneratorFamilies
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.AmbientSpaces

/-!
# The canonical GHZ and signed templates

Load tiles with scores, obtaining points of the cloud lattice. Choose
fallbacks in the strict small completion; the template theorem must
show that they really have the prescribed values.

Uses and adapts particularly Conjecture.Template.Stage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit
open GHZ (Tile)
open Matrix

namespace FlagTests

/-- Load a tile, paying at rate `t`. -/
@[implicit_reducible] def load {X : Type} (f : ValuationType) (t : ℝ) (p : Tile X) : Gen X where
  portLayout := p.gen.portLayout
  mat := f.blot (p.pay / t) • p.gen.mat
  surj v := by
    obtain ⟨u,hu⟩ := p.gen.surj ((f.blot (p.pay / t))⁻¹ • v)
    exact ⟨u, by rw [smul_mulVec, hu, smul_inv_smul₀ (f.blot_ne _)]⟩

lemma load_zero {X : Type} (f : ValuationType) (t : ℝ) (g : Gen X) : load f t ⟨g,0⟩ = g := by
  cases g
  simp [load]

namespace Track

variable {ι : Type} {m : ValuedScale ι} {X : Safe m}

@[implicit_reducible] def briq (x : Track X) : BoundedGenerator m X.bulk X where
  gen i := load m.fire (m.t i) (x.tile i)
  dim := cap_dim _ _
  rad := x.rad_eps
  sites := x.sites
  field i := InMat.csmul (m.fire.blot_mem _) (x.field i)

variable (X)

lemma wire_cap (m : ValuedScale ι) {b : ι → ℝ} (hb : Cap m.U (fun i => |b i|)) :
    Cap m.U (fun i => |b i * m.step i| / m.eps i) :=
  hb.of_le fun i => le_of_le_of_eq
    (div_le_div_of_nonneg_left (abs_nonneg _) (m.step_pos i) (m.step_le i))
    (abs_shift_step m i _)

lemma briq_wire (b : ι → ℝ) (hb) :
    (wire X b hb).briq = BoundedGenerator.wire m X _ (wire_cap m hb) :=
  BoundedGenerator.ext fun _ => load_zero ..

lemma gen_curtain (b t : ι → ℝ) (hb ht i) :
    (curtain X b t hb ht).briq.gen i = load m.fire (m.t i)
      (Tile.curtain (X i) (b i * m.step i) (t i * m.step i)) := rfl

lemma mat_curtain (b t : ι → ℝ) (hb ht i) (x : X i) (p : X i × X i) :
    ((curtain X b t hb ht).briq.gen i).mat x p =
      if p = (x,x) then
        m.fire.blot (-((t i * m.step i - b i * m.step i) / 2 *
          Real.log (X.dim i)) / m.t i)
      else 0 := by
  change _ * (Tile.curtain _ _ _).gen.mat _ _ = _
  rw [Tile.curtain_mat]
  split
  · rw [mul_one]
    rfl
  · rw [mul_zero]

variable (C : PriceSystem ι) {X : Safe C.mood}

def lat (x : Track X) : Ground C X :=
  x.briq.scroll.lat C

lemma strict (x : Track X) : (x.lat C).Strict := x.briq.scroll.strict C

lemma lat_wire (b : ι → ℝ) (hb) :
    (wire X b hb).lat C = (Scroll.wire C.mood X _ (wire_cap C.mood hb)).lat C := by
  rw [lat, briq_wire]
  rfl

lemma lat_wire_zero : (wireAt X 0).lat C = zeroPt C X := by
  rw [wireAt, lat_wire]
  unfold zeroPt Scroll.origin
  simp only [zero_mul]

variable [Hot]

open Classical in
def realize (x : Track X) : Hall C X :=
  if h : ∃ y : Hall C X, y.val = x.lat C then h.choose else hallO C X

lemma realize_eq (x : Track X) {y : Hall C X} (h : x.lat C = y.val) : x.realize C = y := by
  have k : ∃ z : Hall C X, z.val = x.lat C := ⟨y,h.symm⟩
  rw [realize, dite_eq_left k]
  exact Zone.ext (k.choose_spec.trans h)

end Track
end FlagTests

namespace PriceSystem

open FlagTests
variable [Hot] {ι : Type} (C : PriceSystem ι) (X : Safe C.mood)

open Classical in
/-- The normalized GHZ (b ≤ t); on a reversed interval simply
truncate to [b,b]. -/
def ghz (b t : ℝ) : Hall C X :=
  if X.Warm then (Track.curtainAt X b (max b t)).realize C else hallO C X

open Classical in
/-- Signed flag, for any additive structure on the labels. -/
def flag (a : ∀ i, AddCommGroup (X i)) (b t : ℝ) : Hall C X :=
  if X.Warm then (Track.signedAt X a b t).realize C else hallO C X

@[simp] lemma ghz_max (b t : ℝ) : C.ghz X b (max b t) = C.ghz X b t := by
  simp [ghz]

lemma ghz_of_ge {b t : ℝ} (h : t ≤ b) : C.ghz X b t = C.ghz X b b := by
  rw [← ghz_max, max_eq_left h]

lemma flag_of_le (a : ∀ i, AddCommGroup (X i)) {b t : ℝ} (h : b ≤ t) :
    C.flag X a b t = C.ghz X b t := by
  rw [flag, ghz, max_eq_right h, Track.signedAt, Track.signed_eq_curtain _ _ (fun _ => h)]

@[simp] lemma flag_diag (a : ∀ i, AddCommGroup (X i)) (b : ℝ) :
    C.flag X a b b = C.ghz X b b := C.flag_of_le X a le_rfl

end PriceSystem
end OAI.NumberTheory.Transcendence.PeriodBounds
