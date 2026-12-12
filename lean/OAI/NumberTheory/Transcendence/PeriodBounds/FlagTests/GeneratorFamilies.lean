module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Width
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.CostRounding
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.FiniteStates

/-!
# Representing templates by families of generators

Basic layer: tiles; tracks (series of tiles), with strict resource bounds;
the canonical representatives of intervals. These include
reversed intervals, using a rational three-tap form
(Fourier-transformed in all legs).

We reuse and adapt in particular Schanuel.GHZ.FiniteStates,
GHZ.Stage, Pairing.LayoutFamily.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit
open GHZ (Tile)
open Matrix
open Filter Topology

variable {ι : Type}

section finite

variable {X : Type} [Fintype X] [Nonempty X]

open Classical in
/-- A three-tap tile. Here b ≤ t are the physical locations; row x has
entry 1/d along the plane where the three labels sum to x. -/
@[implicit_reducible]
def triple (a : AddCommGroup X) (b t : ℝ) : Tile X where
  gen := {
    portLayout := (PortLayout.atom b X).prod ((PortLayout.atom t X).prod (PortLayout.atom t X))
    mat := of fun (x : X) (p : X × X × X) =>
      if x = p.1 + (p.2.1 + p.2.2) then (Fintype.card X : ℂ)⁻¹ else 0
    surj := by
      refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
        ⟨of (fun (p : X × X × X) (y : X) => if p = (y,0,0) then Fintype.card X else (0:ℂ)), ?_⟩
      ext x y
      simp [Matrix.mul_apply, one_apply]
      erw [Finset.sum_eq_single (y, (0 : X), (0 : X))]
      · simp
      · intro b _ hb; simp [hb]
      · simp
  }
  pay := -((t - b) / 2 * Real.log (Fintype.card X))

lemma triple_mat [DecidableEq X] (a : AddCommGroup X) (b t : ℝ) (x y z w : X) :
    (triple a b t).gen.mat x (y,z,w) =
      if x = y + (z+w) then (Fintype.card X : ℂ)⁻¹ else 0 := by
  simp [triple]

/-- Canonical signed tile for any bottom and top coordinates.
(Physical units.) -/
def pane (a : AddCommGroup X) (b t : ℝ) : Tile X :=
  if b ≤ t then Tile.curtain X b t else triple a t b

lemma pane_of_le (a : AddCommGroup X) {b t : ℝ} (h : b ≤ t) :
    pane a b t = Tile.curtain X b t := ite_eq_left h

lemma pane_of_gt (a : AddCommGroup X) {b t : ℝ} (h : t < b) :
    pane a b t = triple a t b := ite_eq_right h.not_ge

variable (X)

lemma field_curtain (R : Subfield ℂ) (b t : ℝ) :
    InMat R (Tile.curtain X b t).gen.mat := by
  classical
  intro x p
  rw [Tile.curtain_mat]
  split <;> simp

lemma field_triple (R : Subfield ℂ) (a : AddCommGroup X) (b t : ℝ) :
    InMat R (triple a b t).gen.mat := by
  classical
  rintro x ⟨y,z,w⟩
  rw [triple_mat]
  split
  · exact inv_mem (natCast_mem ..)
  · exact zero_mem _

lemma field_pane (R : Subfield ℂ) (a : AddCommGroup X) (b t : ℝ) :
    InMat R (pane a b t).gen.mat := by
  rcases le_or_gt b t with h|h
  · rw [pane_of_le _ h]; apply field_curtain
  · rw [pane_of_gt _ h]; apply field_triple

lemma rad_curtain (b t : ℝ) :
    (Tile.curtain X b t).rad ≤ max |b| |t| :=
  (PortLayout.rad_prod_le ..).trans (max_le_max (PortLayout.rad_atom_le ..) (PortLayout.rad_atom_le ..))

lemma card_sites_curtain (b t : ℝ) :
    (Tile.curtain X b t).gen.portLayout.sites.card ≤ 4 :=
  (PortLayout.card_sites_prodAB ..).trans (Nat.add_le_add (atom_sites_card ..) (atom_sites_card ..))

lemma rad_triple (a : AddCommGroup X) (b t : ℝ) :
    (triple a b t).rad ≤ max |b| |t| :=
  (PortLayout.rad_prod_le ..).trans (max_le_max (PortLayout.rad_atom_le ..)
    ((PortLayout.rad_prod_le ..).trans (max_le (PortLayout.rad_atom_le ..) (PortLayout.rad_atom_le ..))))

lemma card_sites_triple (a : AddCommGroup X) (b t : ℝ) :
    (triple a b t).gen.portLayout.sites.card ≤ 6 :=
  (PortLayout.card_sites_prodAB ..).trans (Nat.add_le_add (atom_sites_card ..)
    ((PortLayout.card_sites_prodAB ..).trans (Nat.add_le_add (atom_sites_card ..) (atom_sites_card ..))))

lemma rad_pane (a : AddCommGroup X) (b t : ℝ) :
    (pane a b t).rad ≤ max |b| |t| := by
  rw [pane]
  split
  · apply rad_curtain
  · rw [max_comm]; apply rad_triple

lemma card_sites_pane (a : AddCommGroup X) (b t : ℝ) :
    (pane a b t).gen.portLayout.sites.card ≤ 6 := by
  rw [pane]
  split
  · exact (card_sites_curtain ..).trans (by decide)
  · apply card_sites_triple

end finite

variable {m : ValuedScale ι}

/-- Family of tiles with bounds for use in cloud lattices. -/
structure Track (X : Safe m) where
  tile : ∀ i, Tile (X i)
  rad : Cap m.U (fun i => (tile i).rad / m.step i)
  sites : Cap m.U (fun i => (tile i).gen.portLayout.sites.card)
  field : ∀ i, InMat m.K (tile i).gen.mat

namespace Track
variable {X Y : Safe m}

@[ext] lemma ext {x y : Track X} (h : ∀ i, x.tile i = y.tile i) : x = y := by
  cases x; cases y; cases funext h; rfl

lemma rad_eps (x : Track X) : Cap m.U (fun i => (x.tile i).rad / m.eps i) :=
  x.rad.of_le fun i => div_le_div_of_nonneg_left (PortLayout.rad_nonneg _) (m.step_pos i) (m.step_le i)

@[implicit_reducible] def prod (x : Track X) (y : Track Y) : Track (X ◇ Y) where
  tile i := (x.tile i).prod (y.tile i)
  rad := (Cap.bothMax x.rad y.rad).of_le fun i => by
    rw [max_div_div_right (m.step_pos i).le]
    exact div_le_div_of_nonneg_right (PortLayout.rad_prod_le ..) (m.step_pos i).le
  sites := by
    obtain ⟨a,ha⟩ := x.sites
    obtain ⟨b,hb⟩ := y.sites
    refine ⟨a+b, ?_⟩
    filter_upwards [ha,hb] with i h k
    exact (PortLayout.card_sites_prodAB ..).trans (Nat.add_le_add h k)
  field i := (x.field i).kron (y.field i)

@[implicit_reducible] def relabel (x : Track X) (e : ∀ i, X i ≃ Y i) : Track Y where
  tile i := (x.tile i).rows (e i).symm
  rad := x.rad
  sites := x.sites
  field i := (x.field i).submatrix _ _

@[implicit_reducible] def shift (x : Track X) (s : ι → ℝ) : Track X where
  tile i := (x.tile i).shift (s i)
  rad := x.rad
  sites := x.sites
  field := x.field

variable (X)

lemma abs_shift_step (m : ValuedScale ι) (i) (a : ℝ) : |a*m.step i| / m.step i = |a| := by
  rw [abs_mul, abs_of_pos (m.step_pos i), mul_div_cancel_right₀ _ (m.step_pos i).ne']

@[implicit_reducible] def wire (b : ι → ℝ) (hb : Cap m.U (fun i => |b i|)) :
    Track X where
  tile i := Tile.wire (X i) (b i * m.step i)
  rad := hb.of_le fun i => le_of_le_of_eq
    (div_le_div_of_nonneg_right (PortLayout.rad_atom_le ..) (m.step_pos i).le) (abs_shift_step ..)
  sites := (Cap.const 2).of_le fun _ => atom_sites_card ..
  field i := by
    change InMat _ (Gen.wire _ _).mat
    rw [Gen.wire_mat]
    exact InMat.one

@[implicit_reducible] def curtain (b t : ι → ℝ)
    (hb : Cap m.U (fun i => |b i|)) (ht : Cap m.U (fun i => |t i|)) : Track X where
  tile i := Tile.curtain (X i) (b i * m.step i) (t i * m.step i)
  rad := (Cap.bothMax hb ht).of_le fun i => by
    apply le_trans (div_le_div_of_nonneg_right (rad_curtain ..) (m.step_pos i).le)
    rw [← max_div_div_right (m.step_pos i).le, abs_shift_step, abs_shift_step]
  sites := (Cap.const 4).of_le fun _ => card_sites_curtain ..
  field i := field_curtain _ _ _ _

@[implicit_reducible] def signed (a : ∀ i, AddCommGroup (X i)) (b t : ι → ℝ)
    (hb : Cap m.U (fun i => |b i|)) (ht : Cap m.U (fun i => |t i|)) : Track X where
  tile i := pane (a i) (b i * m.step i) (t i * m.step i)
  rad := (Cap.bothMax hb ht).of_le fun i => by
    apply le_trans (div_le_div_of_nonneg_right (rad_pane ..) (m.step_pos i).le)
    rw [← max_div_div_right (m.step_pos i).le, abs_shift_step, abs_shift_step]
  sites := (Cap.const 6).of_le fun _ => card_sites_pane ..
  field i := field_pane _ _ _ _ _

abbrev wireAt (b : ℝ) : Track X :=
  wire X (fun _ => b) (.const _)

abbrev curtainAt (b t : ℝ) : Track X :=
  curtain X (fun _ => b) (fun _ => t) (.const _) (.const _)

abbrev signedAt (a : ∀ i, AddCommGroup (X i)) (b t : ℝ) : Track X :=
  signed X a (fun _ => b) (fun _ => t) (.const _) (.const _)

lemma signed_eq_curtain (a : ∀ i, AddCommGroup (X i)) {b t : ι → ℝ} (h : b ≤ t) (hb ht) :
    signed X a b t hb ht = curtain X b t hb ht :=
  ext fun i => pane_of_le (a i) (mul_le_mul_of_nonneg_right (h i) (m.step_pos i).le)

end Track

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
