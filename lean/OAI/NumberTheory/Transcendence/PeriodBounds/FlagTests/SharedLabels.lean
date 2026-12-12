module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.GeneratorFamilies
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ResourceBounds
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost

/-!
# Shared labels with arbitrary taps

`Taps a b` is a finite family of tap positions with min a
and max b (allowing repetitions); `tile` the corresponding copy
tensor with the external label and the normalization payment.
`Track.shared` takes the positions in units of step.

Cf. also Conjecture.Template.Tile for two-tap form, Conjecture.Cloud.Core
for modems with tags/shared sites, and OAI.NumberTheory.Transcendence.PeriodRelations.Score.Paint for
the copy tiles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation Tensor Matrix
open GHZ (Tile)

structure Taps (a b : ℝ) where
  J : Type
  [finite : Fintype J]
  site : J → ℝ
  le_site (j) : a ≤ site j
  site_le (j) : site j ≤ b
  has_a : ∃ j, site j = a
  has_b : ∃ j, site j = b

namespace Taps
attribute [instance] Taps.finite

variable {a b : ℝ} (p : Taps a b)

instance : Nonempty p.J := ⟨p.has_a.choose⟩

def size : ℕ := Fintype.card p.J

include p in
lemma le : a ≤ b := p.has_a.choose_spec.symm.trans_le (p.site_le _)

def palette : Finset ℝ := Finset.univ.image p.site

lemma card_palette : p.palette.card ≤ p.size :=
  Finset.card_image_le.trans_eq Finset.card_univ

lemma mem_palette (x : ℝ) : x ∈ p.palette ↔ ∃ j, p.site j = x := by simp [palette]

@[simp] lemma a_mem_palette : a ∈ p.palette := (p.mem_palette a).2 p.has_a
@[simp] lemma b_mem_palette : b ∈ p.palette := (p.mem_palette b).2 p.has_b

lemma palette_nonempty : p.palette.Nonempty := ⟨_,p.a_mem_palette⟩

lemma bounds {x : ℝ} (h : x ∈ p.palette) : a ≤ x ∧ x ≤ b := by
  obtain ⟨j,rfl⟩ := (p.mem_palette _).1 h
  exact ⟨p.le_site j, p.site_le j⟩

@[implicit_reducible] def ofSet (s : Finset ℝ) (ha : a ∈ s) (hb : b ∈ s)
    (h : ∀ x ∈ s, a ≤ x ∧ x ≤ b) : Taps a b where
  J := s
  site := Subtype.val
  le_site j := (h _ j.2).1
  site_le j := (h _ j.2).2
  has_a := ⟨⟨_,ha⟩,rfl⟩
  has_b := ⟨⟨_,hb⟩,rfl⟩

lemma palette_ofSet (s : Finset ℝ) (ha : a ∈ s) (hb : b ∈ s) (h) :
    (ofSet s ha hb h).palette = s := by
  ext x
  simp [mem_palette, ofSet]

/-- DigitWindows all sites in the indicated palette fitting within bounds
(and include both endpoints in any case). -/
@[implicit_reducible] def rich (s : Finset ℝ) (h : a ≤ b) : Taps a b :=
  ofSet ((insert a (insert b s)).filter fun x => a ≤ x ∧ x ≤ b)
    (by simp [h]) (by simp [h]) (fun _ hx => (Finset.mem_filter.mp hx).2)

lemma rich_mem {s : Finset ℝ} (h : a ≤ b) {x} (hx : x ∈ s) (hx₁ : a ≤ x) (hx₂ : x ≤ b) :
    x ∈ (rich s h).palette := by simp [rich, palette_ofSet, hx, hx₁, hx₂]

lemma rich_subset {s : Finset ℝ} (ha : a ∈ s) (hb : b ∈ s) (h : a ≤ b) :
    (rich s h).palette ⊆ s := by
  rw [rich, palette_ofSet, Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
  exact Finset.filter_subset ..

lemma rich_size (s : Finset ℝ) (h : a ≤ b) : (rich s h).size ≤ s.card + 2 := by
  unfold rich size
  simp only [ofSet, Fintype.card_coe]
  exact (Finset.card_filter_le ..).trans ((Finset.card_insert_le ..).trans
    (Nat.add_le_add_right (Finset.card_insert_le ..) 1))

@[implicit_reducible] def scale (r : ℝ) (hr : 0 ≤ r) : Taps (a*r) (b*r) where
  J := p.J
  site j := p.site j * r
  le_site j := mul_le_mul_of_nonneg_right (p.le_site j) hr
  site_le j := mul_le_mul_of_nonneg_right (p.site_le j) hr
  has_a := ⟨_, congrArg (· * r) p.has_a.choose_spec⟩
  has_b := ⟨_, congrArg (· * r) p.has_b.choose_spec⟩

variable (X : Type) [Fintype X] [Nonempty X]

open scoped Classical

@[implicit_reducible] def portLayout : PortLayout where
  port := p.J → X
  net := .shared p.site X

@[implicit_reducible] def tile : Tile X where
  gen := {
    portLayout := p.portLayout X
    mat := probe (fun x _ => x)
    surj v := ⟨fun z => v (z p.has_a.choose), by rw [probe_mulVec]; rfl⟩
  }
  pay := -((b-a)/2 * Real.log (Fintype.card X))

lemma mat_tile (x : X) (z : p.J → X) :
    (p.tile X).gen.mat x z = if (fun _ => x) = z then 1 else 0 :=
  probe_apply (Y := p.J → X) ..

lemma field (R : Subfield ℂ) : InMat R (p.tile X).gen.mat := by
  intro x z
  rw [mat_tile]
  split
  · exact R.one_mem
  · exact R.zero_mem

lemma supp_modem : (p.portLayout X).net.supp ⊆ p.palette := by
  intro y hy
  obtain ⟨j,h⟩ := Set.mem_iUnion.mp (Layout.supp_pi _ hy)
  exact (p.mem_palette _).mpr ⟨j,(show y = p.site j from Layout.supp_atom _ _ h).symm⟩

lemma sites_modem : (p.portLayout X).sites ⊆ insert 0 p.palette := by
  intro y hy
  rcases (PortLayout.mem_sites ..).mp hy with rfl | h
  · exact Finset.mem_insert_self ..
  · exact Finset.mem_insert_of_mem (p.supp_modem X h)

lemma rad_modem : (p.portLayout X).rad ≤ max |a| |b| := by
  rw [PortLayout.rad_le_iff]
  intro y hy
  rcases Finset.mem_insert.mp (p.sites_modem X hy) with rfl | h
  · exact (abs_zero.trans_le (le_max_of_le_left (abs_nonneg _)))
  · rw [abs_le, neg_le]
    exact ⟨le_max_of_le_left ((neg_le_neg (p.bounds h).1).trans (neg_le_abs _)),
      le_max_of_le_right ((p.bounds h).2.trans (le_abs_self _))⟩

lemma card_sites_modem : (p.portLayout X).sites.card ≤ p.size + 1 :=
  (Finset.card_le_card (p.sites_modem X)).trans
    ((Finset.card_insert_le ..).trans (Nat.add_le_add_right p.card_palette 1))

end Taps

namespace Track
variable {ι : Type} {m : ValuedScale ι} (X : Safe m)

/-- Shared label with a bounded number of taps, allowing repetitions;
temperatures in units of step. -/
@[implicit_reducible] def shared {a b : ι → ℝ} (p : ∀ i, Taps (a i) (b i))
    (ha : Cap m.U (fun i => |a i|))
    (hb : Cap m.U (fun i => |b i|))
    (hp : Cap m.U (fun i => (p i).size)) : Track X where
  tile i := ((p i).scale _ (m.step_pos i).le).tile (X i)
  rad := (ha.max hb).of_le fun i => by
    apply le_trans (div_le_div_of_nonneg_right (Taps.rad_modem ..) (m.step_pos i).le)
    rw [← max_div_div_right (m.step_pos i).le, abs_shift_step, abs_shift_step]
  sites := (hp.add (.const 1)).of_le fun _ => Taps.card_sites_modem ..
  field _ := Taps.field _ _ _

end Track
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
