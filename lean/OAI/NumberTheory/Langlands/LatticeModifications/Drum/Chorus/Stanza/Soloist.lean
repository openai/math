module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drum.Chorus.Stanza
public import OAI.NumberTheory.Langlands.LatticeModifications.Brisk

import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Relax
import OAI.NumberTheory.Langlands.LatticeModifications.Micro.Giant

/-!
# Local note pricing
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Drum.Chorus.Stanza

open CategoryTheory.Langlands
open Filter FieldSetup Rates Pin Metric _root_.Topology
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, SemTensor (C i)]
  [∀ i, LocalCore (C i)] [∀ i, TailTensor (C i)]
  {Z : Finset ℕ} {U : UFrame I} {f : Fleet R p}
  {D : ∀ i, Vox R p (C i)}
  {r : Station I l y} {A : Badges} {B : Stand r.v Z} {d : Drum S I} {β : I → ℝ}
  {h : Chorus U f D r A B d β}

lemma play [Supply] (w : Stanza h) (hrad : f.IsRadial S) :
    ∃ c > (0:ℝ), ∀ ℓ ∈ Set.Icc 0 c,
    d.Hums U r D A B h.k β w.n w.region (w.fee ℓ) := by
  obtain ⟨M,hM,ht,hlo⟩ := w.bound
  obtain ⟨t,grab⟩ := w.grab
  obtain ⟨W,hW,ha⟩ := Supply.available l (y d.slot) w.n
    (isCompact_singleton (x := d.color w.n)) (by rintro x rfl; exact h.ordered _)
  refine ⟨_,capacity_pos S.clock hM w.gap_pos hW (d.chip r) 0, fun ℓ hℓ =>
    ⟨_,w.mini_pos,?_⟩⟩
  intro L hL ε he
  filter_upwards [
    grab, hlo, h.toll, w.rung hℓ.1 (half_pos he), h.clear w.n,
    h.growing.eventually (ha t hM w.gap_pos),
    h.growing.eventually (hrad (d.chip r) hM w.gap_pos hW),
    h.growing.eventually Micro.giant,
    h.growing.eventually (Micro.wrap he),
    h.growing.eventually (Micro.wrap hL)]

  rintro i ⟨X,hX,tier⟩ hm toll rung clean a rad giant e' l' ι _ P z hz hP fees
  have hb := h.pos i
  have hm₀ := ((d.micro r i).leafTail_pos 0).le
  have av := a _ rfl _ toll.1 toll _ tier _ rfl (β i) hb _ hm (w.pad i)
  have p := (rad (D i) (h.member i)).pays ht hb
    (fun j => ⟨w.lo_nonneg i j,hm j⟩) av
    (mul_pos hb hL) (by growth [hb,l',giant]) 0 (slope := w.slope ℓ)
    (fun j => by
      by_cases h : j = w.a
      · simpa [slope,h] using hℓ
      · simpa [slope,h] using (hℓ.1.trans hℓ.2))
    (fun j hj => by
      by_cases h : j = w.a
      · exact h ▸ w.read
      · simp [slope,h] at hj)
    (fun j => w.reader i (P j))
    (lo := fun j => fees j - β i * (ε/2))
    (hi := fun j => fees j + β i * (ε/2))
    (fun j => clean _ (w.region_sub (hz j)) _ (hP j).1)
    (fun j => rung X hX _ _ (hz j) _ (hP j))
  refine (p.relax (l' := fees) (u' := fees) hm₀ (mul_pos hb (half_pos he)).le
    (fun j => (sub_add_cancel ..).ge) (fun _ => le_rfl)).mono hm₀ le_rfl le_rfl le_rfl ?_
  rw [mul_assoc _ (β i), ← mul_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm₀
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hb.le

  rw [← le_sub_iff_add_le, sub_half]
  growth [giant,e']

end OAI.NumberTheory.Langlands.LatticeModifications.Drum.Chorus.Stanza
