module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Roof
import OAI.NumberTheory.Langlands.LatticeModifications.Parcel

/-!
# Comparisons into a lease box

Transport site offers into point-job lease boxes. Uses bounded sparse
lists, and allows poses to change if the physical cut stays the same.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lease

open Filter

variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}] {U : UFrame I}
  {sites : I → Type} {c : Capsule C sites} {L : Lease c}
  {hc : c.Valid U} {v : Viewport U}
  {d j : ℝ} {x : U.Sky sites}

lemma HasBox.charges (h : L.HasBox hc v d j)
    (hx : ∀ᶠ e in x.f, c.cut e.1 e.2 ∈ L.job.box e.1 (v.width e.1 * d)) :
    (c.book hc v).book.surface.bears (L.box hc v d j) x (j*d) := by
  classical
  let s : Set (Σ i, sites i) := {e | c.cut e.1 e.2 ∈ L.job.box e.1 (v.width e.1 * d)}
  suffices (c.book hc v).book.surface.Covers (L.box hc v d j) (U.sees s) (fun _ => j*d)
    from this _ hx
  rw [Capsule.covers_parcel_iff]
  intro f hf fin
  have ex (i) (a : sites i) : ∃ b, c.cut i b = c.cut i a ∧ (⟨i,a⟩ ∈ s → ⟨i,b⟩ ∈ L.field v d) := by
    by_cases hm : ⟨i,a⟩ ∈ s
    · obtain ⟨b, hb, hcut⟩ := hm
      exact ⟨_,hcut,fun _ => hb⟩
    · exact ⟨_,rfl,(hm · |>.elim)⟩
  choose g eq into using ex
  let f' : LotList sites := fun i => (f i).image (g i)
  have eq' : c.parcelRaw v f' (j*d) = c.parcelRaw v f (j*d) := by
    funext i
    simp only [Capsule.parcelRaw, f', Finset.sup_image, Function.comp_def, Capsule.item, eq]
  rw [Capsule.parcel, ← eq']
  refine Capsule.covers_parcel_iff.mp h.covers f' ?_ ?_
  · obtain ⟨k,hk,hf⟩ := hf
    exact ⟨_,hk,hf.mono fun i hi => (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr Finset.card_image_le) (c.mass_pos _).le).trans hi⟩
  · refine fin.mono fun i hi b hb => ?_
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact into _ _ (hi _ ha)

lemma Roof.charges (roof : L.Roof hc v) (hj : 0 < j) {a : ℝ} (ax : a ≤ j*d)
    (hx : ∀ t, 0 < t → j*t < a →
      ∀ᶠ e in x.f, c.cut e.1 e.2 ∈ L.job.box e.1 (v.width e.1 * t)) :
    (c.book hc v).book.surface.bears (L.box hc v d j) x a := by
  refine Surface.close' _ fun b hb => ?_
  by_cases hn : b ≤ 0
  · exact Surface.bears_free _ hn
  have ht : 0 < b/j := div_pos (not_le.mp hn) hj
  have eq : j*(b/j) = b := mul_div_cancel₀ _ hj.ne'
  have le := (div_le_iff₀' hj).mpr (hb.le.trans ax)
  rw [← eq]
  exact ((roof.has ht j).charges (hx _ ht (eq.trans_lt hb))).up (roof.radial ht le j)

lemma Roof.env_le (roof : L.Roof hc v) (hj : 0 < j)
    {D : Set (U.Sky sites)} {a : U.Sky sites → ℝ} (soft : Soft D a)
    [U.CI] (ax : ∀ x ∈ D, a x ≤ j*d)
    (hx : ∀ x ∈ D, ∀ t, 0 < t → j*t < a x →
      ∀ᶠ e in x.f, c.cut e.1 e.2 ∈ L.job.box e.1 (v.width e.1 * t)) :
    (c.book hc v).book.surface.env D a ≤ L.box hc v d j := by
  have covers : (c.book hc v).book.surface.Covers (L.box hc v d j) D a :=
    fun x mem => roof.charges hj (ax x mem) (hx x mem)
  exact (OrderSheet.forms_of_covers soft covers).le covers

end OAI.NumberTheory.Langlands.LatticeModifications.Lease
