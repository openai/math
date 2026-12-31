module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Sage
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook
import OAI.NumberTheory.Langlands.LatticeModifications.Sound.Dominate

/-!
# Tier tickets and orders
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic.Store

open Filter Set
open scoped Ac Topology

variable {I : Type} {sites : I → Type} {S : Type*}

/-- Tiered domain of the coupons. -/
def dom (s : Store sites S) (U : UFrame I) : Set (U.Sky sites) :=
  ⋃ n, U.sees (s.range n)

/-- `g` is the limit-site charge associated to `a`. -/
def Charges (s : Store sites S) {U : UFrame I} (a : S → ℝ) (g : U.Sky sites → ℝ) : Prop :=
  ∀ x ∈ s.dom U, Tendsto (s.fare a) x.f (𝓝 (g x))

variable {s : Store sites S} {U : UFrame I} {a : S → ℝ} {g : U.Sky sites → ℝ}

lemma isOpen_dom : IsOpen (s.dom U) :=
  isOpen_iUnion fun _ => (U.isClopen_sees _).isOpen

lemma Charges.soft (charge : s.Charges a g) {H : ℝ} (le : ∀ t, a t ≤ H) :
    Soft (s.dom U) g where
  above := ⟨H, fun x hx => le_of_tendsto (charge x hx) (Eventually.of_forall fun _ => le _)⟩
  isOpen c _ := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx,hc⟩
    obtain ⟨d,hd,hd'⟩ := exists_between hc
    let W := U.sees {y | d < s.fare a y}
    have h : x ∈ W := (charge x hx).eventually (lt_mem_nhds hd')
    filter_upwards [isOpen_dom.mem_nhds hx,(U.isClopen_sees _).isOpen.mem_nhds h] with y hy hy'
    change ∀ᶠ i in y.f, d < s.fare a i at hy'
    exact ⟨hy,hd.trans_le (ge_of_tendsto (charge y hy) (hy'.mono fun _ e => e.le))⟩

lemma Charges.within (charge : s.Charges a g) (n) :
    OrderSheet.Within (s.dom U) g (s.ticket a n) := by
  intro x c hc hx
  change ∀ᶠ i in x.f, c ≤ s.ticket a n i at hx
  have h : ∀ᶠ i in x.f, i ∈ s.range n ∧ c ≤ s.fare a i := by
    filter_upwards [hx] with i hi
    rw [ticket] at hi
    by_cases hm : i ∈ s.range n
    · rw [indicator_of_mem hm] at hi; exact ⟨hm,hi⟩
    · rw [indicator_of_notMem hm] at hi; exact False.elim (hc.not_ge hi)
  have hm : x ∈ s.dom U := mem_iUnion.mpr ⟨n,h.mono fun _ e => e.1⟩
  exact ⟨hm, ge_of_tendsto (charge x hm) (h.mono fun _ e => e.2)⟩

lemma ticket_nonneg (ha : 0 ≤ a) (n) (x) : 0 ≤ s.ticket a n x :=
  indicator_nonneg (fun _ _ => ha _) _

lemma ticket_le {H : ℝ} (h0 : 0 ≤ H) (le : ∀ t, a t ≤ H) (n) (x) :
    s.ticket a n x ≤ H := by
  by_cases hx : x ∈ s.range n
  · rw [ticket, indicator_of_mem hx]; exact le _
  · rwa [ticket, indicator_of_notMem hx]

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable [∀ i, Tau (C i)] [Serre.Available.{0}]
variable {X : ∀ i, C i} {v : Sound U} {B : SaleBook v X sites} {p : v.Pic X}

lemma Charges.covers_iff (charge : s.Charges a g) (ha : 0 ≤ a) :
    B.book.surface.Covers p (s.dom U) g ↔
      ∀ n, B.Honors p (s.ticket a n) := by
  refine ⟨fun e n => SaleBook.honors_of_covers e (charge.within n),?_⟩
  intro h x hx d hd
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  let W := {y ∈ s.range n | d < s.fare a y}
  refine ⟨W,?_,?_⟩
  · exact Eventually.and hn ((charge x hx).eventually (lt_mem_nhds hd))
  · rw [← OrderSheet.covers_sees, SaleBook.covers_sees]
    intro q le f
    refine h n q (le.trans ?_) f
    intro y
    by_cases hm : y ∈ W
    · rw [indicator_of_mem hm, ticket, indicator_of_mem hm.1]; exact hm.2.le
    · rw [indicator_of_notMem hm]; exact ticket_nonneg ha _ _

lemma Charges.covers_tight [U.CI]
    (charge : s.Charges a g) (ha : 0 ≤ a) {H : ℝ} (h0 : 0 ≤ H) (le : ∀ t, a t ≤ H) :
    B.book.surface.Covers p (s.dom U) g ↔
      ∃ y, v.Shows y p ∧ ∀ n, B.Tight (s.ticket a n) y := by
  rw [charge.covers_iff ha]
  have hb (n) : ∀ᶠ x in U.sites sites, s.ticket a n x ≤ H :=
    Eventually.of_forall (ticket_le h0 le n)
  constructor
  · intro h
    choose y hy tight using fun n => (h n).tight (hb n)
    obtain ⟨z,hz,dom⟩ := v.dominate y (fun n => (hy n).val.le)
    exact ⟨z,hz,fun n => (tight n).up (dom n)⟩
  · rintro ⟨y,hy,tight⟩ n
    exact (tight n).honors hy (hb n)

end OAI.NumberTheory.Langlands.LatticeModifications.Epic.Store
