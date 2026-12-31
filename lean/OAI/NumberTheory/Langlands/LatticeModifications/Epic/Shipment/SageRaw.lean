module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Sage
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Balance
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.StampCost
import OAI.CategoryTheory.Langlands.FBWin

/-!
# Raw coupon pricing bridge
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Mirror

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LengthComplete (C i)]
variable {sites : I → Type}


open Filter
open scoped Ac Topology

variable {S : Type*} {U : UFrame I}

namespace Shipment

open CategoryTheory.Langlands

variable {g : I → Gear} {B : ∀ i, (g i).N} {c : Capsule C sites}
variable {s : Store sites S} {v : Viewport U}

lemma slit_monic (fit : s.Fits g v) (c : Capsule C sites) :
    ∀ᶠ i in U.f, (slit c v g i).Monic := by
  filter_upwards [fit] with i hi
  rw [slit, dite_eq_left hi.1]
  exact monic_up ..

lemma crop_enlarge (fit : s.Fits g v) (A : Short c g) :
    ∀ᶠ i in U.f, crop g (enlarge v A) i = A i := by
  filter_upwards [slit_monic fit c] with i hi using hi.pull_push _

variable (m : Shipment g B c)

lemma ae_cash (fit : s.Fits g v) :
    ∀ᶠ i in U.f, (m.crate s U).cash i = (m.label i).factor * (c.sound v).scale i := by
  filter_upwards [fit] with i hi
  change s.width i * _ = _ * (v.width i * c.unit i)
  rw [hi.2, mul_left_comm _ (s.width i)]
  rfl

lemma gap_enlarge (fit : s.Fits g v) (A : Short c g) (Y : Long c v) :
    ∀ᶠ i in U.f,
      gap (enlarge v A i) (Y i) / (c.sound v).scale i =
      gap (m.sp (crop g Y) i) (m.sp A i) / (m.crate s U).cash i := by
  filter_upwards [m.ae_cash fit] with i hi
  rw [hi, enlarge, Mor.gap_gc, sp, sp, Stamp.gap_sp,
    mul_div_mul_left _ _ (m.label i).pos.ne']
  rfl

lemma rk_enlarge (fit : s.Fits g v) (A : Short c g) :
    ∀ᶠ i in U.f,
      rk (enlarge v A i) / (c.sound v).scale i =
      (m.crate s U).cost (m.sp A) i := by
  filter_upwards [m.ae_cash fit, slit_monic fit c] with i hi hm
  have eq : rk (enlarge v A i) = rk (A i) := by
    have e := (slit c v g i).gap_gc (A i) ((slit c v g i).push ⊥)
    rw [hm.pull_push, Mor.push_bot] at e
    simpa only [gap, inf_bot_eq, Sb.rk_bot, sub_zero] using! e
  rw [Crate.cost, hi, sp, Stamp.colength_sp, eq, mul_div_mul_left _ _ (m.label i).pos.ne']

variable {a : S → ℝ}

def smallBill (_m : Shipment g B c) (s : Store sites S) (a : S → ℝ)
    (i : I) (x : sites i) : Sb (win (g i).c.W (c.bundle i)) :=
  genTail (g i).c.W (s.width i * a (s.tag i x)) (c.cut i x)

lemma sp_smallBill (i) (x) :
    (m.label i).sp (m.smallBill s a i x) = (m.stall s i).bill a x :=
  (m.label i).sp_tail _ _

lemma item_eq (fit : s.Fits g v) (hv : c.Valid U)
    (room : (m.crate s U).Room a) :
    ∀ᶠ i in U.f, ∀ x,
      (c.book hv v).item i x (s.fare a ⟨i,x⟩) =
      (slit c v g i).push (m.smallBill s a i x) := by
  obtain ⟨_,t,d,le⟩ := room
  filter_upwards [fit,d.2] with i hi h x
  rw [c.book_item, hi.2, slit, dite_eq_left hi.1, smallBill, genTail_up]
  · rfl
  · exact (mul_le_mul_of_nonneg_left (le _) (s.width_pos i).le).trans h

private lemma gap_criterion (fit : s.Fits g v) (hv : c.Valid U)
    (room : (m.crate s U).Room a) (X : Long c v) (ε : ℝ) :
    ∀ᶠ i in U.f, ∀ x,
      (gap ((c.book hv v).item i x (s.fare a ⟨i,x⟩)) (X i) ≤
          ε * ((c.sound v).width i * (c.book hv v).mass i x)) ↔
      gap (m.sp (crop g X) i) ((m.stall s i).bill a x) ≤
        ε * ((m.stall s i).width * (m.stall s i).mass) := by
  filter_upwards [fit, m.item_eq fit hv room] with i hi he x
  rw [he, Mor.gap_gc, ← m.sp_smallBill, sp, Stamp.gap_sp]
  rw [← mul_le_mul_iff_right₀ (m.label i).pos]
  change (_ ≤ _ * (ε * (v.width i * c.mass i))) ↔ _
  rw [mul_left_comm _ ε, mul_left_comm _ (v.width i), hi.2]
  rfl

lemma pays_crop_iff (fit : s.Fits g v) (hv : c.Valid U)
    (room : (m.crate s U).Room a) (X : Long c v) :
    (m.crate s U).Pays a (m.sp (crop g X)) ↔
    ∀ n, (c.book hv v).Tight (s.ticket a n) X := by
  constructor
  · intro h n ε he
    filter_upwards [h n ε he,m.gap_criterion fit hv room X ε] with i hi hc x
    by_cases hm : (⟨i,x⟩ : Σ i, sites i) ∈ s.range n
    · rw [Store.ticket, Set.indicator_of_mem hm]
      exact (hc x).mpr (hi _ hm)
    · rw [Store.ticket, Set.indicator_of_notMem hm, (c.book hv v).item_free i x le_rfl]
      exact (gap_nonpos.mpr bot_le).trans
        (mul_pos he (mul_pos (v.width_pos i) (c.mass_pos i))).le
  · intro h n ε he
    filter_upwards [h n ε he,m.gap_criterion fit hv room X ε] with i hi hc x hx
    have hm : (⟨i,x⟩ : Σ i, sites i) ∈ s.range n := hx
    apply (hc x).mp
    specialize hi x
    rwa [Store.ticket, Set.indicator_of_mem hm] at hi

lemma exists_sp_full (hp : (m.crate s U).Healthy)
    (room : (m.crate s U).Room a) :
    ∃ A, (m.crate s U).Full a (m.sp A) := by
  classical
  obtain ⟨l,h⟩ := hp.exists_meet room
  change ∀ i, Finset (sites i) at l
  let A : Short c g := fun i => (l i).sup (m.smallBill s a i)
  refine ⟨A,?_⟩
  have eq : m.sp A = Crate.Sparse.meet (m.crate s U) l a := by
    funext i
    change (m.label i).sp ((l i).sup _) =
      (l i).inf (fun x => (m.stall s i).bill a x)
    induction l i using Finset.induction_on with
    | empty => rw [Finset.inf_empty, Finset.sup_empty, Stamp.sp_bot]
    | insert x _ _ ih =>
      rw [Finset.sup_insert, Finset.inf_insert, Stamp.sp_sup, ih, sp_smallBill]
  exact eq.symm ▸ h

/-- The shortest tight payment in Pic may be minted in the short
window and represents a full payment upon stamping. -/
lemma exists_least (fit : s.Fits g v) (hv : c.Valid U)
    (hp : (m.crate s U).Healthy) (room : (m.crate s U).Room a) :
    ∃ A, (m.crate s U).Full a (m.sp A) ∧
      Tendsto (fun i => rk (enlarge v A i) / (c.sound v).scale i)
        U.f (𝓝 ((m.crate s U).value a)) ∧
      (∀ n, (c.book hv v).Tight (s.ticket a n) (enlarge v A)) ∧
      ∀ X, (∀ n, (c.book hv v).Tight (s.ticket a n) X) →
        Tendsto (fun i => gap (enlarge v A i) (X i) / (c.sound v).scale i) U.f (𝓝 0) := by
  obtain ⟨A,hA⟩ := m.exists_sp_full hp room
  refine ⟨A,hA,(hA.limit hp room).congr' (EventuallyEq.symm (m.rk_enlarge fit A)),?_,?_⟩
  · apply (m.pays_crop_iff fit hv room _).mp
    apply hA.pays.mono
    filter_upwards [crop_enlarge fit A] with i hi
    exact (congrArg (m.label i).sp hi).le
  · intro X hX
    exact Tendsto.congr' (EventuallyEq.symm (m.gap_enlarge fit A X))
      (hA.spans _ ((m.pays_crop_iff fit hv room X).mpr hX))

end Shipment
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
