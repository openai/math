module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep.Bills
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep.Move.Cable
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep.Move.Merger
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep.Move.Finish
import OAI.NumberTheory.Langlands.BLine.PSH

/-!
# Sweep maximum principle and conclusion

CF. F8 of Paper 8.
Diagram:
* `Bills`: price argument assuming travel at a fixed price.
* `Mesh`: reduce travel to a single player move.
* `Move`: arithmetic of contact adjustments and merger prices.
* `Cut`, `Cable`: realizing the necessary adjustments on a box.
* `Finish`, `Merger`: induction cash inequalities on the boundary.
* Here: rates and allowance adjustment harmonic, so have good rates on the box
  and new pressure bound by maximum principle (one residue direction of classical
  points per boundary vertex suffices by radial continuity).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] {I : Type} [Fintype I] [Nonempty I]


namespace Move

open BLine

private lemma box_range [IsAlgClosed K] (b : Box K) {f : K → ℝ} (hf : HarmOn b.set f)
    {a c : ℝ} (h : ∀ x ∈ b.bd, extend f x ∈ Set.Ioo a c) :
    ∀ x ∈ b.set, extend f x ∈ Set.Ioo a c := by
  have ne : b.bd.Nonempty := ⟨_, b.mem_bd.mpr (.inl rfl)⟩
  obtain ⟨lo, hl, low⟩ := exists_min_image _ (extend f) ne
  obtain ⟨hi, hu, high⟩ := exists_max_image _ (extend f) ne
  intro x hx
  have hlow := (harmOn_const (extend f lo)).box_le hf
    (fun y hy => (extend_const _ _).trans_le (low y hy)) x hx
  rw [extend_const] at hlow
  exact ⟨(h lo hl).1.trans_le hlow, (hf.box_max high x hx).trans_lt (h hi hu).2⟩

private lemma fresh_eq [IsAlgClosed K] (e : Disk K) {f : K → ℝ} (hf : HarmAt e.g f)
    (c : ℝ) (h : ∀ y, pt y ∈ e.opened → f y = c) :
    extend f e.g = c := by
  refine le_antisymm (hf.wpshAt.extend_le_of_opened (fun y hy => (h y hy).le)) ?_
  exact (extend_const _ _).symm.trans_le ((wpshAt_const c).extend_mono_of_opened hf.wpshAt
    (fun y hy => (h y hy).ge))

variable {R : Campaign p K I} {M : Move R} {k : I}

namespace Cable

variable (c : M.Cable)

def offer (k : I) (y : K) := M.rate (c.φ y) k

def bill (y : K) := M.cost (c.φ y) y

def funds (y : K) := M.w + R.penalty M.b + M.cash (c.φ y)

lemma extra_harm : HarmOn c.box.set (fun y => M.extra (c.φ y)) :=
  fun x hx => HarmAt.sum fun k _ => harm_mul (c.harm k x hx) _

lemma offer_harm (k) : HarmOn c.box.set (c.offer k) := by
  intro x hx
  unfold offer rate
  refine (harmAt_const _).sub (harm_div ?_ _)
  by_cases h : k = M.i
  · simp only [ite_eq_left h]
    exact c.extra_harm x hx
  simp only [ite_eq_right h]
  exact harm_mul (c.harm k x hx) _

lemma funds_harm : HarmOn c.box.set c.funds :=
  fun x hx => (harmAt_const _).add
    ((harm_div ((c.extra_harm x hx).const_mul 14) R.g).const_mul _)

variable [IsAlgClosed K] (edge : ∀ v y, M.Edge v y → M.Good v y)
include edge

lemma range (hk : k ∈ M.b.s) :
    ∀ x ∈ c.box.set, extend (c.offer k) x ∈ Set.Ioo R.h R.h⁻¹ := by
  apply box_range _ (c.offer_harm k)
  intro x hx
  obtain ⟨e, v, rfl, s⟩ := c.bd x hx
  rw [fresh_eq e (c.offer_harm k _ (c.box.bd_subset hx)) (M.rate v k)]
  · have h : dist e.c e.c < e.r := by rw [dist_self]; exact e.pos
    exact (edge v _ (s e.c h).2).1 _ hk
  exact fun y hy => by rw [offer, (s y hy).1]

lemma bill_psh : WPSHOn c.box.set c.bill := by
  intro x hx
  refine R.test.subharmonic M.j M.a.top x (c.domain hx) M.b.s
    (fun k y => M.pos y k) c.offer ?_ (fun k _ => c.offer_harm k x hx) ?_
  · intro k hk
    by_cases h : k = M.i
    · exact .inl (funext fun _ => ite_eq_left h)
    exact .inr ⟨_, M.a.dom hk, funext fun _ => ite_eq_right h⟩
  intro k hk
  exact ((c.offer_harm k x hx).tendsto.eventually
    (isOpen_Ioo.mem_nhds (c.range edge hk x hx))).mono
      (fun _ h => Set.Ioo_subset_Icc_self h)

lemma bill_le :
    ∀ x ∈ c.box.set, extend c.bill x ≤ extend c.funds x := by
  apply (c.bill_psh edge).box_le c.funds_harm
  intro x hx
  obtain ⟨e, v, rfl, s⟩ := c.bd x hx
  have hi := c.box.bd_subset hx
  apply (c.bill_psh edge _ hi).extend_mono_of_opened (c.funds_harm _ hi).wpshAt
  intro y hy
  rw [bill, funds, (s y hy).1]
  exact (edge v y (s y hy).2).2

include c
lemma result : M.Good (fun _ => 0) (M.b.x M.i) := by
  rw [← c.zero]
  constructor
  · intro k hk
    have h := c.range edge hk _ c.center
    rwa [(c.offer_harm k _ c.center).extend_pt] at h
  have h := c.bill_le edge _ c.center
  rwa [(c.bill_psh edge _ c.center).extend_pt, (c.funds_harm _ c.center).extend_pt] at h

end Cable

lemma principle [IsAlgClosed K] (M : Move R) : M.Principle := by
  intro exit spike
  obtain ⟨c⟩ := M.cable
  apply c.result
  intro v y e
  rcases e with ⟨rfl, h⟩|⟨k, hk, rfl, t⟩
  · exact exit y h
  exact spike k hk y t

lemma bound [IsAlgClosed K] (M : Move R) : R.Bound M.b M.j M.w :=
  M.back (M.principle (fun _ => M.fresh_good) (fun _ hk _ => M.hole hk))

end Move

variable [IsAlgClosed K]

lemma roll (R : Campaign p K I) : R.Roll := by
  intro b j l t i w a cont
  exact Move.bound (R := R) ⟨b, j, l, t, i, a, w, cont⟩

/-- Sweep upper bound for pressure. -/
theorem theorem_sweep (val : RatValue p K) : Claim p K :=
  claim_of_travel val fun _ _ _ R => travel_of_roll (roll R)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep
