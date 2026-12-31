module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Coupon
public import OAI.NumberTheory.Langlands.LatticeModifications.Decorum

/-!
# The invoice window

Synthesize invoices dressed for the competition and with guaranteed
redemption. Later we can ask for a pair and compare on a geometry
using `Decorum`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
open Wall Peak Filter

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
  {A : Ordnance S} {d : Dial S σ} {X : A.Rig}

lemma charge {D : Setting R} (t : Token D) (x) (r : ℂ) :
    (r • t.weight).val x = t.U.indicator (fun _ => r) (D.plaques.diagram x) := by
  change r * Plaques.ind (D.plaques.diagram ⁻¹' t.U) x = _
  rw [Plaques.ind_apply]
  by_cases h : D.plaques.diagram x ∈ t.U
  · have h' : x ∈ D.plaques.diagram ⁻¹' t.U := h
    rw [Set.indicator_of_mem h', Set.indicator_of_mem h, mul_one]
  · have h' : x ∉ D.plaques.diagram ⁻¹' t.U := h
    rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h, mul_zero]

variable {m : Brocade S} {c : m.Seal A.D} {n : ℕ+} {a : Regalia S.Panel}
  {u : S.Panel → σ → ℝ} {pay : Redemption A d}

theorem Serves.invoice (h : Serves m c n a u pay) (lift : d.Lifts u) {w : A.D.plaques.weights} (hw : Spanned w) :
    ∀ᶠ X in atTop, ∃ p : Invoice ((A.alcove d).q X).dir,
      m.Dresses d c n a u w.val X p ∧ Paid pay w p := by
  obtain ⟨I, _, t, r, rfl⟩ := hw
  filter_upwards [h.simultaneous t]
  rintro X ⟨g, hg⟩
  refine ⟨⟨I, .univ, fun i => (g i).s, r⟩, ?_, paid t g hg r⟩
  refine ⟨lift, fun i => (t i).U, ?_, ?_⟩
  · intro x
    rw [Submodule.coe_sum, Plaques.BFun.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => charge (t i) x (r i))
  · intro i _
    exact ⟨(g i).v, (g i).w, (hg i).valid, (hg i).star, (hg i).price⟩

end OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice


namespace OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
open Wall Peak Supply Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}

variable {σ : Summit t Ω}

theorem appointments (h : σ.Decorum)
    {G J : Face}
    {m : Brocade t.air.shape} {c : m.Seal σ.A.D} {c' : m.Seal t.D.A.D}
    {n j a} {px py ux uy φx φy hx} {r δ : ℝ} {mx my}
    (tr : m.Trade σ.A c n)
    (po : ∀ b U, m.Portable t.D.A (σ.view b) c' c n U)
    (hom : Regalia.Homog a j)
    (lx : (t.dial px).Lifts ux) (ly : (t.dial py).Lifts uy)
    (cl : m.Clearance (t.dial px) ux hx r)
    (nn : 0 ≤ δ)
    (srvX : Serves (A := t.D.A) (d := t.dial px) m c' n a ux mx)
    (srvY : Serves (A := t.D.A) (d := t.dial py) m c' n a uy my)
    (wx : Spanned (D := t.D.A.D) φx)
    (wy : Spanned (D := t.D.A.D) φy)
    (gap : ∀ d : l.Imprint Ω, ‖φx.val d.left - φy.val d.right‖ ≤ δ) :
    ∀ᶠ X in atTop, ∀ᶠ Y in atTop, ∃ p q, Paid (X := X) mx φx p ∧ Paid (X := Y) my φy q ∧
      σ.Ties hx (t.crate (G := G) px X) (t.crate (G := J) py Y) p q (a.budget j r) δ := by
  filter_upwards [srvX.invoice lx wx]
  rintro X ⟨p, dx, paid_x⟩
  filter_upwards [srvY.invoice ly wy]
  rintro Y ⟨q, dy, paid_y⟩
  exact ⟨p, q, paid_x, paid_y, h.ties tr po hom dx dy cl nn gap⟩

end OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
