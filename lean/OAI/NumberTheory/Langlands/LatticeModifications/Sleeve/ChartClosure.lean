module
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Chart
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.ScaleDown
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Slot

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sleeve

open PIT Supply Cuisine Filter Cube Quest Quest.ScaleDown
open scoped Ac Wage
set_option autoImplicit false

section

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {s : PIT.Station I} [s.U.CI] {v : Viewer M} {Z : Type} [GeneralizedBooleanAlgebra Z]
    {p q : Plan s v Z} {i : ℕ} {μ ν : Z → ℝ}

private lemma spot_push {x : Qty} {A : Batch M.N}
    (epic : p.epic = q.epic)
    (h : Row (p.recipe i) (q.recipe i) μ ν x A)
    (z a u) :
    (dropMap (p.recipe i) (q.recipe i) z x A).push (p.spot i z a x u A) =
      q.spot i z a x u A := by
  -- Spots are spread from the same cut.
  have eq (p : Plan s v Z) : p.spot i z a x u A =
      spread (p.total i z x A).β (p.epic a x u A) :=
    (p.wage i a).share_eq z
  rw [eq, eq, epic]
  have nat j : (p.total i z x A).β j ≫ₐ dropMap (p.recipe i) (q.recipe i) z x A =
      aid _ ≫ₐ (q.total i z x A).β j := by
    rw [Mor.aid_seq]
    exact h.drop_beta z j
  rw [spread_natural nat]; simp

omit [s.U.CI] in
private lemma previewed {n : ℕ} {x : Vtx n → Qty} {B : Cuisine.Box M n}
    {z : Z} {a} {u : Vtx n → ℚ} {t t' : ℝ}
    (epic : p.epic = q.epic)
    (d : ∀ v, Mor (p.total i z (x v) (B.obj v)).obj (q.total i z (x v) (B.obj v)).obj)
    (epi : ∀ v, (d v).Epic)
    (comm : ∀ v w e, p.actMap i z (x v) (x w) (B.edge v w e) ≫ₐ d w =
      d v ≫ₐ q.actMap i z (x v) (x w) (B.edge v w e))
    (push : ∀ v, (d v).push (p.spot i z a (x v) (u v) (B.obj v)) =
      q.spot i z a (x v) (u v) (B.obj v))
    (total : t' + ∑ v, (len _ (p.total i z (x v) (B.obj v)).obj -
      len _ (q.total i z (x v) (B.obj v)).obj) ≤ t)
    (good : q.Previewed i z a x u B t') :
    p.Previewed i z a x u B t := by
  constructor
  · intro v w e
    rw [epic]
    exact (good.epic_edge v w e).trans ((le_add_of_nonneg_right (Finset.sum_nonneg
      fun v _ => sub_nonneg.mpr ((len _).epic_le (epi v)))).trans total)
  · intro v w e
    have carry := good.spot_edge v w e
    dsimp only at carry ⊢
    rw [defect_eq] at carry ⊢
    apply (gap_forward (epi w) _ _).trans
    rw [← Mor.seq_push, comm, Mor.seq_push, push, push]
    exact (add_le_add carry (Finset.single_le_sum
      (fun v _ => sub_nonneg.mpr ((len _).epic_le (epi v))) (Finset.mem_univ w))).trans total
  · intro k
    exact (cube d epi comm push k).trans ((add_le_add (good.small k) le_rfl).trans total)

end

theorem chartLaw : ChartLaw where
  chart := by
    intro I M _ s _ v Z _ p q i wide wide' active fee fee' g g' epic w le
    have row {x} (hx : active x) {A y m c} (sw : Swell M s x A y m c) :
        Row (p.recipe i) (q.recipe i) (fun z => c * fee x z) (fun z => c * fee' x z) x A :=
      ⟨earns_test g (w x hx).1 sw, earns_test g' (w x hx).2 sw, le x hx sw⟩
    constructor
    · intro x A m E c hx slot z a u
      have h := row hx (swell_slot slot)
      rw [mul_sub, ← h.loss z]
      exact len_shift (h.epi z) (spot_push epic h z a u)
    · intro x A m E c hx slot z a u a' u'
      have h := row hx (swell_slot slot)
      rw [mul_sub, ← h.loss z]
      exact defect_shift (h.epi z) (spot_push epic h z a u) (spot_push epic h z a' u')
    · intro x A m E c hx slot z a u a' u'
      have h := row hx (swell_slot slot)
      rw [mul_sub, ← h.loss z]
      apply len_shift (h.epi z)
      rw [Mor.push_sup, spot_push epic h, spot_push epic h]

    · intro n Y P f A m x E c z a u δ ε ε' hc pack hx mono diff err test
      have r t := row (hx t) (packed_swell pack t)
      have ww t := w _ (hx t)
      refine previewed epic _ (fun t => (r t).epi z) ?_
        (fun t => spot_push epic (r t) z _ _) ?_ test
      · intro v t e
        have lt := mono v t e
        apply (r v).comm z (r t)
        · exact g.sends (ww v).1 (packed_swell pack v) (ww t).1 (packed_swell pack t)
            lt (.of_forall fun _ => lt) _
        · exact g'.sends (ww v).2 (packed_swell pack v) (ww t).2 (packed_swell pack t)
            lt (.of_forall fun _ => lt) _
      · apply le_trans _ (mul_le_mul_of_nonneg_right err hc)
        rw [add_mul, mul_assoc]
        refine add_le_add le_rfl ?_
        calc
          _ ≤ ∑ _ : Vtx n, δ * c := by
            apply Finset.sum_le_sum
            intro t _
            rw [(r t).loss z, ← mul_sub, mul_comm]
            exact mul_le_mul_of_nonneg_right (diff t) hc
          _ = _ := by simp

end OAI.NumberTheory.Langlands.LatticeModifications.Sleeve
