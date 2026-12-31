module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Theme.Audience
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Notebook.Binder
import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.JetLogic
import OAI.NumberTheory.Langlands.LatticeModifications.PointFull
import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Definable

/-!
# Selecting point representatives

From simultaneous leases, pick representative certificates inside
an existing library (packed against individual tests).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack.Theme

open CategoryTheory.Langlands

variable {I : Type} {X : I → Type} {E : Type*} {U : UFrame I}
variable [GenericKit.{0}] {C : E → Ac.{0}}
  [∀ e, Abel (C e)] [∀ e, TauDepth (C e)] [∀ e, Measured (C e)] [∀ e, LengthComplete (C e)]

open Filter Topology

def Bound (p : Theme X) (U : UFrame I) (t : Ticket X) : Prop :=
  ∃ n, ∀ᶠ i in U.f, ∀ d > 0, ∀ x ∈ p.area i d, ⟨i,x⟩ ∈ t n

variable {p : Theme X} {N : Notebook C X} {t : Ticket X}
    {K J : N.Pages} {j q : ℝ}

private lemma packed_strong (b : p.Bound U t)
    (hk : N.Packed U t K) (hq : 0 < q) (e : I → E) :
    (p.job N e).Strong U q (fun i => K i (e i)) := by
  intro ε hε
  obtain ⟨n,hn⟩ := b
  filter_upwards [hn, hk n _ (div_pos hε hq)] with i hi hk
  filter_upwards [eventually_gt_atTop 0] with d hd
  rintro _ ⟨x,hx,rfl⟩
  have hx' := hk (e i) x (hi d hd x hx)
  refine le_trans (PointJob.scaledGap _ _ (mul_pos hq hd).le)
    ((mul_le_mul_of_nonneg_left hx' (mul_pos hq hd).le).trans_eq ?_)
  change _ = ε * N.mass i * d
  field_simp

private def ready (p : Theme X) (N : Notebook C X) (U : UFrame I) (q)
    (e : I → E) (k : ∀ i, Sb (gen _ (N.bundle i (e i)))) :=
  (p.job N e).Deep U q k ∧ (p.job N e).Small U q k

private lemma ready_definable :
    Definable U (X := fun i e => Sb (gen _ (N.bundle i e))) (p.ready N U q) := by
  apply Definable.and
  · -- Deep
    refine (Definable.allNat
      (p := fun n e k => ∀ ε > (0:ℝ), ∀ᶠ i in U.f, ∀ᶠ d in atTop, ∀ s,
        (p.job N e).Offers i d (n+1) s →
          gap (PointJob.bid (q*d) s) (genRed _ (k i)) ≤ ε * N.unit i * d)
      fun n => ?_).cong ?_
    · apply Definable.allPos
      · exact fun ε _ => Definable.internal fun i e k =>
          ∀ᶠ d in atTop, ∀ s, (p.job N (fun _ => e)).Offers i d (n+1) s →
            gap (PointJob.bid (q*d) s) (genRed _ k) ≤ ε * N.unit i * d
      · intro a _ b h _ _ g
        filter_upwards [g] with i hi
        filter_upwards [hi,eventually_ge_atTop 0] with d hi hd s hx
        exact (hi s hx).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h (N.unit_pos i).le) hd)
    intro e k
    refine ⟨?_, fun dp n => dp _ (by positivity)⟩
    intro h B _ ε pos
    obtain ⟨n,lt⟩ := exists_nat_gt B
    filter_upwards [h n ε pos] with i hi
    filter_upwards [hi] with d hi s hx
    exact hi s ⟨hx.1,hx.2.trans
      (mul_le_mul_of_nonneg_right (show B ≤ n + 1 by linarith) (N.unit_pos i).le)⟩
  · apply Definable.allPos
    · exact fun ε _ => Definable.internal fun i _ k => rk k ≤ (p.r q + 0 + ε) * N.unit i
    · intro a _ b h _ _ g
      filter_upwards [g] with i hi
      exact hi.trans (mul_le_mul_of_nonneg_right (by gcongr) (N.unit_pos i).le)

variable [U.CI] [Serre.Available.{0}]

private lemma Cleared.exists_cert [Nonempty E]
    (h : p.Cleared N U j) (hq : q ∈ Set.Ioo 0 j) :
    ∃ J, p.Cert N U q J := by
  have b (e) : ∃ k, p.ready N U q e k := by
    obtain ⟨hv,s⟩ := h e
    obtain ⟨k,c⟩ := s.witness hq
    exact ⟨k,c.deep,c.small ((p.lease N e).positive U)⟩
  obtain ⟨J,hJ⟩ := ready_definable.select b
  refine ⟨J,fun e => ?_⟩
  obtain ⟨hv,s⟩ := h e
  obtain ⟨k,c⟩ := s.witness hq
  exact c.recover (hJ e).1 (hJ e).2 hq.1 ((p.lease N e).positive U) (s.full hq)

private lemma Cert.inf (h : p.Cleared N U j)
    (hq : q ∈ Set.Ioo 0 j) (b : p.Bound U t)
    (hk : N.Packed U t K) (c : p.Cert N U q J) :
    p.Cert N U q (fun i e => J i e ⊓ K i e) := by
  intro e
  obtain ⟨hv,s⟩ := h e
  have g := (c e).deep.near (packed_strong b hk hq.1 e).deep (s.full hq)
    ((c e).small ((p.lease N e).positive U))
  have near : (p.job N e).Near U (fun i => J i (e i)) (fun i => J i (e i) ⊓ K i (e i)) := by
    intro ε pos
    filter_upwards [g ε pos] with i hi
    erw [gap, ← inf_assoc, inf_idem]
    exact hi

  have cov := (c e).captures.transfer near hq.1
  rw [add_zero] at cov
  refine ⟨Metric.tendsto_nhds.mpr (fun ε pos => ?_), cov⟩
  filter_upwards [Metric.tendsto_nhds.mp (c e).rank _ (half_pos pos), g _ (half_pos pos)] with i hx hi
  rw [Real.dist_eq, abs_lt] at hx ⊢
  have le := (div_le_iff₀ (N.unit_pos i)).mpr hi
  erw [gap, sub_div, zero_add] at le
  exact ⟨by linarith! only [le,hx.1], lt_of_le_of_lt (sub_le_sub_right
    (div_le_div_of_nonneg_right (rk_strictMono.monotone inf_le_left) (N.unit_pos i).le) _)
    (hx.2.trans (half_lt_self pos))⟩

theorem Cleared.mark [Nonempty E] (h : p.Cleared N U j) (hq : q ∈ Set.Ioo 0 j)
    (b : p.Bound U t) (hk : N.Packed U t K) :
    ∃ J, p.Cert N U q J ∧ ∀ i e, J i e ≤ K i e := by
  obtain ⟨_, c⟩ := h.exists_cert hq
  exact ⟨_, c.inf h hq b hk, fun _ _ => inf_le_right⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stack.Theme
