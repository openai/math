module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Income
public import OAI.NumberTheory.Langlands.LatticeModifications.Fresco
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.IncomeFunds
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Hush
import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Breath

/-!
# Script wages generate all incomes, through funded closure

This uses only the axiomatic chamber properties. Smooth incomes are
approximable in mass norm by script wages because of the State
bounded stamp continuity. Wide incomes belong by continuity of the
wide extension.
-/

noncomputable section
open Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

theorem FundClosed.fill {ι : Type} {L : Lab ι} {V : L.Venue}
    {F : Submodule ℂ (V.C.Obj → ℂ)} (hf : V.FundClosed F)
    {z} (hz : z ∈ L.tube) (nn : ∀ x, 0 ≤ (V.P.fare z x).m)
    {p : V.C.Obj → ℂ} {M} (b : V.Funds z M p)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ q ∈ F, V.Funds z ε (p - q)) :
    p ∈ F := by
  let P (q) := q ∈ F ∧ ∃ K, V.Funds z K q
  refine (closed_of_funded (P := P) _ nn (fun _ h ↦ h.2) ?_ ?_ : P p).1
  · intro K
    convert hf _ hz K using 1
    ext
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, K, h.2⟩, h.2⟩⟩
  · intro ε he
    obtain ⟨q, h, k⟩ := approx ε he
    refine ⟨q, ⟨h, ε + M, fun x ↦ ?_⟩, k⟩
    rw [add_mul]
    refine (norm_le_norm_sub_add (q x) (p x)).trans (add_le_add ?_ (b x))
    rw [norm_sub_rev]
    exact k x

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open WTProgram Lab AG Finsupp

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ : Type} [Finite σ] {V : Venue (orthant σ)} {T : Tariff}

section
variable {b : A.ChartBook σ} {p : b.Bounty V}

abbrev haze (p : b.Bounty V) (x : V.C.Obj →₀ ℂ) : b.Stamp :=
  fun i s ↦ linearCombination ℂ (p.wage i s) x

lemma Pays.budgetHaze (h : p.Pays T) (v : V.Staffed)
    (x : V.C.Obj →₀ ℂ) {y} (hy : (orthant σ).Pos y)
    {m} (b : x.sum (fun X a ↦ ‖a‖ * (V.P.fare (ic y) X).m) ≤ m) :
    (p.haze x).Affords T y m where
  nn := orthant_nn.mp hy.nn
  nonneg := le_trans (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _)
    (h.affords _ v hy.nn).nonneg) b
  bound := by
    intro i hi s t r hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b (T.bill_nonneg _ hs.pos.le))
    rw [Finsupp.sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun X _ ↦ ?_)
    change ‖x X • p.wage i s X‖ ≤ _
    rw [norm_smul, mul_left_comm (T.bill _ _)]
    exact mul_le_mul_of_nonneg_left (h.funds hi hy.nn hs X) (norm_nonneg _)

lemma Pays.hazed (h : p.Pays T) (v : V.Staffed) (x : V.C.Obj →₀ ℂ) :
    b.Trusted (p.haze x) where
  blend := by
    intro i hi s t w z hs ht hw e
    exact LinearMap.congr_fun (by
      change bilinearCombination ℂ ℂ (p.wage i s) =
        bilinearCombination ℂ ℂ (p.wage i t) + z • bilinearCombination ℂ ℂ (p.wage i w)
      exact ((congrArg _ (h.blend hi hs ht hw e)).trans (map_add _ _ _)).trans
        (congrArg _ (map_smul _ _ _))) x
  rise := by
    intro i j hi hj f r g s hs
    unfold haze
    exact congrArg (fun f ↦ linearCombination ℂ f x)
      (funext fun X ↦ (h.valid X).rise hi hj r g hs)
  selfBelow := by
    intro _ _ _ _ _ i j _ hs
    rw [one_mul]
    exact congrArg (fun f ↦ linearCombination ℂ f x)
      (funext fun X ↦ ((h.self X) i j hs).trans (one_mul _))
  affords := by
    have y := (orthant σ).unit_pos
    exact ⟨_, _, _, y, h.budgetHaze v x y le_rfl⟩

end

variable {d : Dial S σ}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {p : (A.alcove d).Bounty V}
    {F : Submodule ℂ (V.C.Obj → ℂ)}

section
variable [BM (Space R.k)] [WTProgram R]

lemma Pays.evalHaze (h : p.Pays T) (v : V.Staffed) (st : State A d i j e)
    (z) (x : V.C.Obj →₀ ℂ) :
    run A d i j e (p.haze x) z = linearCombination ℂ (p.income i j e z) x := by
  induction x using Finsupp.induction with
  | zero =>
    have h0 := h.hazed v 0
    rw [st.linear 0 0 h0 h0 h0 (by simp [haze])]
    simp
  | @single_add X a x _ _ ih =>
    rw [map_add, linearCombination_single, ← ih]
    have l := st.linear a 1 (h.hazed v (single X a + x)) (h.trusted X v) (h.hazed v x)
      (by intros; simp [haze, stamp]) z
    exact l.trans (by rw [one_mul]; rfl)

/-- Any funded-closed space containing the script wages contains all smooth incomes. -/
public lemma Pays.fromFog (h : p.Pays T) (v : V.Staffed)
    (hf : V.FundClosed F)
    (earn : ∀ x s, (A.alcove d).shelf.Domain x s → p.wage x s ∈ F)
    (st : State A d i j e) (z) :
    p.income i j e z ∈ F := by
  let y := (orthant σ).unit
  have hy : (orthant σ).Pos y := (orthant σ).unit_pos
  have nn (x) := (h.affords x v hy.nn).nonneg
  obtain ⟨_, b⟩ := (h.income_through st z hy v).bound
  refine hf.fill (by simpa [mem_tube]) nn b fun ε hε ↦
    Cryos.breath _ nn _ _ ?_ hε
  intro l hb hk
  have t := st.tendsto z T _ hy 1 l (h.hazed v 0) (ν := p.haze)
    (hb.mono fun x hx ↦ ⟨h.hazed v x, h.budgetHaze v x hy hx⟩)
    (fun x s hs ↦ by
      simpa only [haze, map_zero] using tendsto_const_nhds.congr'
        (EventuallyEq.symm (hk _ (earn x s hs))))
  simpa only [h.evalHaze v st, map_zero] using t

end

open AG.Space
variable [ChowBM R.k] [Biv (Space R.k)] [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
  [ChowPointAPI R.k] [ProperCancel (Space R.k)] [WTProgram R]

public lemma Pays.wideFog (h : p.Pays T) (v : V.Staffed)
    (hf : V.FundClosed F)
    (earn : ∀ x s, (A.alcove d).shelf.Domain x s → p.wage x s ∈ F)
    (st : State A d i j e) (ib : InjectBound A d i j e)
    (C : Canvas A.D) (α) :
    p.wide i j e C α ∈ F := by
  induction α using WT.induction_inject C with
  | z => rw [map_zero]; exact F.zero_mem
  | add _ _ ih₁ ih₂ => rw [map_add]; exact F.add_mem ih₁ ih₂
  | smul _ _ ih => rw [map_smul]; exact F.smul_mem _ ih
  | g a x z =>
    let y : σ → ℝ := fun _ ↦ 1
    have hy : (orthant σ).Pos y := fun _ ↦ one_pos
    have nn (X) := (h.affords X v hy.nn).nonneg
    have wt (X) := ib.continues (h.trusted X v) C
    have := C.dense.nhdsWithin_neBot z
    have tu : Tendsto id (𝓝[Set.range C.inc] z) (𝓝 z) := tendsto_id.mono_left nhdsWithin_le_nhds
    let f := fun w ↦ p.wide i j e C (MarkCH.inject C.rep x w)
    have cm : Continuous f := continuous_pi fun X ↦ (wt X).continuous x
    obtain ⟨c, hc, b⟩ := ib.wide_bound x T
    have hz : ic y ∈ (orthant σ).tube := by simpa [mem_tube]
    refine ((hf _ hz (c * (‖z‖ + 1))).mem_of_tendsto ((cm.tendsto z).comp tu) ?_).1
    filter_upwards [tu.norm.eventually_le_const (show ‖z‖ < ‖z‖ + 1 by linarith), self_mem_nhdsWithin]
    rintro _ hn ⟨n, rfl⟩
    have eq : f (C.inc n) = p.income i j e (MarkCH.inject _ x n) :=
      funext fun X ↦ (wt X).inject x _
    refine ⟨show f (C.inc n) ∈ F from eq.symm ▸ h.fromFog v hf earn st _, fun X ↦ ?_⟩
    refine (b (h.trusted X v) (h.affords X v hy.nn) one_pos (fun _ ↦ le_rfl)
      C (C.inc n)).trans ?_
    rw [one_pow, div_one, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hc) (nn X)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
