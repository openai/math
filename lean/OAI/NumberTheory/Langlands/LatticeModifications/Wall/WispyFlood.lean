module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Income
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Recall
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Pooling with continuous weights

Extension of Angle changes-of-venue for incomes to all weights.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory DG Lab WTProgram Filter _root_.Topology

private lemma closed_lip {E : Type*} [PseudoMetricSpace E] {I : Type*}
    (F : I → E → ℂ) (l : Filter I)
    (r : ℝ) (h : ∀ᶠ i in l, LipschitzWith r.toNNReal (F i))
    {f : E → ℂ} (c : Continuous f) :
    IsClosed {x | Tendsto (fun i => F i x) l (𝓝 (f x))} := by
  let s := {i | LipschitzWith r.toNNReal (F i)}
  have e := (subtype_coe_map_comap s l).trans (inf_eq_left.mpr (le_principal_iff.mpr h))
  rw [← e]
  simp only [tendsto_map'_iff]
  exact (LipschitzWith.uniformEquicontinuous (fun i : s => F i.1) _ (fun i =>
    i.property)).equicontinuous.isClosed_setOfPred_tendsto c

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
  [ChowPointAPI R.k] [ProperCancel (Space R.k)] [WTProgram R]
  {A : Ordnance S} {σ : Type} [Finite σ] {d : Dial S σ}
  {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
  (st : State A d i j e) (ib : InjectBound A d i j e)
  (C : Canvas A.D)
  {I : Type}

include ib

lemma WTProgram.InjectBound.tendsto_wide {l : Filter I}
    {μ : (A.alcove d).Stamp} {ν : I → (A.alcove d).Stamp}
    (t : (A.alcove d).Trusted μ)
    (T : Tariff) (m : ℝ) {y : σ → ℝ} {r : ℝ} (hr : 0 < r) (hy : ∀ u, r ≤ y u)
    (h : ∀ᶠ k in l, (A.alcove d).Trusted (ν k) ∧ (ν k).Affords T y m)
    (lim : ∀ β, Tendsto (fun k => run A d i j e (ν k) β) l
      (𝓝 (run A d i j e μ β))) (α) :
    Tendsto (fun k => wide A d i j e C (ν k) α) l (𝓝 (wide A d i j e C μ α)) := by
  induction α using WT.induction_inject C with
  | z => simp only [map_zero]; exact tendsto_const_nhds
  | add _ _ x y => simp only [map_add]; exact x.add y
  | smul _ _ x => simp only [map_smul]; exact x.const_smul _
  | g a x z =>
    induction z using C.dense.induction_on with
    | ih u =>
      rw [(ib.continues t C).inject]
      exact (lim _).congr' (h.mono fun _ hk => ((ib.continues hk.1 C).inject x u).symm)
    | hp =>
      obtain ⟨c, -, b⟩ := ib.wide_bound x T
      refine closed_lip _ l (c * m / r ^ j) ?_ ((ib.continues t C).continuous x)
      exact h.mono fun k hk => AddMonoidHomClass.lipschitz_of_bound
        (wide A d i j e C (ν k) ∘ₗ MarkCH.inject C.rep x) _ (b hk.1 hk.2 hr hy C)

namespace Ordnance.ChartBook.Bounty

include st
variable {T : Tariff}

lemma Carries.wide {V W : Venue (orthant σ)}
    {p : (A.alcove d).Bounty V} {q : (A.alcove d).Bounty W} {F : V.C ⟶ W.C}
    {u : ℝ} (h : Carries p q F u) (α) {T'}
    (v : V.Staffed) (w : W.Staffed) (a : p.Pays T) (b : q.Pays T') :
    F.collect u (q.wide i j e C α) = p.wide i j e C α := by
  funext X
  have eq : ((u⁻¹ : ℝ) : ℂ) • run A d i j e (q.stamp (F.h.obj X)) =
      run A d i j e (p.stamp X) :=
    LinearMap.ext fun z => congrFun (h.income st z v w a b) X
  have cont := ib.continues (a.trusted X v) C
  rw [← eq] at cont
  exact LinearMap.congr_fun (((ib.continues (b.trusted _ w) C).smul _).unique cont) α

variable [Price.InitialAPI] [BookLaw]
  {U : UFrame I} {V : I → Venue (orthant σ)}
  {p : ∀ k, (A.alcove d).Bounty (V k)}

lemma Fleet.tendsto_wide (h : Fleet U p T)
    (l : (Catalog.family U V).bup.pre.Obj) (α) :
    Tendsto (fun k => (p k).wide i j e C α (l.1 k)) U.f
      (𝓝 ((group U p).wide i j e C α ((Catalog.family U V).bup.ob l))) := by
  obtain ⟨m, b⟩ := l.2.mass
  have y := (orthant σ).unit_pos
  obtain ⟨r, hr, le⟩ : ∃ r : ℝ, 0 < r ∧ ∀ u, r ≤ (orthant σ).unit u := by
    cases isEmpty_or_nonempty σ
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨u, hu⟩ := Finite.exists_min (orthant σ).unit
      exact ⟨_, y u, hu⟩
  refine ib.tendsto_wide C (ν := fun k => (p k).stamp (l.1 k))
    (h.group_pays.trusted _ h.crew.mix) T m hr le ?_ (fun z =>
      h.tendsto_income st z (Iso.refl _)) α
  -- As in tendsto_income, representatives are uniformly affordable.
  filter_upwards [b,h.pays,h.crew.staffed] with k b h v
  have g := h.affords (l.1 k) v y.nn
  change ((1 : ℝ) • ((V k).P.fare _ (l.1 k))).m ≤ m at b
  rw [one_smul] at b
  exact ⟨h.trusted _ v, g.nn, g.nonneg.trans b,
    fun x _ _ _ c => (g.bound x c).trans
      (mul_le_mul_of_nonneg_left b (T.bill_nonneg _ c.pos.le))⟩

end Ordnance.ChartBook.Bounty
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
