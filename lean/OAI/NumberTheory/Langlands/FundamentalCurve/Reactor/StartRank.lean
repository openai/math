module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Machine
import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Strat

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


namespace Launch

variable {s : Scene} (v : s.Valid) {b : Incidence s.Z.obj} {f : Flights s.L.obj}
    (l : Launch s.iZ s.x b f)

include v l

lemma full k : f.H k ⊔ s.z = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  have u := rk_sup_add_rk_inf (f.H k) (s.iZ ⊤)
  rw [l.infH,l.rkH] at u
  rw [← v.sup,rank_sep v.double.dis]
  change rk (s.iX ⊤) + rk (s.iZ ⊤) ≤ _
  change _ = rk (s.iX ⊤) + _ + _ at u
  linarith

lemma ker {j k} (h : Edge j k) :
    rk (f.H k ⊓ s.x) ≤ rk s.x + rk (b.T j k ⊓ b.P j) - rk (b.P j) := by
  let Q := f.G j ⊔ f.H k ⊓ s.x
  let P := s.iZ (b.P j)
  have d : Disjoint (f.G j) (f.H k) := disjoint_iff.mpr (l.inter h)
  have a : rk Q = rk P + rk (f.H k ⊓ s.x) :=
    (rank_sep (d.mono_right inf_le_left)).trans (by rw [l.rkG])
  have c : Q ⊓ P ≤ s.iZ (b.T j k ⊓ b.P j) := by
    rw [v.embZ.inf,← l.crossing h]
    exact le_inf (le_inf (inf_le_right.trans (v.embZ.mono le_top))
      (inf_le_left.trans (sup_le_sup le_rfl inf_le_left))) inf_le_right
  have e : Q ⊔ P ≤ s.x ⊔ P :=
    sup_le (sup_le (l.leG j) (inf_le_right.trans le_sup_left)) le_sup_right
  rw [← v.embZ.rank (_ ⊓ _), ← v.embZ.rank (b.P j)]
  have rr : rk (s.x ⊔ P) = rk s.x + rk P := rank_sep (v.double.disj _ _)
  change _ ≤ _ + _ - rk P
  linarith [rk_sup_add_rk_inf Q P, rk_mono e, rk_mono c]

end Launch

namespace Machine

variable {I : Type} {U : UFrame I} {β cost : ℝ} {σ : Bool}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → Pay}


variable (m : Machine U β σ μ h cost)

lemma arrive_rank (x : ∀ i, (m.S i).Z.obj) :
    Tendsto (fun i => m.s i * rk (x i)) U.f (𝓝 (rk (arrive m.q x))) := by
  apply (m.q.tendsto_rk (fun i => (m.S i).gr (x i))).congr
  intro i
  exact congrArg (m.s i * ·) (Strat.rank (m.S i).F (x i))

lemma arrive_mono : Monotone (arrive m.q) :=
  fun _ _ e => m.q.mono (.of_forall fun i => Strat.mono _ (e i))

lemma rank_x :
    Tendsto (fun i => m.s i * rk (m.S i).x) U.f (𝓝 (μ.real univ)) :=
  m.rank.congr fun i => congrArg (m.s i * ·) ((m.valid i).embX.rank ⊤).symm

lemma ker k :
    Tendsto (fun i => m.s i * rk ((m.f i).H k ⊓ (m.S i).x)) U.f (𝓝 0) := by
  let P i := (m.b i).P false
  let T i := (m.b i).T false k
  have e : Edge false k := Or.inl rfl
  have c : arrive m.q (T ⊓ P) ≤ arrive m.q T ⊓ arrive m.q P :=
    le_inf (m.arrive_mono inf_le_left) (m.arrive_mono inf_le_right)
  obtain ⟨_,l,_⟩ := m.landed.edge e
  have hh : rk (arrive m.q (T ⊓ P)) ≤ rk (arrive m.q P) - μ.real univ :=
    (rk_mono c).trans_eq l.ker
  rw [tendsto_order]
  constructor
  · exact fun _ ha => .of_forall fun i =>
      ha.trans_le (mul_nonneg (m.pos i).le (rk_nonneg _))
  intro a ha
  filter_upwards [((m.rank_x.add (m.arrive_rank (T ⊓ P))).sub
    (m.arrive_rank P)).eventually (gt_mem_nhds (show _ < a by linarith))]
    with i hi
  rw [← mul_add,← mul_sub] at hi
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left ((m.launch i).ker (m.valid i) e) (m.pos i).le) hi

end Machine
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
