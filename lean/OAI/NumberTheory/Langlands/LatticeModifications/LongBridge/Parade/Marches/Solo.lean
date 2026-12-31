module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Parade.Marches.Standard
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Orbit
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Team

import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyBasic
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-! Leaf focuses the cash assembly. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Parade
open PIT Rees Pane

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Machine I} {p : Lamps B} {d : WheelDial U p}
variable {V : Type} {E : V → V → Type} {A : Type} [GeneralizedBooleanAlgebra A]
  {μ : A → ℝ} {Ω : A}

variable {P : Parade E A d} {h : ℚ} {a : A}

namespace Marches
variable (m : P.Marches μ Ω h)
variable [(wheel U p).U.CI] [Strike]
include m

lemma quota (j : Steps h) (v) :
    ∃ r, Assembly Ω ((P.chest v).K0 j) (fun a => μ a * r) ((P.chest v).beta Ω j) := by
  obtain ⟨_,ok,view⟩ := (m.ready v j).prism_ready.view
  have ci : U.CI := ‹(wheel U p).U.CI›
  have z := Strike.assembly ci ok (m.live v) view Ω
  simp only [mul_assoc] at z
  exact ⟨_,z⟩

lemma broadcast (j : Steps h) {l : P.lane} (hl : Leaf a j l) :
    ∃ f : l.ratio.Hom (P.roll Ω h j), ∀ v,
      len _ (l.ratio.obj v) = len _ ((P.chest v).K0 j a).quot ∧
      ((P.chest v).beta Ω j a).range ≤ (f.app v).range := by
  obtain ⟨q,w⟩ := m.stamp j hl
  have k (v) : (q.app v).ker ≤ ((P.chest v).beta Ω j a).ker :=
    (w v).2.le.trans ((m.quota j v).choose_spec.kill a)
  choose f hf using fun v => (w v).1.exists_desc _ (k v)
  have natural {v w'} (e : E v w') :
      l.ratio.map e ≫ₐ f w' = f v ≫ₐ (P.roll Ω h j).map e := by
    rw [← (w v).1.cancel, ← Mor.seq_assoc, ← q.natural, Mor.seq_assoc, hf,
      ← Mor.seq_assoc, hf]
    exact m.natural e j a
  refine ⟨⟨f,natural⟩, fun v => ⟨?_,?_⟩⟩
  · rw [← (w v).2, ← Length.rk_eq_quot_ker, Length.rk_epic _ (w v).1]
  · rw [← hf]
    exact Mor.range_seq_le ..

open Filter
open scoped Topology

lemma flash (s : Scope μ Ω) (n : ℕ) (j : Steps h)
    (l : (p : s.P) → s.R.M (n,p) → P.lane)
    (hl : ∀ p r, Leaf (s.cell r) j (l p r)) :
    Focus s.V (P.roll Ω h) j (fun p => team fun r => (l p r).ratio) := by
  choose f hf using fun p r => m.broadcast j (hl p r)
  let ℓ := len (till U p).C
  refine Leashed.focus ⟨fun p v => ?_⟩ (fun p => teamDesc (f p)) (fun v => ?_)
  · obtain ⟨c,t⟩ := m.quota j v
    let := Fintype.ofFinite (s.R.M (n,p))
    change ℓ (bipro _) ≤ ℓ ((P.chest v).delta Ω j)
    rw [Length.apply_bipro, t.attains, ← s.sum_mass (n,p), Finset.sum_mul]
    exact Finset.sum_le_sum fun r _ => (hf p r v).1.le.trans (t.bound _)
  obtain ⟨c,t⟩ := m.quota j v
  have : U.CI := ‹(wheel U p).U.CI›
  let : LengthComplete (till U p).C :=
    inferInstanceAs (LengthComplete (resin U (bulbs p)).cat)
  have leg : Tendsto (fun p => ℓ.rk (t.leg (s.part n p)))
      s.V.f (𝓝 (ℓ ((P.roll Ω h j).obj v))) := by
    rw [show ℓ ((P.roll Ω h j).obj v) = _ from t.attains]
    exact t.tendsto_leg_rk.comp (s.fine n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le leg tendsto_const_nhds (fun p => ?_)
    (fun p => ℓ.rk_le_tgt _)
  refine ℓ.rk_le_of_range_le (t.leg_range_le fun x hx => ?_)
  by_cases pos : 0 < μ x
  · let r : s.R.M (n,p) := ⟨x, Finset.mem_filter.mpr ⟨hx,pos⟩⟩
    refine (hf p r v).2.trans ?_
    change _ ≤ (bipro.desc fun i => (f p i).app v).range
    exact (congrArg Mor.range (bipro.incl_desc (fun i => (f p i).app v) r)).ge.trans
      (Mor.range_seq_le ..)
  · have k := ℓ.rk_le_of_ker_le ((Sb.ker_proj ((P.chest v).K0 j x)).le.trans (t.kill x))
    rw [Length.rk_proj] at k
    have z := k.trans (t.bound x)
    rw [(not_lt.mp pos).antisymm (s.nonneg x), zero_mul] at z
    rw [Measured.faithful.rk_eq_zero.mp (z.antisymm (ℓ.rk_nonneg _)), Mor.range_zero]
    exact bot_le

end Marches
end Parade
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
