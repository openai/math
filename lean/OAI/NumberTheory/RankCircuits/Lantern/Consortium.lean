module
public import OAI.NumberTheory.RankCircuits.Lantern.Projectionist
public import OAI.NumberTheory.RankCircuits.Lantern.Codon

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Playbill
open NSA ScaleSeq Ramp Growth

set_option synthInstance.maxSize 4096
variable {E : EC.Env} {I : Obj.{0}}

/-- Clip with brief recodings in the controlled case. -/
def Megaphone (b : Budget) (X : Packet E ⟶ᵢ I) (strong : Hy Bool)
    (cat : IPred (HPerm (Packet E))) (g : Program E) :=
  (∀ p, p ∈ cat → blind (g p)) ∨
  ∃ q : Radio.Dirt ⟶ᵢ HPerm (Packet E),
    (∀ d, Preserves X strong (q d) ∧ Brief b (q d)) ∧
    ∀ p, p ∈ cat → g p = control q

/-- Choose script briefly to get megaphones: frame index and scratch are also brief. -/
theorem negotiate (b : Budget) (incl : terseBudget ≤ b) (scale : b.q = QS 100000)
    (X : Packet E ⟶ᵢ I) (t : Terse I) (x : Terse X)
    (strong : Hy Bool)
    (cat : IPred (HPerm (Packet E))) (c : Brief b cat) (m : info (ISub cat) ≤ Q 40000) :
    ∃ g : HFin duration ⟶ᵢ Program E, Script X strong cat g ∧
      ∀ i, Megaphone b X strong cat (g i) := by
  obtain ⟨g,bg,h⟩ : ∃ g : HFin duration ⟶ᵢ Program E, Brief b g ∧ Script X strong cat g :=
    let w := booking X strong cat m
    ⟨★(Classical.choose w),by brief,★(Classical.choose_spec w)⟩
  refine ⟨g,h,fun i => ?_⟩
  have bi : Brief b i := by
    apply Brief.small (by brief)
    have l : info (HFin duration) ≤ duration := by
      standardize
      rw [Nat.card_fin]
      exact Real.log_le_self (by positivity)
    change b.q.Mod (info _)
    rw [scale]; trop [duration_small,info_nonneg (HFin duration)]
  rcases h.1 i with k | k
  · exact Or.inl k
  obtain ⟨q,bq,e,f⟩ : ∃ q : Radio.Dirt ⟶ᵢ HPerm (Packet E), Brief b q ∧
      (∀ d, Preserves X strong (q d)) ∧ ∀ p, p ∈ cat → g i p = control q :=
    ⟨★(Classical.choose k),by brief,★(Classical.choose_spec k)⟩
  refine Or.inr ⟨q,fun d => ⟨e d,?_⟩,f⟩
  have bd : Brief b d := by
    apply Brief.small (by brief)
    change b.q.Mod (info _)
    rw [scale,Radio.Dirt,info_pow_two]
    trop [hlog_two]
  brief

end OAI.NumberTheory.RankCircuits.Igneous.Playbill
