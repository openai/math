module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductCompactAPI
import OAI.NumberTheory.Langlands.LieQuotient.OpenKernel

/-!
# Levels capturing invariants
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

variable (T)

open Classical in
/-- Single-axis fiber inclusion. -/
def fiberHere (j : J) : T.K →ₜ* (J → T.K) where
  toFun k i := if i = j then k else 1
  map_one' := funext fun i => by simp
  map_mul' k l := funext fun i => by by_cases e : i = j <;> simp [e]
  continuous_toFun := continuous_pi fun i => by
    by_cases e : i = j
    · simpa only [ite_eq_left e] using continuous_id' (X := T.K)
    · simp only [ite_eq_right e]; exact continuous_const

omit [B.R.NeutralTensor] [Finite J] in
theorem fiberIn_here (j : J) (k : T.K) :
    T.fiberIn J (T.fiberHere j k) = T.here j (1,k) := by
  classical
  funext i
  change ((1,if i = j then k else 1) : T.Z) = if i = j then (1,k) else 1
  split <;> rfl

variable (H : Subgroup (J → T.K)) (h : IsOpen (H : Set (J → T.K)))

theorem compactFix_stage (s : Set H) (L : J → T.Level)
    (hs : ∀ j, ∀ k ∈ (L j).kernel, ∃ x ∈ s, x.val = T.fiberHere j k) :
    (T.compactAct H).fix s ≤ T.stages L := by
  intro X p hp
  refine T.mem_stages.mpr fun j => T.mem_stage.mpr fun k hk => ?_
  obtain ⟨x,hx,eq⟩ := hs j k hk
  rw [actAt_eq, ← fiberIn_here, ← eq]
  exact hp x hx

include h

theorem compactFix_finite :
    ∃ q : J → LieQuotient T.K, (∀ j, Finite (q j).G) ∧
      T.compactFix H ≤ T.stages (fun j => .lie (q j)) := by
  choose q hq he using fun j => LieQuotient.finite_kernel
    (H.comap (T.fiberHere j).toMonoidHom) (h.preimage (T.fiberHere j).continuous)
  exact ⟨q,hq,T.compactFix_stage _ _ _ (fun j _ hk => ⟨⟨_,he j hk⟩,trivial,rfl⟩)⟩

theorem compactFix_lie {G : Type} [Group G] [TopologicalSpace G] [IsLie G]
    (φ : H →ₜ* G) :
    ∃ q : J → LieQuotient T.K,
      (T.compactAct H).fix φ.ker ≤ T.stages (fun j => .lie (q j)) := by
  choose q hq using fun j => LieQuotient.kernel_open (T.fiberHere j) H h φ
  exact ⟨q,T.compactFix_stage _ _ _ hq⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
