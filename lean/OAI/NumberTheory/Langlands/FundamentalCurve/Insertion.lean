module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveValid
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Inserting a secant by a diagonal passage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open Arith WireSys Filter

variable {B : Base} {I J : Type} {y : J} {T : Tower B} {U : UFrame I}

/-- Placement for an active or all-clear realization.
In the active case the marked axis stays put; all others are going early. -/
structure Early (T : Tower B) (z : I → J → T.Z) (l : Filter I) (mark : Option J) :
    Prop where
  escapes : T.Escapes z l
  tendsto (j : J) (hj : mark ≠ some j) :
    Tendsto (fun i => (z i j).1.toAdd) l atBot
  here (y : J) (hy : mark = some y) (i : I) : z i y = 1

variable [B.R.NeutralTensor] [Finite J]

/-- Type shorthand for embeddings of the product into the generic system
in another arithmetic. -/
abbrev EmbedsAt (T : Tower B) (J : Type) [Finite J] (B' : Base)
    (m : Map B.R B'.R) :=
  (T.prod J).Emb (B'.R.wireOver (B.R.nInclT.seq m.bundleT))

@[instance_reducible] def EmbedsAt.realization {B' : Base} [B'.R.NeutralTensor]
    {m : Map B.R B'.R} (f : T.EmbedsAt J B' m) : T.Realization J where
  base := B'
  m := m
  emb := f

@[instance_reducible] def Realization.active (e : T.Realization J) (y : J) :
    T.Active y := ⟨e⟩


/-- A realization reads the secant through diagonal bridges.
The second field is a direct axis-only formulation. -/
structure Realization.Reads (e : T.Realization J) (z : I → J → T.Z)
    {p : Passage U (fun _ => B.R) e.R} (d : Diagonal p e.m) : Prop where
  cut {S : WireSys B.R.N} {Q : UL U (fun _ => T.unary) S}
    {f : (T.prod J).Emb S} (hf : T.IsSecant z Q f)
    {X} {q : (T.prod J).pred X} {r : I → T.unary.pred X}
    (hr : Q.cls r = f q) :
      (d.bridge (B.R.ofN X)).Cut (fun i => (r i).val) (e.cut q)
  axis (j : J) {X} (q : T.unary.pred X) :
    (d.bridge (B.R.ofN X)).Cut (fun i => (T.D.action.act (z i j) q).val)
      (e.cut (T.axis j q))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Tower ArithmeticIntersections Arith

/-- Insertion theorem (part of active realizations). -/
class InsertionAPI : Prop where
  insert {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    {I J : Type} [Finite J] {U : UFrame I} [U.CI]
    {z : I → J → T.Z} {mark : Option J} (hz : T.Early z U.f mark)
    {B' : Base} [B'.Valid] [B'.R.NeutralTensor] {m : Map B.R B'.R}
    {p : Passage U (fun _ => B.R) B'.R} [p.T.IsDense]
    (d : Diagonal p m) (hm : B.Preserves B' m) :
    ∃ f : T.EmbedsAt J B' m, f.realization.Reads z d ∧
      (∀ y, mark = some y → (f.realization.active y).Valid) ∧
      (mark = none → f.realization.AllClear)
  active {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    {I J : Type} [Finite J] {U : UFrame I} [U.CI]
    {z : I → J → T.Z} {y : J} (hz : T.Early z U.f (some y)) :
    ∃ (e : T.Active y) (r : Base.Relay U (fun _ => B) e.base) (d : Diagonal r.p e.m),
      e.Valid ∧ r.p.T.IsDense ∧ e.Reads z d

theorem Tower.Early.active [InsertionAPI]
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    {I J : Type} [Finite J] {U : UFrame I} [U.CI]
    {z : I → J → T.Z} {y : J} (hz : T.Early z U.f (some y)) :
    ∃ (e : T.Active y) (r : Base.Relay U (fun _ => B) e.base) (d : Diagonal r.p e.m),
      e.Valid ∧ r.p.T.IsDense ∧ e.Reads z d :=
  InsertionAPI.active hz

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Filter

variable {B : Base} (T : Tower B) {I J : Type} {l : Filter I}

theorem early_of_offsets (mark : Option J)
    (v : J → ℝ) (inj : Function.Injective v)
    (hv : ∀ j, mark ≠ some j → 0 < v j)
    (h0 : ∀ j, mark = some j → v j = 0)
    {t : I → ℝ} (ht : Tendsto t l atTop) :
    T.Early (fun i j => (Multiplicative.ofAdd (- (v j * t i)),1)) l mark where
  escapes j k ne := by
    change Tendsto (fun i => |- (v j * t i) - - (v k * t i)|) _ _
    have h : 0 < |v k - v j| := abs_pos.mpr (sub_ne_zero.mpr (inj.ne ne.symm))
    apply (ht.const_mul_atTop h).congr'
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with i hi
    rw [neg_sub_neg, ← sub_mul, abs_mul, abs_of_nonneg hi]
  tendsto j hj := tendsto_neg_atTop_atBot.comp (ht.const_mul_atTop (hv j hj))
  here j hj i := Prod.ext (by simp [h0 j hj]) rfl


theorem exists_early [Finite J] (mark : Option J)
    {t : I → ℝ} (ht : Tendsto t l atTop) :
    ∃ z, T.Early z l mark := by
  classical
  obtain ⟨e,he⟩ := (inferInstance : Countable J).exists_injective_nat
  let v (j : J) : ℝ := if mark = some j then 0 else (e j : ℝ) + 1
  have hinj : Function.Injective v := by
    intro j k h
    simp only [v] at h
    split_ifs at h with hj hk hk
    · exact Option.some.inj (hj.symm.trans hk)
    · exact ((show (e k : ℝ) + 1 ≠ 0 by positivity) h.symm).elim
    · exact ((show (e j : ℝ) + 1 ≠ 0 by positivity) h).elim
    · exact he (Nat.cast_injective (add_right_cancel h))
  have hv : ∀ j, mark ≠ some j → 0 < v j := by
    intro j hj
    simpa [v,hj] using (show 0 < (e j : ℝ) + 1 by positivity)
  exact ⟨_, T.early_of_offsets mark v hinj hv (fun _ hj => ite_eq_left hj) ht⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
