module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice.Balance
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Detach
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stock

/-!
# Spire: auxiliary spread row, zero-cost unit bonus
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m n d : Machine D.P} {E F G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}

namespace Arc

abbrev spire (D : Arc M N) (A J : Shape) : Loom D.P (A.pair J) :=
  D.tabs (sndA A J) (fun _ => token)

variable (D)

abbrev turret (m : Machine D.P) (J : Shape) : Machine D.P :=
  (m.plus J).take (D.spire m.A J)

abbrev climb (m : Machine D.P) (J : Shape) : m.Emb (D.turret m J) :=
  (Machine.Emb.plus m J).trans (.take _ _)

variable {D}

def Stack.turret {p c} (s : D.Stack m p c) (J : Shape) :
    D.Stack (D.turret m J) (Sum.elim p (fun _ => true)) (Sum.elim c (fun _ => token)) :=
  (s.plus _).take (sndA ..) (fun _ => rfl) _ (by
    change ∀ i : m.A.pos ⊕ J.pos, _ ↔ _ ∨ ∃ j, Sum.inr j = i
    rintro (a|j) <;> simp)

variable (D) (A) (J : Shape)

lemma spire_queries :
    D.L.queries (D.spire A J) = M.pins Sum.inr := by
  refine Matrix.ext fun i j => ?_
  change D.L.query (D.tab token _) i () = _
  rw [D.query_tab]
  rfl

lemma spire_spread : D.L.AllSpread (D.spire A J) := fun _ => (D.staple_props _).1

lemma spire_bonus : D.L.bonuses (D.spire A J) = 1 :=
  Finset.prod_eq_one (fun _ _ => (D.staple_props token).2.2.1.trans (len_tUnit _))

lemma spire_len {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    D.paylen (D.spire A J) (fun _ => .inl (z • M.eye Unit)) = M.crop J.pos z := by
  classical
  have hr : Ripe M (z • M.eye Unit) := by
    refine ⟨M.pd_eye.smul hz,?_⟩
    simpa [sub_smul,M.eye_eq] using
      M.psd_eye (ι := Unit) |>.smul (sub_nonneg.mpr hz')
  refine (Shape.len_eval ..).trans ?_
  change (∏ _ : J.pos, len N (D.L.split (D.staple token).stamp _).code) = _
  rw [Finset.prod_const,D.meter.split (D.staple_props _).1 hr,
    (D.staple_props _).2.2.1, M.det_scalar ..]
  · rw [show len N token.val = 1 from len_tUnit _, mul_one,
      Fintype.card_unit,Nat.cast_one,mul_one,ModeAlg.crop,
      Real.rpow_mul_natCast hz.le, Finset.card_univ]
  · exact hz.le

lemma spire_fare {X} {z : ℝ} (hz : 0 < z)
    (e : M.resp X (M.pins Sum.inr) = (z • M.eye J.pos)) :
    D.L.fare (D.spire A J) X = M.crop J.pos z := by
  rw [D.jewel.fare_spread (D.spire_spread A J), D.spire_bonus,one_mul,D.spire_queries,e]
  · exact M.det_scalar _ hz.le
  · rw [D.spire_queries,e]
    exact M.pd_eye.smul hz

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
