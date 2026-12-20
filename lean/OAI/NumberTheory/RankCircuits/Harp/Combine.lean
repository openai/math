/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Packing
public import OAI.NumberTheory.RankCircuits.Harp.Distance

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Harp.Pool

open EC Igneous NSA Growth

variable {E : Env} {I A : Obj.{0}} {g : Scale} (P : Pool E I)

@[internal] def gram [HFinite A] (a : QPack E I A) (c : A ⟶ᵢ ℝˢ) (b : Tile) (i j : I) :=
  hsum fun z => c z * (P.shape (a z) b i * P.shape (a z) b j)

/-- Bundle cost-side legality requirements in a combination. -/
structure Combo (g : Scale) (a : QPack E I A) (c : A ⟶ᵢ ℝˢ) : Prop where
  small : g.Small A
  valid (z) : P.Valid g (a z)
  mod (z) : g.Mod (c z)
  nonneg (z) : 0 ≤ c z

/-- Scale raw gram by axis price units and degree (2) per step. -/
@[internal,trop_unfold] def rawScale (w : ℝˢ) (a : QPack E I A) (b i j) :=
  2 * (P.factor w i * P.factor w j) * rawGram a b i j

@[internal] def spans (w : ℝˢ) (a : QPack E I A) : A ⟶ᵢ ℝˢ :=
  opack fun z => span w (a z)

/-- Pay by a repeated query's total length. -/
@[internal] def volumes (w : ℝˢ) (a : QPack E I A) (k : Counts A) : A ⟶ᵢ ℝˢ :=
  opack fun z => (k z : ℝˢ) * span w (a z)

@[simp] theorem spans_apply (w : ℝˢ) (a : QPack E I A) (z) :
    spans w a z = span w (a z) := by standardize; rfl

@[simp] theorem volumes_apply (w : ℝˢ) (a : QPack E I A) (k z) :
    volumes w a k z = (k z : ℝˢ) * span w (a z) := by standardize; rfl

variable {P}

private theorem point {w : ℝˢ} (hw : 0 < w) {u : Query E I} (hu : 0 < u.rate) (b i j) :
    2 * (P.factor w i * P.factor w j) * ((u.vec b i : ℝˢ) * u.vec b j) =
      span w u * (P.shape u b i * P.shape u b j) := by
  have eq (x : ℝˢ) (h : 0 < x) : hsqrt x ^ 2 = x := by standardize with h; exact Real.sq_sqrt h.le
  rw [shape,shape,factor,factor,factor,factor]
  have e : span w u = 2 * hsqrt u.rate ^ 2 / hsqrt w ^ 2 := by rw [eq _ hu,eq _ hw]; rfl
  rw [e]
  have sw : hsqrt w ≠ 0 := by trop
  have su : hsqrt u.rate ≠ 0 := by trop
  field_simp

variable [HFinite A] {w : ℝˢ} {a : QPack E I A}

theorem rawScale_eq (hw : 0 < w) (h : ∀ z, P.Valid g (a z)) (b i j) :
    P.rawScale w a b i j = P.gram a (spans w a) b i j := by
  rw [rawScale,rawGram_eq]
  unfold gram
  rw [show (fun z => spans w a z * (P.shape (a z) b i * P.shape (a z) b j)) =
    (fun z => (2 * (P.factor w i * P.factor w j)) * ((Query.vec (a z) b i : ℝˢ) * Query.vec (a z) b j))
    from funext fun z => by rw [spans_apply]; exact (point hw (h z).fine.1 b i j).symm]
  standardize
  rw [FMeasure.eval_mul]

private theorem hsum_reps_fn [Testable A] (k : Counts A) (f : A → ℝˢ) (lf : Legal f) :
    hsum (fun p : Reps k => f (Reps.index p)) = hsum (fun i => (k i : ℝˢ) * f i) := by
  obtain ⟨a',rfl⟩ := lf.internal
  exact hsum_reps k a'

theorem repeat_gram [Testable A] (hw : 0 < w) (h : ∀ z, P.Valid g (a z)) (k : Counts A) (b i j) :
    P.rawScale w (repeatBy k a) b i j = P.gram a (volumes w a k) b i j := by
  rw [rawScale_eq (g:=g) hw (fun z => by rw [repeatBy_apply]; exact h _)]
  simp only [gram,spans_apply,repeatBy_apply,volumes_apply,mul_assoc]
  exact hsum_reps_fn k (fun z =>
    span w (a z) * (P.shape (a z) b i * P.shape (a z) b j)) (by legal)

theorem gram_congr {c c' : A ⟶ᵢ ℝˢ} (small : g.Small A)
    (h : ∀ z, P.Valid g (a z)) (e : ∀ z, c z =ₐ[g.v] c' z) (b i j) :
    P.gram a c b i j =ₐ[g.v] P.gram a c' b i j := by
  let := small
  unfold gram hsum hsumOn
  apply heval_aeq
  · exact g.mod_mass _
  · legal
  · legal
  intro z _
  exact (e z).mul_right ((h z).mod b i |>.mul ((h z).mod b j))

end OAI.NumberTheory.RankCircuits.Harp.Pool
