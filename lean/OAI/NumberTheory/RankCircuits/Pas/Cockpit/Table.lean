/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Permit
public import OAI.NumberTheory.RankCircuits.Pas.Rhythm.Tag
import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square.Params
open NSA Growth Classical Pas

variable {z : Params} {p : HPrime} {A B : z.localMat p}

namespace OkLocal

lemma zero : z.OkLocal (0 : z.localMat p) := by standardize; intros; simp

lemma one : z.OkLocal (1 : z.localMat p) := by
  standardize
  intro v σ i j
  simp [Matrix.one_apply]; split <;> simp

lemma neg (ha : z.OkLocal A) : z.OkLocal (-A) := by
  standardize with ha
  intro v σ i j
  simpa using ha v σ i j

lemma add (ha : z.OkLocal A) (hb : z.OkLocal B) : z.OkLocal (A+B) := by
  standardize with ha hb
  intro v σ i j
  simp only [Pi.add_apply,Matrix.add_apply,map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha ..) (hb ..))

lemma sub (ha : z.OkLocal A) (hb : z.OkLocal B) : z.OkLocal (A-B) := by
  rw [show A-B=A+(-B) by standardize; exact sub_eq_add_neg _ _]
  exact ha.add hb.neg

lemma mul (ha : z.OkLocal A) (hb : z.OkLocal B) : z.OkLocal (A*B) := by
  have f := z.finite
  standardize with f ha hb
  intro v σ i j
  let := @Fintype.ofFinite _ f
  simp only [Pi.mul_apply,Matrix.mul_apply,map_sum,map_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro _ _
  rw [norm_mul]
  exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (ha ..) (norm_nonneg _) (hb ..)

lemma depth (e : ℕˢ) : z.OkLocal (z.vertical p (z.powMat p e)) :=
  z.okLocal_vertical.mpr ((z.ok_powMat p e).integralAt p)

end OkLocal

lemma table_assoc (A B C : z.localMat p) : A*B*C = A*(B*C) := by
  have f := z.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  exact mul_assoc ..

@[internal] def UnitLocal (z : Params) {p} (A : z.localMat p) : Prop :=
  z.OkLocal A ∧ ∃ B, z.OkLocal B ∧ A * B = 1

@[legal] theorem legal_UnitLocal : Legal (@UnitLocal z) := by
  legal_intro J p hp A hA
  obtain ⟨p,rfl⟩ := hp.internal
  obtain ⟨A,k,rfl⟩ := hA.asLegal.sections
  apply (plot_prop _).mpr
  unfold IsPredicate
  standardize
  exact ⟨_,fun _ => Iff.rfl⟩

lemma UnitLocal.one : z.UnitLocal (1 : z.localMat p) :=
  ⟨.one, _, .one, z.one_mulL 1⟩

lemma UnitLocal.mul (ha : z.UnitLocal A) (hb : z.UnitLocal B) : z.UnitLocal (A*B) := by
  obtain ⟨ha,_,ha',ea⟩ := ha
  obtain ⟨hb,_,hb',eb⟩ := hb
  exact ⟨ha.mul hb, _, hb'.mul ha', by rw [table_assoc,← table_assoc B,eb,z.one_mulL,ea]⟩


variable (z) (j : ℤˢ)

/-- Read coefficients `j` tags lower in frequency (`p^(-j)`). -/
@[internal] def retag (z : Params) (j : ℤˢ) {p} (A : z.localMat p) : z.localMat p :=
  ★(fun v σ => A v (tag v j σ))

lemma retag_asHigh (e : ℕˢ) (A : z.localMat p) (v σ) :
    z.retag (-(e:ℤˢ)) A v σ = A v (z.k.asHigh v e σ) := by standardize; beta_reduce; rw [tag_raise]

lemma retag_add_tag (i j : ℤˢ) (A : z.localMat p) :
    z.retag (i+j) A = z.retag i (z.retag j A) := by
  standardize; funext v σ
  rw [add_comm i, tag_add]

lemma retag_zero_tag (A : z.localMat p) : z.retag 0 A = A := by
  standardize; funext v σ; rw [tag_zero]

lemma retag_vertical (A : z.mat) : z.retag j (z.vertical p A) = z.vertical p A := by standardize; rfl

lemma retag_one : z.retag j (1 : z.localMat p) = 1 := by standardize; rfl

lemma retag_add (A B : z.localMat p) :
    z.retag j (A+B) = z.retag j A + z.retag j B := by standardize; rfl

lemma retag_mul (A B : z.localMat p) :
    z.retag j (A*B) = z.retag j A * z.retag j B := by standardize; rfl


variable {z} [PlaceAPI]

lemma OkLocal.retag (ha : z.OkLocal A) : z.OkLocal (z.retag j A) := by
  standardize with ha
  intro v σ i k
  rw [← verticalAt_apply, ← same_tag _ j, verticalAt_apply]
  exact ha ..

lemma UnitLocal.retag (ha : z.UnitLocal A) : z.UnitLocal (z.retag j A) := by
  obtain ⟨ha,B,hb,e⟩ := ha
  exact ⟨ha.retag _, _, hb.retag j, by rw [← z.retag_mul,e,z.retag_one]⟩

end OAI.NumberTheory.RankCircuits.Square.Params
