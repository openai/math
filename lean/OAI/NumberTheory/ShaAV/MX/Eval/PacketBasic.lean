module

public import OAI.NumberTheory.ShaAV.MX.Eval.Packet
public import OAI.NumberTheory.ShaAV.MX.Eval.Basic

/-!
# Packet API
-/

public section
noncomputable section

namespace SAV.MX

open MvPowerSeries hiding X

variable (X : AV) (b : X.ι → ℂ) (l J : ℕ) {σ τ : Type*}

lemma frameEval_subst (t : X.Arc σ) (f : X → ℂ)
    {a : σ → MvPowerSeries τ ℂ} (ha : HasSubst a) :
    frameEval X b l J (t.subst a) f = subst a (frameEval X b l J t f) := by
  rw [t.subst_eq_map ha, frameEval_map, substAlgHom_apply]

lemma frameEval_rename (t : X.Arc σ) (f : X → ℂ)
    (a : σ → τ) [Filter.TendstoCofinite a] :
    frameEval X b l J (t.rename a) f = rename a (frameEval X b l J t f) :=
  frameEval_map X b l J t (rename a) f

private lemma subst_add (t u : X.Arc σ) (a : σ → MvPowerSeries τ ℂ) :
    (t + u).subst a = t.subst a + u.subst a :=
  t.add_map u _

variable [NNData] [Finite σ] [Finite τ]

@[simp] lemma packetPoint_base (x : X) : (packetPoint X l x).base = x := by
  simp [packetPoint]

@[simp] lemma pathPoint_base (t : X.Arc σ) : (pathPoint X l t).base = t.base := by
  simp [pathPoint]

lemma pathPoint_lift (x : X) :
    pathPoint X l (X.lift x : X.Arc σ) =
      (packetPoint X l x).rename Sum.inr := by
  simp [pathPoint, packetPoint, PV.Inf.rename]

lemma pathPacket_lift (x : X) (f : X → ℂ) :
    pathPacket X b l J (X.lift x : X.Arc σ) f =
      map C (packet X b l J x f) := by
  rw [pathPacket, packet, pathPoint_lift, frameEval_rename, curry_rename_inr]

lemma pathPacket_constantCoeff (t : X.Arc σ) (f : X → ℂ) :
    map constantCoeff (pathPacket X b l J t f) =
      packet X b l J t.base f := by
  rw [pathPacket, packet, ← subst_zero_inl]
  have hs : HasSubst (Sum.elim (fun _ : σ => 0)
      (MvPowerSeries.X : Fin X.g → MvPowerSeries (Fin X.g) ℂ)) :=
    hasSubst_of_constantCoeff_zero (by rintro (_|_) <;> simp)
  rw [← frameEval_subst _ _ _ _ _ _ hs, pathPoint, packetPoint, subst_add,
    PV.Inf.subst_rename _ _ hs, PV.Inf.subst_rename _ _ hs]
  change frameEval X b l J (t.subst 0 + (X.param.inc l).subst MvPowerSeries.X) f = _
  rw [t.subst_zero, PV.Inf.subst_X]

lemma pathPoint_subst (t : X.Arc σ)
    {a : σ → MvPowerSeries τ ℂ} (ha : ∀ i, constantCoeff (a i) = 0) :
    pathPoint X l (t.subst a) =
      (pathPoint X l t).subst (extendInl (Fin X.g) a) := by
  have hs := hasSubst_of_constantCoeff_zero (cc_extendInl (τ := Fin X.g) ha)
  rw [pathPoint, pathPoint, subst_add, PV.Inf.subst_rename _ _ hs,
    PV.Inf.subst_rename _ _ hs,
    t.rename_subst _ (hasSubst_of_constantCoeff_zero ha), PV.Inf.rename_eq_subst]
  rfl

lemma pathPacket_subst (t : X.Arc σ) (f : X → ℂ)
    {a : σ → MvPowerSeries τ ℂ} (ha : ∀ i, constantCoeff (a i) = 0) :
    pathPacket X b l J (t.subst a) f =
      map (substAlgHom (hasSubst_of_constantCoeff_zero ha)).toRingHom
        (pathPacket X b l J t f) := by
  have hs := hasSubst_of_constantCoeff_zero (cc_extendInl (τ := Fin X.g) ha)
  rw [pathPacket, pathPacket, pathPoint_subst _ _ _ ha,
    frameEval_subst _ _ _ _ _ _ hs, curry_subst_extendInl ha]

variable {ι κ : Type}

section

variable (N : ℕ) (g : ι → X) (x : X)
variable (t : X.Arc σ) (f : κ → X → ℂ) (i : ι × Taylor.idx X.wt N) (c : κ)

lemma staticEval_apply :
    staticEval X b l J N g x f i c =
      coeff i.2.val (packet X b l J (g i.1 + x) (f c)) := rfl

lemma pathEval_apply :
    pathEval X b l J N g x t f i c =
      coeff i.2.val (pathPacket X b l J (X.lift (g i.1 + x) + t) (f c)) := rfl

lemma pathEval_zero :
    pathEval X b l J N g x (0 : X.Arc σ) f i c =
      C (staticEval X b l J N g x f i c) := by
  rw [pathEval_apply, staticEval_apply, add_zero, pathPacket_lift, coeff_map]

lemma constantCoeff_pathEval (ht : t.base = 0) :
    constantCoeff (pathEval X b l J N g x t f i c) =
      staticEval X b l J N g x f i c := by
  rw [pathEval_apply, staticEval_apply, ← coeff_map, pathPacket_constantCoeff,
    PV.Inf.base_add, PV.lift_base, ht, add_zero]

lemma pathEval_subst
    {a : σ → MvPowerSeries τ ℂ} (ha : ∀ i, constantCoeff (a i) = 0) :
    pathEval X b l J N g x (t.subst a) f i c =
      subst a (pathEval X b l J N g x t f i c) := by
  have h : X.lift (g i.1 + x) + t.subst a = (X.lift (g i.1 + x) + t).subst a := by
    rw [subst_add, PV.Inf.subst_lift]
  rw [pathEval_apply, pathEval_apply, h, pathPacket_subst _ _ _ _ _ _ ha, coeff_map]
  exact substAlgHom_apply _ _

end

variable (m n : ℕ)

lemma atomEval_apply (N : ℕ) (g : ι → X) (x : X) (i a) :
    atomEval X b l m n N g x i a =
      coeff i.2.val (packet X b l (m+n) (g i.1 + x) (atom X l m n a)) := rfl

section

variable [X.Standard]
variable (A : Matrix (Atom X l m n) κ ℂ)

lemma packet_columns (x : X) (c : κ) :
    packet X b l (m+n) x (columns X A c) =
      ∑ a, A a c • packet X b l (m+n) x (atom X l m n a) :=
  frameEval_columns ..

lemma pathPacket_columns (t : X.Arc σ) (c : κ) :
    pathPacket X b l (m+n) t (columns X A c) =
      ∑ a, A a c • pathPacket X b l (m+n) t (atom X l m n a) := by
  simp only [pathPacket, frameEval_columns, map_sum, map_smul]

lemma staticEval_columns (N : ℕ) (g : ι → X) (x : X) :
    staticEval X b l (m+n) N g x (columns X A) =
      atomEval X b l m n N g x * A := by
  ext i c
  rw [staticEval_apply, packet_columns, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, atomEval_apply, smul_eq_mul, mul_comm]

lemma coeff_pathPacket_columns (t : X.Arc σ) (c : κ)
    (d : Fin X.g →₀ ℕ) (k : σ →₀ ℕ) :
    coeff k (coeff d (pathPacket X b l (m+n) t (columns X A c))) =
      ∑ a, A a c * coeff k (coeff d (pathPacket X b l (m+n) t (atom X l m n a))) := by
  simp only [pathPacket_columns, map_sum]
  rfl

end

end SAV.MX
