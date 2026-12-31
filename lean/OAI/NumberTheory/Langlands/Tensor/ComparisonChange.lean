module

public import OAI.NumberTheory.Langlands.Tensor.Price.Comparison
public import OAI.NumberTheory.Langlands.Tensor.CalculusChange

/-!
# Inheritance

For `DominatedBy`, it suffices to give the cost bound on matrices
between full formats; sparse cases follow by padding. For nonarchimedean
tariff this bound on matrices follows already from the bound on arrays.

Also change-of-field and scaling lemmas for comparisons.
-/

noncomputable section

public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K L : Type} [Field K] [Field L]

/-- Operator norm is unchanged upon padding. -/
theorem Tariff.op_pad {α β γ δ : Type} [Finite α] [Finite β] [Finite γ] [Finite δ]
    (τ : Tariff K) {M : Matrix β α K} {N : Matrix δ γ K}
    {i : α → γ} {j : β → δ} (hi : Function.Injective i) (hj : Function.Injective j)
    (h : ∀ b a, N (j b) (i a) = M b a)
    (hc : ∀ d c, c ∉ Set.range i → N d c = 0)
    (hd : ∀ d c, d ∉ Set.range j → N d c = 0) :
    τ.op N = τ.op M := by
  apply le_antisymm
  swap
  · rw [← show N.submatrix j i = M from Matrix.ext h]
    exact τ.op_submatrix _ hj hi
  apply τ.op_le_iff.mpr
  intro t
  have e : τ.vec (onVec M (t ∘ i)) = τ.vec (onVec N t) := by
    apply τ.vec_pad j hj
    · intro b
      symm
      exact finsum_inj i hi (fun _ => by rw [h]; rfl)
        (fun _ hz => by rw [hc _ _ hz,zero_mul])
    · intro d hz
      simp [onVec,fun c => hd d c hz]
  change τ.vec (onVec N t) ≤ _
  rw [← e]
  exact (τ.vec_onVec ..).trans (add_le_add_right (τ.vec_sub i hi t) _)

namespace Price

variable {q : Price X L} {H : Price X K} {f : K →+* L} {τ : Tariff L}

namespace DominatedBy

theorem of_bound_nonarch (hq : q.WeakLaw τ) (hna : τ.side = 0)
    (h : ∀ {α} [Finite α] (A : Format X α) (t : α → K),
      q.eval A (f ∘ t) ≤ H.eval A t + τ.vec (f ∘ t)) :
    q.DominatedBy H f τ := by
  refine ⟨h, ?_⟩
  intro α β _ _ A B M
  apply (hq.coeff_cost hna A B (M.map f)).mono
  rw [τ.op_nonarch hna]
  exact h _ _

theorem of_inherit (hq : q.WeakLaw τ)
    (h : ∀ {α β} [Finite α] [Finite β]
      (A : Format X α) (B : Format X β) (M : Matrix β α K),
      q.CostLE A B (M.map f)
        (H.eval (B.prod A) (fun i => M i.1 i.2) + τ.op (M.map f))) :
    q.DominatedBy H f τ := by
  refine ⟨?_,h⟩
  intro α _ A t
  let M : Matrix α Unit K := .of fun i _ => t i
  have k := (h .triv A M).eval (fun _ => 1)
  have v : onVec (M.map f) (fun _ => 1) = f ∘ t := by
    funext i
    simp [onVec,M,finsum_eq_sum_of_fintype]
  have e : H.eval (A.prod .triv) (fun i => M i.1 i.2) = H.eval A t :=
    H.eval_equiv (Equiv.prodPUnit _) (by simp) (fun _ => rfl)
  rw [v,hq.scalar,Tariff.charge_one,zero_add,e] at k
  refine k.trans (add_le_add_right ((τ.op_le_vec _).trans_eq ?_) _)
  exact τ.vec_equiv (Equiv.prodPUnit _) (fun _ => rfl)

private theorem inherit_pad
    {α β γ δ : Type} [Finite α] [Finite β] [Finite γ] [Finite δ]
    {A : Format X α} {B : Format X β} {C : Format X γ} {D : Format X δ}
    {i : α → γ} {j : β → δ} (hi : A.Encodes C i) (hj : B.Encodes D j)
    (h : ∀ N : Matrix δ γ K, q.CostLE C D (N.map f)
      (H.eval (D.prod C) (fun r => N r.1 r.2) + τ.op (N.map f)))
    (M : Matrix β α K) :
    q.CostLE A B (M.map f)
      (H.eval (B.prod A) (fun r => M r.1 r.2) + τ.op (M.map f)) := by
  let N : Matrix δ γ K := .of fun d c =>
    pad (Prod.map j i) (fun r => M r.1 r.2) (d,c)
  have e (b a) : N.map f (j b) (i a) = M.map f b a :=
    congrArg f (pad_apply (hj.prod hi).injective (fun r => M r.1 r.2) (b,a))
  have z (d c) (hz : (d,c) ∉ Set.range (Prod.map j i)) : N.map f d c = 0 := by
    have : N d c = 0 := pad_zero (fun (r : β × α) => M r.1 r.2) hz
    rw [Matrix.map_apply,this,map_zero]
  have zc (d c) (hc : c ∉ Set.range i) : N.map f d c = 0 :=
    z _ _ (by rintro ⟨⟨b,a⟩,k⟩; exact hc ⟨a,congrArg (@Prod.snd δ _) k⟩)
  have zd (d c) (hd : d ∉ Set.range j) : N.map f d c = 0 :=
    z _ _ (by rintro ⟨⟨b,a⟩,k⟩; exact hd ⟨b,congrArg (@Prod.fst _ γ) k⟩)
  rw [(hj.prod hi).eval, ← τ.op_pad hi.injective hj.injective e zc zd]
  exact (h N).simulate hi hj ⟨e,fun _ hn _ => zd _ _ hn⟩

/-- Suffices to test the inheritance bound on maps between full arrays. -/
theorem of_full (hq : q.WeakLaw τ)
    (h : ∀ {α β} [Finite α] [Finite β] {A : Format X α} {B : Format X β},
      A.IsFull → B.IsFull → ∀ M : Matrix β α K,
      q.CostLE A B (M.map f)
        (H.eval (B.prod A) (fun i => M i.1 i.2) + τ.op (M.map f))) :
    q.DominatedBy H f τ := by
  apply of_inherit hq
  intro α β _ _ A B
  exact inherit_pad A.on_support.encodes_code B.on_support.encodes_code
    (h (Format.isFull_legs _) (Format.isFull_legs _))

/-- Formulation with the cost bound for H (rather than its
coefficient-tensor formula). -/
theorem cost (h : q.DominatedBy H f τ) (hH : H.WeakLaw .trivial)
    {α β} [Finite α] [Finite β] {A : Format X α} {B : Format X β}
    (hA : A.IsFull) {M} {c} (k : H.CostLE A B M c) :
    q.CostLE A B (M.map f) (c + τ.op (M.map f)) :=
  (h.inherit_cost ..).mono (add_le_add_left ((hH.coeff_cost_iff rfl hA).mp k) _)

theorem along (h : q.DominatedBy H f τ) {Y} (g : Y → X) :
    (q.along g).DominatedBy (H.along g) f τ where
  bound A t := by rw [along_eval,along_eval]; exact h.bound ..
  inherit_cost A B M := by
    rw [along_eval, Format.map_prod]
    exact (h.inherit_cost _ _ M).along

theorem scale (h : q.DominatedBy H f τ) {r : ℝ} (hr : 0 < r) :
    (q.scale r).DominatedBy (H.scale r) f (τ.times r hr) where
  bound A t := by
    rw [scale_eval,scale_eval,Tariff.times_vec,← coe_mul_add]
    exact mul_le_mul_of_nonneg_left (h.bound A t) (WithBot.coe_le_coe.mpr hr.le)
  inherit_cost A B M := by
    rw [scale_eval,Tariff.times_op,← coe_mul_add]
    exact (h.inherit_cost A B M).scale hr.le

/-- Restrict both fields (commutative square). -/
theorem over {K' L' : Type} [Field K'] [Field L'] (h : q.DominatedBy H f τ)
    (f' : K' →+* L') (i : K' →+* K) (j : L' →+* L)
    (sq : ∀ x, j (f' x) = f (i x))
    {τ' : Tariff L'} (hc : τ'.Compatible τ j) :
    (q.over j).DominatedBy (H.over i) f' τ' where
  bound A t := by
    rw [over_eval,over_eval,← hc.vec,
      show j ∘ (f' ∘ t) = f ∘ (i ∘ t) from funext fun _ => sq _]
    exact h.bound ..
  inherit_cost A B M := by
    rw [over_eval,← hc.op]
    apply CostLE.over
    rw [show (M.map f').map j = (M.map i).map f from Matrix.ext (fun _ _ => sq _)]
    exact h.inherit_cost _ _ (M.map i)

end DominatedBy

variable [PseudoMetricSpace X]

theorem MetricLaw.over (h : q.MetricLaw τ) {ν : Tariff K} (hc : ν.Compatible τ f) :
    (q.over f).MetricLaw ν where
  toLaw := h.toLaw.over hc
  gap_eq x y := by rw [over_gap q hc,h.gap_eq]

/-- Pull back under a similarity, rescaling the tariff. -/
theorem MetricLaw.similarity (h : q.MetricLaw τ) {Y} [PseudoMetricSpace Y]
    {r : ℝ} (hr : 0 < r) (g : Y → X) (hg : ∀ x y, dist x y = r * dist (g x) (g y)) :
    ((q.along g).scale r).MetricLaw (τ.times r hr) where
  toLaw := (h.toLaw.along g).scale hr
  gap_eq x y := by rw [scale_gap,along_gap,h.gap_eq,← hg]

theorem MetricLaw.along (h : q.MetricLaw τ) {Y} [PseudoMetricSpace Y]
    {g : Y → X} (hg : Isometry g) : (q.along g).MetricLaw τ where
  toLaw := h.toLaw.along g
  gap_eq x y := by rw [along_gap,h.gap_eq,hg.dist_eq]

namespace Compares

theorem over {K' L' : Type} [Field K'] [Field L'] (h : q.Compares H f τ)
    (f' : K' →+* L') (i : K' →+* K) (j : L' →+* L)
    (sq : ∀ x, j (f' x) = f (i x))
    {τ' : Tariff L'} (hc : τ'.Compatible τ j) :
    (q.over j).Compares (H.over i) f' τ' where
  toMetricLaw := h.toMetricLaw.over hc
  toDominatedBy := h.toDominatedBy.over f' i j sq hc
  width_infinite ha s := by
    rw [over_width q hc, over_width H (Tariff.compatible_trivial i)]
    exact h.width_infinite (by rwa [hc.side]) s

theorem along (h : q.Compares H f τ) {Y} [PseudoMetricSpace Y]
    {g : Y → X} (hg : Isometry g) :
    (q.along g).Compares (H.along g) f τ where
  toMetricLaw := h.toMetricLaw.along hg
  toDominatedBy := h.toDominatedBy.along g
  width_infinite ha s := by
    classical
    rw [along_width,along_width,h.width_infinite ha]

theorem similarity (h : q.Compares H f τ) {Y} [PseudoMetricSpace Y]
    {r : ℝ} (hr : 0 < r) (g : Y → X) (hg : ∀ x y, dist x y = r * dist (g x) (g y)) :
    ((q.along g).scale r).Compares ((H.along g).scale r) f (τ.times r hr) where
  toMetricLaw := h.toMetricLaw.similarity hr g hg
  toDominatedBy := (h.toDominatedBy.along g).scale hr
  width_infinite ha s := by
    classical
    rw [Tariff.times_side] at ha
    have k := over_width ((H.along g).scale r) (Tariff.trivial_compatible_times r hr) s
    rw [over_id] at k
    rw [k,scale_width,scale_width,along_width,along_width,
      h.width_infinite (pos_of_mul_pos_right ha hr.le)]

end Compares
end Price
end OAI.NumberTheory.Langlands.Tensor
