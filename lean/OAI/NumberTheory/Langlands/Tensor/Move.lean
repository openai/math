module

public import OAI.NumberTheory.Langlands.Tensor.Pure
public import OAI.NumberTheory.Langlands.Tensor.Diag
public import OAI.NumberTheory.Langlands.Tensor.Format.Map

/-! # Movement and width bounds -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X Y K : Type} [Field K]

theorem Format.Encodes.map {α β} {A : Format X α} {B : Format X β} {i}
    (h : A.Encodes B i) (f : X → Y) :
    (A.map f).Encodes (B.map f) i := by
  intro y a b
  unfold Encodes at h
  simp only [map_eqAt,h]

theorem piM_one {ι} [Finite ι] {α : ι → Type} [∀ i, DecidableEq (α i)]
    [DecidableEq (∀ i, α i)] :
    piM (fun i => (1 : Matrix (α i) (α i) K)) = 1 := by
  ext a b
  let := Fintype.ofFinite ι
  simp only [piM_apply, Matrix.one_apply, finprod_eq_prod_of_fintype]
  rcases eq_or_ne a b with rfl | ne
  · simp
  · rw [ite_eq_right ne]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

namespace Price

variable {p : Price X K} {τ : Tariff K}

namespace WeakLaw

/-- In the nonarchimedean case a wire lets us move a leg by contraction.
In fact it's exactly the coefficient tensor for the move. -/
theorem law_of_nonarch (hp : p.WeakLaw τ) (hna : τ.side = 0) : p.Law τ := by
  classical
  refine ⟨hp, fun s => by simpa [hna] using hp.param_nonneg s, ?_⟩
  intro α β _ _ x y B t
  have h := hp.coeff_cost hna (.single x) (.single y) (1 : Matrix α α K) B t
  rw [act_one] at h
  refine h.trans (add_le_add_right ?_ _)
  have hs : ({x,y} : Finset X).Nonempty := ⟨x,by simp⟩
  have e : p.eval (.diag _ hs) (fun _ : α => 1) =
      p.eval ((Format.single y).prod (Format.single x)) (fun i => (1 : Matrix α α K) i.1 i.2) := by
    refine p.eval_pad (fun a => (a,a)) ?_ (fun a => Matrix.one_apply_eq _) ?_
    · intro z a b
      simp [or_imp, and_comm]
    · rintro ⟨a,b⟩ hn
      exact Matrix.one_apply_ne (fun (hab : a = b) => hn ⟨a,Prod.ext rfl hab⟩)
  rw [← e, gap_def]
  simpa [hna] using hp.diag_one_le _ hs α

theorem width_mono (hp : p.WeakLaw τ) (hna : τ.side = 0)
    {s t : Finset X} (hst : s ⊆ t) : p.width τ s ≤ p.width τ t := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [width_empty]; exact (hp.law_of_nonarch hna).width_nonneg _
  have ht := hs.mono hst
  have r : (Format.diag (α := Bool) t ht).Reads (.diag s hs) id :=
    fun _ _ _ e hx => e (hst hx)
  have l := hp.reads hna r (fun _ => 1)
  rw [hp.diag_bit, hp.diag_bit, WithBot.coe_le_coe,
      mul_le_mul_iff_of_pos_right (Real.log_pos (by norm_num))] at l
  exact le_of_add_le_add_right l

end WeakLaw

namespace Law

variable (hp : p.Law τ)

include hp

theorem move_cost (x y : X) (α : Type) [Finite α] [DecidableEq α] :
    p.CostLE (.single x) (.single y) (1 : Matrix α α K)
      ↑(p.gap τ x y * Real.log (Nat.card α)) := by
  intro β _ B t
  rw [act_one]
  exact hp.move x y B t

theorem legs_move {ι} [Fintype ι] {α : ι → Type} [∀ i, Finite (α i)]
    (x y : ι → X) (t : (∀ i, α i) → K) :
    p.eval (.legs y) t ≤ p.eval (.legs x) t +
      ↑(∑ i, p.gap τ (x i) (y i) * Real.log (Nat.card (α i))) := by
  classical
  have h := (CostLE.pi (fun i => hp.move_cost (x i) (y i) (α i))).eval t
  rw [piM_one, onVec_one, ← WithBot.coe_sum] at h
  exact h

theorem map_move {α} [Finite α] (f g : Y → X)
    {A : Format Y α} {s} (hA : A.On s) (t : α → K) :
    p.eval (A.map g) t ≤ p.eval (A.map f) t +
      ↑(∑ y ∈ s, p.gap τ (f y) (g y) * Real.log (Nat.card (A.Key y))) := by
  have k (e : Y → X) := (hA.encodes_code.map e).eval p t
  rw [k f, k g, Format.map_legs, Format.map_legs, ← Finset.sum_attach s]
  exact hp.legs_move ..

theorem width_insert_le [DecidableEq X] (s : Finset X) (x y : X) :
    p.width τ (insert y s) ≤ p.width τ (insert x s) + p.gap τ x y := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [hp.width_singleton] using hp.gap_nonneg x y
  let D : Format X Bool := .diag s hs
  let t : Bool × Bool → K := fun i => if i.1 = i.2 then 1 else 0
  have e (z : X) : p.eval ((Format.single z).prod D) t =
      ↑((p.width τ (insert z s) + τ.side) * Real.log 2) := by
    rw [← hp.diag_bit _ (Finset.insert_nonempty ..)]
    symm
    refine p.eval_pad (fun a => (a,a)) ?_ (fun _ => ite_eq_left rfl) ?_
    · simp [D,or_imp]
    · rintro ⟨a,b⟩ h
      exact ite_eq_right (fun (hab : a = b) => h ⟨a,Prod.ext rfl hab⟩)
  have h := hp.move x y D t
  have two : (Nat.card Bool : ℝ) = 2 := by simp [Nat.card_eq_fintype_card]
  rw [e, e, two, ← WithBot.coe_add, WithBot.coe_le_coe,
      ← add_mul, mul_le_mul_iff_of_pos_right (Real.log_pos (by norm_num))] at h
  linarith

theorem gap_triangle (x y z : X) :
    p.gap τ x z ≤ p.gap τ x y + p.gap τ y z := by
  classical
  have h := hp.width_insert_le {z} y x
  rw [add_comm, gap_comm p τ y x] at h
  exact h

theorem width_image_le [DecidableEq X] (s : Finset Y) (f g : Y → X) :
    p.width τ (s.image g) ≤ p.width τ (s.image f) + ∑ y ∈ s, p.gap τ (f y) (g y) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let D : Format Y Bool := .diag s hs
  have key (y) (hy : y ∈ s) : Nat.card (D.Key y) = 2 := by
    let e : Bool ≃ D.Key y := Equiv.ofBijective (D.key y)
      ⟨fun _ _ h => ((D.key_eq ..).mp h) hy, D.surjective_key y⟩
    rw [← Nat.card_congr e]
    simp [Nat.card_eq_fintype_card]
  have sum : ∑ y ∈ s, p.gap τ (f y) (g y) * Real.log (Nat.card (D.Key y)) =
      (∑ y ∈ s, p.gap τ (f y) (g y)) * Real.log 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy => by rw [key y hy]; norm_num
  have h := hp.map_move f g (A := D) (Format.on_diag hs) (fun _ => 1)
  rw [sum] at h
  unfold D at h
  rw [Format.map_diag, Format.map_diag, hp.diag_bit, hp.diag_bit,
      ← WithBot.coe_add, WithBot.coe_le_coe, ← add_mul,
      mul_le_mul_iff_of_pos_right (Real.log_pos (by norm_num))] at h
  linarith

theorem width_star (s : Finset X) (x : X) :
    p.width τ s ≤ ∑ y ∈ s, p.gap τ x y := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have e : s.image (fun _ => x) = {x} := by
    unfold Finset.Nonempty at hs
    ext
    simp [hs,eq_comm]
  simpa [e,hp.width_singleton] using hp.width_image_le s (fun _ => x) id

variable {α : Type} [Finite α]

theorem eval_le_vec (A : Format X α) (x : X) (t : α → K) :
    p.eval A t ≤ τ.vec t +
      ↑(∑ y ∈ A.support, p.gap τ x y * Real.log (Nat.card (A.Key y))) := by
  simpa [Format.map_id, Format.map_const, hp.single] using
    hp.map_move (fun _ => x) id A.on_support t

theorem vec_le_eval (A : Format X α) (x : X) (t : α → K) :
    τ.vec t ≤ p.eval A t +
      ↑(∑ y ∈ A.support, p.gap τ x y * Real.log (Nat.card (A.Key y))) := by
  simpa [Format.map_id, Format.map_const, hp.single, ← gap_comm p τ x] using
    hp.map_move id (fun _ => x) A.on_support t

end Law
end Price
end OAI.NumberTheory.Langlands.Tensor
