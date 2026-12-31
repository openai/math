module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Cost
public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Value
public import OAI.NumberTheory.Langlands.Tensor.Modular.Bits
import OAI.NumberTheory.Langlands.Tensor.Modular.Round

/-! Closing arithmetic-cost certificates under products. -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical


variable {X K α β ι I : Type} [Field K] [NumberField K]
  {S : Stage K} {σ : I → Price X K} {l : ℝ}

theorem Ledger.mul (hσ : ∀ i, (σ i).Law .trivial) [Finite α] [Finite β]
    {F : Format X α} {G : Format X β} {t : α → K} {u : β → K} {b c : I → ℝ}
    (h : Ledger S σ l F t b) (h' : Ledger S σ l G u c) :
    Ledger S σ l (F.prod G) (outer t u) (b+c) := by
  obtain ⟨k,r,h⟩ := h
  obtain ⟨k',r',h'⟩ := h'
  refine ⟨k+k',r+r',fun n s => ?_⟩
  obtain ⟨J,_,v,a,hk,⟨d,hd,hv⟩,eq,hc,hp⟩ := h n s
  obtain ⟨J',_,v',a',hk',⟨d',hd',hv'⟩,eq',hc',hp'⟩ := h' n s
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => α) (fun _ => β)
  refine ⟨J × J', inferInstance,
    (fun j => outer (v j.1) (v' j.2) ∘ e), (fun j => a j.1 + a' j.2),
    ?_, ⟨d*d',mul_ne_zero hd hd', ?_⟩, ?_, ?_, ?_⟩
  · rw [pow_add, Fintype.card_prod]
    exact Nat.mul_le_mul hk hk'
  · intro j x
    simp only [Function.comp_apply,outer]
    rw [mul_mul_mul_comm,add_mul]
    exact (hv _ _).mul (hv' _ _)
  · funext x
    have ev : tpow (outer t u) n x = tpow t n (e x).1 * tpow u n (e x).2 := by
      simp only [tpow,tpi,outer,finprod_eq_prod_of_fintype,Finset.prod_mul_distrib]
      rfl
    rw [ev,eq,eq']
    simp only [Finset.sum_apply,Fintype.sum_prod_type, Finset.sum_mul_sum,
      Function.comp_apply, outer]
  · intro j
    exact ((hc _).prod (hc' _)).equiv e (fun _ => rfl)
  · intro i j
    have ev :
        (σ i).eval ((F.prod G).pow n) (outer (v j.1) (v' j.2) ∘ e) =
          (σ i).eval (F.pow n) (v j.1) + (σ i).eval (G.pow n) (v' j.2) := by
      rw [← (hσ i).prod]
      exact (σ i).eval_equiv e
        (fun _ _ _ => by simp only [Format.prod_eqAt,Format.pow_eqAt,forall_and]; rfl)
        (fun _ => rfl)
    rw [ev,Pi.add_apply,mul_add,mul_add,
      WithBot.coe_add,WithBot.coe_add,add_add_add_comm]
    exact add_le_add (hp _ _) (hp' _ _)

theorem Ledger.mono [Finite α] {F : Format X α} {t : α → K} {b c : I → ℝ}
    (h : Ledger S σ l F t b) (hbc : ∀ i, b i ≤ c i) :
    Ledger S σ l F t c := by
  obtain ⟨k,r,h⟩ := h
  refine ⟨k,r,fun n s => ?_⟩
  obtain ⟨J,_,u,a,hk,hb,eq,hc,hp⟩ := h n s
  exact ⟨J, inferInstance,u,a,hk,hb,eq,hc,fun i j =>
    (hp i j).trans (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (hbc _) (by positivity)))⟩

theorem Menu.mul (hσ : ∀ i, (σ i).Law .trivial)
    {x y : Test X K} {b c : I → ℝ}
    (h : Menu S σ l x b) (k : Menu S σ l y c) :
    Menu S σ l (x*y) (b+c) := by
  obtain ⟨_,_,_,_,rfl,h⟩ := h
  obtain ⟨_,_,_,_,rfl,k⟩ := k
  exact ⟨_, inferInstance,_,_,Test.mk_mul .., h.mul hσ k⟩

theorem Menu.mono {x : Test X K} {b c : I → ℝ}
    (h : Menu S σ l x b) (le : ∀ i, b i ≤ c i) :
    Menu S σ l x c := by
  obtain ⟨_,_,_,_,rfl,h⟩ := h
  exact ⟨_, inferInstance,_,_,rfl,h.mono le⟩

/-- Linear bits after scaling jointly on all products. -/
theorem power_palette [Finite α] (x : α → K) :
    ∃ b : ℝ, ∀ n : ℕ, ∃ d : K, d ≠ 0 ∧ ∀ i : Fin n → α,
      Modular.Bits (d * ∏ j, x (i j)) (b*n) := by
  obtain ⟨d,hd,_,h⟩ := Modular.clear x
  obtain ⟨b,_,h'⟩ := Modular.exists_bits _ h
  refine ⟨b,fun n => ⟨d^n,pow_ne_zero _ hd,fun i => ?_⟩⟩
  rw [mul_comm b]
  simpa [Finset.prod_mul_distrib] using
    Modular.Bits.prod_const (s := Finset.univ) (fun j _ => h' (i j))

theorem menu_atomic [Finite α] (hσ : ∀ i, (σ i).Law .trivial)
    {F : Format X α} {t : α → K} {a : ℝ}
    (h : ∀ s, Cost S s t a)
    (b : I → ℝ) (hp : ∀ i, (σ i).eval F t + ↑(l * a) ≤ b i) :
    Menu S σ l (Test.mk F t) b := by
  obtain ⟨r,g⟩ := power_palette t
  refine ⟨_,inferInstance,_,_,rfl,0,r,fun n s =>
    ⟨Unit,inferInstance,(fun _ => tpow t n), (fun _ => n*a),
      by simp, ?_, by simp, fun _ => (h s).pow n, ?_⟩⟩
  · obtain ⟨d,hd,h⟩ := g n
    exact ⟨d,hd,fun _ i => by simpa [tpow,tpi,finprod_eq_prod_of_fintype] using h i⟩
  · intro i _
    rw [(hσ i).eval_pow,mul_left_comm l,WithBot.coe_mul, WithBot.coe_natCast,
      WithBot.coe_mul (a := (n:ℝ)), WithBot.coe_natCast]
    simp only [nat_mul_price, ← smul_add]
    exact nsmul_le_nsmul_right (hp i) _

theorem menu_one (hσ : ∀ i, (σ i).Law .trivial) : Menu S σ l 1 0 := by
  rw [Test.one_def]
  refine menu_atomic hσ (a := 0) ?_ _ ?_
  · intro s v _
    rw [v.tariff.vec_single () _ (fun | (), h => (h rfl).elim)]
    simp
  · intro i
    rw [(hσ i).scalar]
    simp

theorem Menu.pow (hσ : ∀ i, (σ i).Law .trivial)
    {x : Test X K} {b : I → ℝ}
    (h : Menu S σ l x b) (n : ℕ) :
    Menu S σ l (x^n) (fun i => n * b i) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (menu_one hσ).mono (fun _ => by simp)
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul hσ h).mono (fun _ => by simp [add_mul])

theorem menu_prod (hσ : ∀ i, (σ i).Law .trivial)
    {x : ι → Test X K} {b : ι → I → ℝ}
    (h : ∀ j, Menu S σ l (x j) (b j)) (s : Finset ι) :
    Menu S σ l (∏ j ∈ s, x j) (fun i => ∑ j ∈ s, b j i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty]
    exact menu_one hσ
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j).mul hσ ih

end OAI.NumberTheory.Langlands.Tensor.HeightProof
