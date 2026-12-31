module

public import OAI.NumberTheory.Langlands.Tensor.Gates
public import OAI.NumberTheory.Langlands.Tensor.Modular.Fits

/-!
# Gates of controlled bit cost
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Gates

open Modular

variable {X α β γ K : Type} [Field K]
variable {A : Format X α} {B : Format X β} {C : Format X γ}

def Bounded (g : Gates A B K) (d : ℝ) : Prop :=
  ∀ x b a, Bits (g x b a) d

def Boolean (g : Gates A B K) : Prop :=
  ∀ x b a, g x b a = 0 ∨ g x b a = 1

variable {g : Gates A B K} {c d e : ℝ}

theorem Boolean.bounded (h : g.Boolean) : g.Bounded 0 := by
  intro x b a
  rcases h x b a with z|z
  · rw [z]; exact .zero
  · rw [z]; exact .one

theorem Boolean.prod {δ} {D : Format X δ} {h : Gates C D K}
    (p : g.Boolean) (q : h.Boolean) : (g.prod h).Boolean := by
  intro x b a
  rw [prod_val]
  rcases p x b.1 a.1 with z|z
  · exact .inl (by rw [z, zero_mul])
  · rw [z, one_mul]
    exact q ..

theorem Bounded.matrix (h : g.Bounded d) (x j i) : Bits (g.matrix x j i) d :=
  h ..

section

variable [CharZero K]

theorem Bounded.mono (h : g.Bounded d) (le : d ≤ e) : g.Bounded e :=
  fun x b a => (h x b a).mono le

theorem Bounded.scale [Nonempty X] (h : g.Bounded d)
    {z : K} (he : 0 ≤ e) (hz : Bits z e) :
    (g.scale z).Bounded (e+d) := by
  intro x b a
  rw [Gates.scale, times_val]
  split
  · exact hz.mul (h x b a)
  · exact (Bits.one.mono he).mul (h x b a)

theorem Boolean.scale [Nonempty X] (h : g.Boolean)
    {z : K} (he : 0 ≤ e) (hz : Bits z e) :
    (g.scale z).Bounded e := by
  simpa using h.bounded.scale he hz

theorem Bounded.power (h : g.Bounded d) (n : ℕ) :
    (g.power n).Bounded (d*n) := by
  intro x b a
  rw [power_val, mul_comm]
  simpa using Bits.prod_const (s := Finset.univ) (fun i _ => h x (b i) (a i))

variable [Finite X]

theorem Bounded.coeff (h : g.Bounded d) (b a) :
    Bits (g.coeff b a) (Nat.card X * d) :=
  Bits.finprod_const fun x => h x b a

variable [Finite α]

theorem Bounded.apply_bits (h : g.Bounded d) (size : Fits α c)
    {t : α → K} (ht : ∀ i, Bits (t i) e) (b) :
    Bits (g.apply t b) (c+(Nat.card X * d + e)) :=
  Bits.finsum_const (fun i => (h.coeff b i).mul (ht i)) size

theorem Bounded.apply_error (h : g.Bounded d) (size : Fits α c)
    {t : α → K} (ht : ∀ i, Error (t i) e) (b) :
    Error (g.apply t b) (c+(Nat.card X * d + e)) :=
  Error.finsum_const (fun i => (h.coeff b i).mul_error (ht i)) size

theorem Boolean.apply_bits (h : g.Boolean) (size : Fits α c)
    {t : α → K} (ht : ∀ i, Bits (t i) e) (b) :
    Bits (g.apply t b) (c+e) := by
  simpa using h.bounded.apply_bits size ht b

theorem Bounded.compose [Nonempty X] [Finite β] {h : Gates B C K}
    (p : h.Bounded d) (q : g.Bounded e) (full : B.IsFull) (size : Fits β c) :
    ∃ k : Gates A C K, k.Bounded (c+(d+e)) ∧
      ∀ t, k.apply t = h.apply (g.apply t) := by
  let (x : X) := Fintype.ofFinite (B.Key x)
  refine ⟨_, ?_, apply_comp h g full⟩
  intro x b a
  rw [ofMatrix_val, Matrix.mul_apply]
  have : Fits (B.Key x) c := size.of_card_le (Nat.card_le_card_of_surjective _ (B.surjective_key x))
  exact Bits.sum_const (fun _ _ => (p.matrix ..).mul (q.matrix ..))
    (by simpa only [Finset.card_univ] using fits_iff.mp this)
end

open Filter

variable [NumberField K] [Finite X]

/-- Any gates are proportional to ones of finite bit cost. -/
theorem exists_bounded [Finite α] [Finite β] (g : Gates A B K) :
    ∃ (h : Gates A B K) (d : ℝ) (z : K), 0 ≤ d ∧ h.Bounded d ∧
      ∀ t, g.apply t = z • h.apply t := by
  obtain ⟨a, ha, _, hint⟩ := Modular.clear (fun p : X × β × α => g p.1 p.2.1 p.2.2)
  obtain ⟨d, hd, bit⟩ := exists_bits _ hint
  refine ⟨g.times (fun _ => a), d, (∏ᶠ _ : X, a)⁻¹, hd, fun x b i => bit (x,b,i), ?_⟩
  intro t
  rw [times_apply, inv_smul_smul₀]
  let := Fintype.ofFinite X
  simp [finprod_eq_prod_of_fintype, ha]

/-- For gates of cost linear in n, can expand into a sum using Boolean
gates with arbitrary scalars, for any positive allowed overhead rate.
Uniform over formats on the fixed sites. -/
theorem eventually_boolean (X K : Type) [Finite X] [Field K] [NumberField K]
    {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {α β} [Finite α] {A : Format X α} {B : Format X β}
      (g : Gates A B K), g.Bounded (c*n) →
      ∃ (ι : Type) (_ : Fintype ι) (h : ι → Gates A B K) (z : ι → K),
        Fits ι (ε*n) ∧ (∀ i, (h i).Boolean) ∧
        ∀ t, g.apply t = ∑ i, z i • (h i).apply t := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨M, hM, pal⟩ := palette_bits K
  filter_upwards [slack_affine hε (mul_nonneg hM hc) hM (Nat.card X)] with n hn
  intro α β _ A B g hg
  obtain ⟨I, _, w, hw, step⟩ := pal (c*n) (by positivity)
  choose! f hf expand_entry using step
  let h (i : I) := g.transform (fun _ a => f a i)
  refine ⟨X → I, inferInstance, mix h, fun d => ∏ x, w (d x), ?_,
    fun d x b a => hf _ (hg x b a) (d x), ?_⟩
  · rw [Fits, Nat.card_fun, Nat.cast_pow, Nat.card_eq_fintype_card (α := I)]
    apply le_trans _ hn
    exact pow_le_pow_left₀ (by positivity) (hw.trans (by linarith)) _
  · exact g.expand h w (fun x b a => (expand_entry _ (hg x b a)).symm)

end OAI.NumberTheory.Langlands.Tensor.Gates
