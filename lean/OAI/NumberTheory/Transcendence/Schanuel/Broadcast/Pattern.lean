module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Alphabet

/-!
# Site registers

A replication pattern realizes each dyadic register as a large replicated
register, a power of two copies with given rate.
`block X i` defeq `Sites i → X`, but not marked reducible due to fixed choice
of Fintype and DecidableEq.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Presentation Circuit Filter Topology

variable {ι : Type}

structure Pattern (w : ThermalScale ι) where
  k : ℝ
  one_lt : 1 < k
  bits : ι → ℕ
  law : Tendsto (fun i => w.eps i ^ 2 * 2 ^ bits i) w.U (𝓝 (2 / (k ^ 2 * Real.log k)))

namespace Pattern

variable {w : ThermalScale ι} (P : Pattern w)

lemma pos : 0 < P.k := lt_trans zero_lt_one P.one_lt
lemma log_pos : 0 < Real.log P.k := Real.log_pos P.one_lt

abbrev Sites (i : ι) := Fin (2 ^ P.bits i)

@[simp] lemma card_sites (i : ι) : Fintype.card (P.Sites i) = 2 ^ P.bits i := Fintype.card_fin _

lemma tendsto_bits : Tendsto P.bits w.U atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  have h : Tendsto (fun i => w.eps i ^ 2 * 2 ^ n) w.U (𝓝 0) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] using
      (w.eps_lim.pow 2).mul_const (2 ^ n)
  have := P.pos
  have := P.log_pos
  filter_upwards [h.eventually_lt P.law (by positivity)] with i hi
  by_contra! hn
  exact hi.not_ge (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn.le) (sq_nonneg _))

open scoped Alphabet

def block (X : Type) [Alphabet X] : ThermalReg w :=
  letI := Fintype.ofFinite X
  letI := Classical.typeDecidableEq X
  ThermalReg.mkOf w (fun i => P.Sites i → X)

section Block

variable (X : Type) [Alphabet X]

lemma card_block (i : ι) :
    Fintype.card (P.block X i) = Nat.card X ^ (2 ^ P.bits i) := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (P.Sites i → X) = _
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := P.Sites i), card_sites]

lemma dyadic_block : (P.block X).Dyadic := by
  obtain ⟨n, hn⟩ := Alphabet.card (X := X)
  intro i
  rw [card_block, hn, ← pow_mul]
  exact ⟨_, rfl⟩

lemma log_dim_block (i : ι) :
    Real.log ((P.block X).dim i) = 2 ^ P.bits i * width X := by
  unfold Frame.dim width
  rw [card_block, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]

lemma hasRate_block :
    (P.block X).HasRate (2 / (P.k ^ 2 * Real.log P.k) * width X) := by
  refine (P.law.mul_const (width X)).congr' ?_
  exact Eventually.of_forall fun _ => by simp only [log_dim_block, mul_assoc]

lemma rate_block : (P.block X).rate = 2 / (P.k ^ 2 * Real.log P.k) * width X :=
  (P.hasRate_block X).rate

lemma warm_block : (P.block X).Warm :=
  (P.hasRate_block X).warm (P.dyadic_block X)

lemma block_ext (i : ι) (x y : P.block X i) (h : ∀ j, x j = y j) : x = y := funext h

end Block

section

variable (X Y : Type) [Alphabet X] [Alphabet Y]

def zipEquiv (i : ι) : P.block X i × P.block Y i ≃ P.block (X × Y) i where
  toFun p j := (p.1 j, p.2 j)
  invFun z := (fun j => (z j).1, fun j => (z j).2)
  left_inv _ := rfl
  right_inv _ := rfl

def zip : P.block X ◇ P.block Y ⇝ P.block (X × Y) :=
  MatrixIso.perm (P.zipEquiv X Y)

@[simp] lemma zipEquiv_apply (i : ι) (p : P.block X i × P.block Y i) (j : P.Sites i) :
    P.zipEquiv X Y i p j = (p.1 j, p.2 j) := rfl

@[simp] lemma zipEquiv_symm_apply_fst (i : ι) (p : P.block (X × Y) i) (j : P.Sites i) :
    ((P.zipEquiv X Y i).symm p).1 j = (p j).1 := rfl

@[simp] lemma zipEquiv_symm_apply_snd (i : ι) (p : P.block (X × Y) i) (j : P.Sites i) :
    ((P.zipEquiv X Y i).symm p).2 j = (p j).2 := rfl

variable {X Y}

def embedEquiv (e : X ≃ Y) (i : ι) : P.block X i ≃ P.block Y i :=
  Equiv.arrowCongr (Equiv.refl (P.Sites i)) e

def embed (e : X ≃ Y) : P.block X ⇝ P.block Y :=
  MatrixIso.perm (P.embedEquiv e)

@[simp] lemma embedEquiv_apply (e : X ≃ Y) (i : ι) (x : P.block X i) (j : P.Sites i) :
    P.embedEquiv e i x j = e (x j) := rfl

@[simp] lemma embedEquiv_symm_apply (e : X ≃ Y) (i : ι) (y : P.block Y i) (j : P.Sites i) :
    (P.embedEquiv e i).symm y j = e.symm (y j) := rfl

end

/-! ## Calibrated temperatures -/

lemma kmul {a b : ℝ} (h : a ≤ b) : P.k * a ≤ P.k * b :=
  mul_le_mul_of_nonneg_left h P.pos.le

variable (E : ThermalSystem w)

def ghz (X : Type) [Alphabet X] (a b : ℝ) : E (P.block X) :=
  E.ghz (P.block X) (P.k * a) (P.k * b)

lemma dist_ghz_sq (X : Type) [Alphabet X] {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    dist (P.ghz E X a b) (P.ghz E X c d) ^ 2 * Real.log P.k =
      ((a - c) ^ 2 + (b - d) ^ 2) * width X := by
  rw [ghz, ghz, E.dist_ghz_sq (P.warm_block X) (P.kmul hab) (P.kmul hcd), rate_block]
  have := P.log_pos
  have := P.pos
  field_simp

lemma ghz_prod (X Y : Type) [Alphabet X] [Alphabet Y] {a b : ℝ} (h : a ≤ b) :
    P.ghz E (X × Y) a b = run (P.zip X Y) (P.ghz E X a b ⊠ P.ghz E Y a b) := by
  unfold ghz
  rw [E.pack_ghz (P.warm_block X) (P.warm_block Y) (P.kmul h)]
  exact (E.run_ghz _ ((P.warm_block X).pair (P.warm_block Y)) (P.kmul h)).symm

lemma run_perm_ghz {X Y : Type} [Alphabet X] [Alphabet Y]
    (e : ∀ i, P.block X i ≃ P.block Y i) {a b : ℝ} (h : a ≤ b) :
    run (MatrixIso.perm e) (P.ghz E X a b) = P.ghz E Y a b :=
  E.run_ghz _ (P.warm_block X) (P.kmul h)

lemma run_embed_ghz {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) {a b : ℝ} (h : a ≤ b) :
    run (P.embed e) (P.ghz E X a b) = P.ghz E Y a b :=
  P.run_perm_ghz E _ h

end Pattern
end OAI.NumberTheory.Transcendence.Schanuel
