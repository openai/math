module

public import OAI.NumberTheory.Langlands.WD.Spectra

/-!
# Spectra on the endpoints of a tensor product
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (A B : WD k W)

/-- The tensor product of the two string expansions. -/
def tensorModel (a b : ℕ) : WD k W :=
  pi fun m : Fin a => pi fun n : Fin b =>
    (string (A.top m) (A.openKer_top m) m).tensor (string (B.top n) (B.openKer_top n) n)

theorem tensor_model_model (a b : ℕ) :
    ((A.model a).tensor (B.model b)).Iso (A.tensorModel B a b) := by
  unfold model tensorModel
  exact (pi_tensor ..).trans (.pi fun _ => tensor_pi ..)

variable {a b : ℕ} (ha : A.N ^ a = 0) (hb : B.N ^ b = 0)

include ha hb in
theorem iso_fss_tensorModel :
    (A.tensor B).fss.Iso (A.tensorModel B a b).fss := by
  refine Iso.trans ?_ (A.tensor_model_model B a b).fss
  rw [fss_tensor, fss_tensor]
  exact (A.iso_fss_model ha).tensor (B.iso_fss_model hb)

variable {A B} in
include ha hb in
theorem Split.iso_tensorModel (sa : A.Split) (sb : B.Split) :
    (A.tensor B).Iso (A.tensorModel B a b) :=
  ((sa.iso_model ha).tensor (sb.iso_model hb)).trans (tensor_model_model ..)

section

variable (X Y : FRep k W) (hx : X.OpenKer) (hy : Y.OpenKer) (m n : ℕ)

theorem coinv_tensor_string_string :
    ((string X hx m).tensor (string Y hy n)).coinv.Iso
      (FRep.pi fun i : Fin (min m n + 1) => (X.tensor Y).tateWeil i.val) :=
  (tensor_string_string ..).coinv.trans
    ((coinv_pi _).trans (.pi fun _ => coinv_string ..))

theorem ker_tensor_string_string :
    ((string X hx m).tensor (string Y hy n)).ker.Iso
      (FRep.pi fun i : Fin (min m n + 1) => (X.tensor Y).tateWeil ((m : ℤ) + n - i.val)) := by
  refine (tensor_string_string ..).ker.trans
    ((ker_pi _).trans (.pi fun i => (ker_string ..).trans ?_))
  rw [FRep.tateWeil_tateWeil,
    show (i.val : ℤ) + ↑(m + n - 2 * i.val) = (m : ℤ) + n - i.val by omega]

end

theorem coinv_tensorModel (a b : ℕ) :
    (A.tensorModel B a b).coinv.Iso
      (FRep.pi fun m : Fin a => FRep.pi fun n : Fin b =>
        FRep.pi fun i : Fin (min m.val n.val + 1) =>
          ((A.top m).tensor (B.top n)).tateWeil i.val) := by
  unfold tensorModel
  refine (coinv_pi _).trans (.pi fun m => (coinv_pi _).trans (.pi fun n => ?_))
  exact coinv_tensor_string_string ..

include ha hb in
theorem char_coinv_tensor :
    (A.tensor B).coinv.char =
    (FRep.pi fun m : Fin a => FRep.pi fun n : Fin b =>
      FRep.pi fun i : Fin (min m.val n.val + 1) =>
        ((A.top m).tensor (B.top n)).tateWeil i.val).char :=
  (A.iso_fss_tensorModel B ha hb).char_coinv_of_fss.trans (A.coinv_tensorModel B a b).char

include ha hb in
theorem roots_coinv_tensor (g : W) :
    (A.tensor B).coinv.roots g =
    ∑ m : Fin a, ∑ n : Fin b, ∑ i : Fin (min m.val n.val + 1),
      (((A.top m).tensor (B.top n)).tateWeil i.val).roots g := by
  rw [FRep.roots_eq_of_char_eq (A.char_coinv_tensor B ha hb)]
  simp only [FRep.roots_pi]

theorem ker_tensorModel (a b : ℕ) :
    (A.tensorModel B a b).ker.Iso
      (FRep.pi fun m : Fin a => FRep.pi fun n : Fin b =>
        FRep.pi fun i : Fin (min m.val n.val + 1) =>
          ((A.top m).tensor (B.top n)).tateWeil ((m.val : ℤ) + n.val - i.val)) := by
  unfold tensorModel
  refine (ker_pi _).trans (.pi fun m => (ker_pi _).trans (.pi fun n => ?_))
  exact ker_tensor_string_string ..

include ha hb in
theorem char_ker_tensor :
    (A.tensor B).ker.char =
    (FRep.pi fun m : Fin a => FRep.pi fun n : Fin b =>
      FRep.pi fun i : Fin (min m.val n.val + 1) =>
        ((A.top m).tensor (B.top n)).tateWeil ((m.val : ℤ) + n.val - i.val)).char :=
  (A.iso_fss_tensorModel B ha hb).char_ker_of_fss.trans (A.ker_tensorModel B a b).char

include ha hb in
theorem roots_ker_tensor (g : W) :
    (A.tensor B).ker.roots g =
    ∑ m : Fin a, ∑ n : Fin b, ∑ i : Fin (min m.val n.val + 1),
      (((A.top m).tensor (B.top n)).tateWeil ((m.val : ℤ) + n.val - i.val)).roots g := by
  rw [FRep.roots_eq_of_char_eq (A.char_ker_tensor B ha hb)]
  simp only [FRep.roots_pi]

omit [TopologicalSpace W] [WeilDegree W] in
private theorem dim_char {X Y : FRep k W} (h : X.char = Y.char) : X.dim = Y.dim := by
  have hd := congrFun h 1
  rw [FRep.char_one_group, FRep.char_one_group] at hd
  exact Nat.cast_injective hd

omit [TopologicalSpace W] [WeilDegree W] [CharZero k] in
private theorem dim3 {c : Fin a → Fin b → ℕ} {d : Fin a → Fin b → ℕ}
    {X : (m : Fin a) → (n : Fin b) → Fin (c m n) → FRep k W}
    (h : ∀ m n i, (X m n i).dim = d m n) :
    (FRep.pi fun m => FRep.pi fun n => FRep.pi (X m n)).dim =
      ∑ m, ∑ n, c m n * d m n := by
  simp only [FRep.dim_pi, h, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]

include ha hb in
theorem dim_coinv_tensor :
    (A.tensor B).coinv.dim = ∑ m : Fin a, ∑ n : Fin b,
      (min m.val n.val + 1) * ((A.top m).dim * (B.top n).dim) := by
  refine (dim_char (A.char_coinv_tensor B ha hb)).trans ?_
  refine dim3 fun m n i => ?_
  rw [FRep.dim_tateWeil, FRep.dim_tensor]

include ha hb in
theorem dim_ker_tensor :
    (A.tensor B).ker.dim = ∑ m : Fin a, ∑ n : Fin b,
      (min m.val n.val + 1) * ((A.top m).dim * (B.top n).dim) := by
  rw [dim_ker, dim_coinv_tensor A B ha hb]

variable {x : k} {g : W}

omit [Field k] [CharZero k] in
private theorem mem_sum {ι : Type*} [Fintype ι] {f : ι → Multiset k}
    (i : ι) (h : x ∈ f i) : x ∈ ∑ j, f j :=
  Multiset.mem_sum.mpr ⟨i, Finset.mem_univ _, h⟩

theorem mem_roots_coinv_tensor_iff :
    x ∈ (A.tensor B).coinv.roots g ↔
      ∃ (m n : ℕ) (i : Fin (min m n + 1)),
        x ∈ (((A.top m).tensor (B.top n)).tateWeil i.val).roots g := by
  constructor
  · simp only [roots_coinv_tensor A B A.N_pow_dim B.N_pow_dim, Multiset.mem_sum,
      Finset.mem_univ, true_and]
    exact fun ⟨m, n, h⟩ => ⟨m.val, n.val, h⟩
  · rintro ⟨m, n, i, h⟩
    rw [roots_coinv_tensor A B (A.N_pow_large (le_max_right (m+1) _))
      (B.N_pow_large (le_max_right (n+1) _))]
    refine mem_sum ⟨m, by omega⟩ (mem_sum ⟨n, by omega⟩ ?_)
    dsimp only
    exact mem_sum i h

theorem mem_roots_ker_tensor_iff :
    x ∈ (A.tensor B).ker.roots g ↔
      ∃ (m n : ℕ) (i : Fin (min m n + 1)),
        x ∈ (((A.top m).tensor (B.top n)).tateWeil ((m : ℤ) + n - i.val)).roots g := by
  constructor
  · simp only [roots_ker_tensor A B A.N_pow_dim B.N_pow_dim, Multiset.mem_sum,
      Finset.mem_univ, true_and]
    exact fun ⟨m, n, h⟩ => ⟨m.val, n.val, h⟩
  · rintro ⟨m, n, i, h⟩
    rw [roots_ker_tensor A B (A.N_pow_large (le_max_right (m+1) _))
      (B.N_pow_large (le_max_right (n+1) _))]
    refine mem_sum ⟨m, by omega⟩ (mem_sum ⟨n, by omega⟩ ?_)
    dsimp only
    exact mem_sum i h

end OAI.NumberTheory.Langlands.WD
