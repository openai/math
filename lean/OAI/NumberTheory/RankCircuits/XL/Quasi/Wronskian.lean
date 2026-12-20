module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Order

/-!
# Wronskians

A determinant extension lemma: Serre rows; append a column with
jets zero at the previous witnessing point. For vanishing properties
we use OAI.NumberTheory.Transcendence.Exponential.ME.Order.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane hiding I
open CongruenceSubgroup Complex ModularForm Derivative
open scoped MatrixGroups Real Manifold Topology

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular
open Module

namespace Wr

/-- Weight of row `i`. -/
def weight (i : ℕ) : ℤ := 2 * i

/-- Successive Serre jets from weight zero. -/
def jet : ℕ → (ℍ → ℂ) → (ℍ → ℂ)
  | 0, f => f
  | i+1, f => serreDerivative (weight i) (jet i f)

variable {f : ℍ → ℂ} {N : ℕ}

lemma jet_log (hf : LogQ N f) (i : ℕ) : LogQ N (jet i f) := by
  induction i with
  | zero => exact hf
  | succ i ih => exact ih.serre _

lemma jet_slash (hf : LogQ N f) (i : ℕ) (γ : SL(2,ℤ)) :
    (jet i f) ∣[weight i] γ = jet i (f ∣[(0:ℤ)] γ) := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [jet, show weight (i+1) = weight i + 2 by unfold weight; push_cast; ring,
        serreDerivative_slash_equivariant (jet_log hf i).holo, ih, jet]

lemma jet_fall (hf : LogQ N f) (hne : f ≠ 0) (z : ℍ) (n : ℕ)
    (hz : ∀ i < n, jet i f z = 0) :
    ord z (jet n f) ≠ ⊤ ∧ ∀ i < n, ord z (jet n f) < ord z (jet i f) := by
  induction n with
  | zero => exact ⟨mt (ord_eq_top hf.holo).mp hne, by simp⟩
  | succ n ih =>
      obtain ⟨ht, hlt⟩ := ih (fun i hi => hz i (by omega))
      have e : ord z (jet (n+1) f) + 1 = ord z (jet n f) :=
        ord_serre _ (jet_log hf n).holo (hz n (by omega))
      have nt : ord z (jet (n+1) f) ≠ ⊤ := by
        intro he; exact ht (by rw [← e, he, top_add])
      have lt : ord z (jet (n+1) f) < ord z (jet n f) := by
        rw [← e]; exact (ENat.lt_add_one_iff nt).mpr le_rfl
      refine ⟨nt, fun i hi => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact lt.trans (hlt i h)
      · exact lt

lemma ord_sum_gt {α : Type} (f : α → ℍ → ℂ) (z : ℍ) {m : ℕ∞} (hm : m ≠ ⊤)
    (h : ∀ i, m < ord z (f i)) (s : Finset α) :
    m < ord z (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [ord_zero] using (lt_top_iff_ne_top.mpr hm)
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (lt_min (h i) ih).trans_le le_ord_add

variable {V : Submodule ℂ (ℍ → ℂ)}

/-- Log-admissible space. -/
def Space (V : Submodule ℂ (ℍ → ℂ)) : Prop := ∀ f : V, LogQ 0 f

lemma Space.jet_diff (hV : Space V) (f : V) (i : ℕ) : MDiff (jet i f) :=
  (jet_log (hV f) i).holo

def Space.jetLin (hV : Space V) (i : ℕ) : V →ₗ[ℂ] ℍ → ℂ where
  toFun f := jet i f
  map_add' f g := by
    induction i with
    | zero => rfl
    | succ i ih =>
        simp only [jet, ih, serreDerivative_add _ (hV.jet_diff f i) (hV.jet_diff g i)]
  map_smul' c f := by
    rw [RingHom.id_apply]
    induction i with
    | zero => rfl
    | succ i ih => simp only [jet, ih, serreDerivative_smul _ _ (hV.jet_diff f i)]

def Space.evalJets (hV : Space V) (z : ℍ) (n : ℕ) : V →ₗ[ℂ] Fin n → ℂ :=
  LinearMap.pi fun i => (LinearMap.proj z).comp (hV.jetLin i)

variable {n : ℕ}

/-- The Wronskian matrix, column per given function. -/
def rows (f : Fin n → V) : Matrix (Fin n) (Fin n) (ℍ → ℂ) :=
  Matrix.of fun i j => jet i (f j)

lemma rows_apply (f : Fin n → V) (i j) : rows f i j = jet i (f j) := rfl

lemma log_det (M : Matrix (Fin n) (Fin n) (ℍ → ℂ))
    (h : ∀ i j, LogQ 0 (M i j)) : LogQ 0 M.det := by
  have h' := Vanish.det (v := none) M (fun _ => 0) h
  rw [Finset.sum_const_zero] at h'
  exact h'

lemma Space.extend (hV : Space V) (f : Fin n → V) (z : ℍ)
    (hz : (rows f).det z ≠ 0) (g : V) (hg : g ≠ 0)
    (he : hV.evalJets z n g = 0) :
    (rows (Fin.snoc f g)).det ≠ 0 := by
  have hjet (i : ℕ) (hi : i < n) : jet i g z = 0 := congrFun he ⟨i,hi⟩
  obtain ⟨nt,hlt⟩ := jet_fall (hV g) (fun e => hg (Subtype.ext e)) z n hjet
  let M := rows (Fin.snoc f g)
  let cof (i : Fin (n+1)) :=
    (-1)^(i.val+n) * (M.submatrix i.succAbove Fin.castSucc).det
  have hcof (i) : MDiff (cof i) := by
    have hin : MDiff ((-1 : ℍ → ℂ)^(i.val+n)) :=
      mdifferentiable_const (c := ((-1 : ℂ)^(i.val+n)))
    exact hin.mul (log_det _ (fun _ _ => jet_log (hV _) _)).holo
  have ecof : cof (Fin.last n) = (rows f).det := by
    have mat : M.submatrix Fin.castSucc Fin.castSucc = rows f := by
      ext i j z
      simp only [M,Matrix.submatrix_apply, rows_apply, Fin.snoc_castSucc,
        Fin.val_castSucc]
    unfold cof
    rw [Fin.succAbove_last, Fin.val_last, (show Even (n+n) from ⟨_,rfl⟩).neg_one_pow,
      mat, one_mul]
  let term (i : Fin (n+1)) := jet i g * cof i
  have et : M.det = ∑ i, term i := by
    rw [Matrix.det_succ_column M (Fin.last n), Fin.succAbove_last]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show M i (Fin.last n) = jet i g by unfold M; rw [rows_apply, Fin.snoc_last],
      Fin.val_last, mul_comm _ (jet i g), mul_assoc]
  have last : ord z (term (Fin.last n)) = ord z (jet n g) := by
    have hc : cof (Fin.last n) z ≠ 0 := ecof.symm ▸ hz
    unfold term
    rw [ord_mul (hV.jet_diff _ _) (hcof _), (ord_eq_zero (hcof _)).mpr hc, add_zero, Fin.val_last]
  have lead : ord z M.det = ord z (jet n g) := by
    rw [et, Fin.sum_univ_castSucc, add_comm, ord_add_of_lt, last]
    rw [last]
    refine ord_sum_gt _ z nt (fun i => ?_) _
    dsimp only [term]
    rw [ord_mul (hV.jet_diff _ _) (hcof _)]
    exact (hlt i i.isLt).trans_le le_self_add
  exact fun e => nt (lead.symm.trans (by change M.det = 0 at e; rw [e, ord_zero]))

lemma Space.exists_prescribed (hV : Space V)
    (g : V) (hg : g ≠ 0) (hn : 0 < n) (hd : n ≤ finrank ℂ V) :
    ∃ f : Fin n → V, (∃ i, f i = g) ∧ (rows f).det ≠ 0 := by
  induction n with
  | zero => cases hn
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h|h
      · subst n
        refine ⟨fun _ => g, ⟨0,rfl⟩, ?_⟩
        rw [Matrix.det_fin_one, rows_apply, Fin.val_zero, jet]
        exact fun e => hg (Subtype.ext e)
      obtain ⟨f,⟨i,hi⟩,hne⟩ := ih h (by omega)
      obtain ⟨z,hz⟩ := Function.ne_iff.mp hne
      have nt : ¬Function.Injective (hV.evalJets z n) := by
        intro inj
        have := LinearMap.finrank_le_finrank_of_injective inj
        simp at this
        omega
      rw [injective_iff_map_eq_zero] at nt
      push Not at nt
      obtain ⟨x,hx,hx'⟩ := nt
      exact ⟨Fin.snoc f x, ⟨i.castSucc, by rw [Fin.snoc_castSucc, hi]⟩,
        hV.extend f z hz x hx' hx⟩

lemma Space.independent (hV : Space V)
    (f : Fin n → V) (h : (rows f).det ≠ 0) :
    LinearIndependent ℂ f := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp h
  let e := Pi.evalRingHom (fun _ : ℍ => ℂ) z
  change e (rows f).det ≠ 0 at hz
  rw [RingHom.map_det] at hz
  exact LinearIndependent.of_comp (hV.evalJets z n)
    (Matrix.linearIndependent_cols_of_det_ne_zero hz)

end Wr
end OAI.NumberTheory.RankCircuits.XL.Quasi
