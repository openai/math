module

public import OAI.NumberTheory.RankCircuits.XL.Gal.RegSign
public import OAI.NumberTheory.RankCircuits.XL.Gal.Bead

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

namespace Still

section

variable {K : Type*} [Field K]

lemma scalar_diag {s q : K} (hs : s^2 = 1) {F : Mat K}
    (ht : F.trace = s*(q+1)) (hd : F.det = q) (hsf : Scalar F) :
    F = s • 1 ∧ q = 1 := by
  obtain ⟨a,rfl⟩ := hsf
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, Nat.cast_ofNat] at ht
  have e : (a-s)^2 = 0 := by
    linear_combination hd - s*ht - q*hs
  obtain rfl := sub_eq_zero.mp (sq_eq_zero_iff.mp e)
  exact ⟨rfl, hd.symm.trans hs⟩

lemma sign_sq (s : ℤˣ) : (((s : ℤ) : K))^2 = 1 := by
  rcases Int.units_eq_one_or s with rfl|rfl <;> simp

lemma column {s q : K} (hs : s^2 = 1) {F : Mat K}
    (ht : F.trace = s*(q+1)) (hd : F.det = q) :
    (F - (s*q) • 1) * (F - s • 1) = 0 := by
  have e : F * F = F.trace • F - F.det • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  rw [mul_sub, sub_mul, e, ht, mul_add, mul_one, add_smul, hd, smul_mul_assoc,
    one_mul, mul_smul_comm, mul_one, smul_sub, smul_smul, ← mul_assoc, ← sq, hs, one_mul]
  abel

lemma column_swap {B X Y : Mat K} (h : B ≠ 0)
    (hx : B*X = 0) (hy : B*Y = 0) (i j r s : Fin 2) :
    X i j * Y r s = X r j * Y i s := by
  by_cases e : i = r
  · rw [e]
  by_contra ne
  apply h
  ext k l
  have get (M : Mat K) (hm : B*M = 0) (j : Fin 2) :
      B k i * M i j + B k r * M r j = 0 := by
    have eq : (B * M) k j = 0 := by rw [hm]; rfl
    rw [Matrix.mul_apply, Fin.sum_univ_two] at eq
    rcases (show (i=0 ∧ r=1) ∨ (i=1 ∧ r=0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact eq
    · rwa [add_comm]
  rw [Matrix.zero_apply]
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
  rcases (show l=i ∨ l=r by omega) with e'|e' <;> rw [e']
  · linear_combination Y r s * get X hx j - X r j * get Y hy s
  · linear_combination X i j * get Y hy s - Y i s * get X hx j

end

namespace Flat

variable {p q : Nat.Primes} {r : LRes p q}

def raw (s : ℤˣ) (V : Lifting r) : Bool → Mat (QL p)
  | false => V.rho (frob q) - (((s : ℤ) : QL p)) • 1
  | true => V.rho (tau q) - 1

open scoped Matrix

def twist (s : ℤˣ) (V : Lifting r) (a : Bool) : Mat (QL p) :=
  raw s V a * !![0, 1; -1, 0]

def bead (s : ℤˣ) (t : Bead.Index) (V : Lifting r) := twist s V t.1 t.2.1 t.2.2

variable {s : ℤˣ} {V : Lifting r}

lemma twist_zero (i : Fin 2) (a : Bool) :
    twist s V a i 0 = -raw s V a i 1 := by simp [twist, Matrix.mul_apply, Fin.sum_univ_two]

lemma twist_one (i : Fin 2) (a : Bool) :
    twist s V a i 1 = raw s V a i 0 := by simp [twist, Matrix.mul_apply, Fin.sum_univ_two]

lemma frob_det (hne : q ≠ p) (V : Lifting r) :
    (V.rho (frob q)).det = q.val := by
  rw [V.det, locCyc, MonoidHom.comp_apply, cycl_frob hne.symm, map_natCast]

lemma scalar_base (hne : q ≠ p) (hs : Scalar (r.rho (frob q))) (hv : V.StSign s) :
    r.rho (frob q) = (((s : ℤ) : ZMod p)) • 1 ∧ (q.val : ZMod p) = 1 :=
  scalar_diag (sign_sq _)
    ((V.reduces_tr (frob q)).unique (by
      rw [hv.2]
      exact (Reduces.intCast _).mul ((Reduces.natCast _).add .one)))
    ((V.reduction (frob q)).det.unique (by rw [frob_det hne]; exact .natCast _)) hs

lemma small (hur : r.Ur) (he : r.rho (frob q) = (((s : ℤ) : ZMod p)) • 1)
    (t : Bead.Index) : ‖bead s t V‖ < 1 := by
  have h (a : Bool) : MatRed (raw s V a) 0 := by
    cases a with
    | false =>
      have h := (V.reduction (frob q)).sub (MatRed.one.smul (Reduces.intCast (s : ℤ)))
      rw [he, sub_self] at h
      exact h
    | true =>
      have h := (V.reduction (tau q)).sub MatRed.one
      rw [hur _ (tau_mem q), sub_self] at h
      exact h
  obtain ⟨a,i,j⟩ := t
  change ‖twist s V a i j‖ < 1
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rw [twist_zero, norm_neg]
    exact reduces_zero.mp (h a i _)
  · rw [twist_one]
    exact reduces_zero.mp (h a i _)

lemma trace_raw (hv : V.StSign s) (a : Bool) :
    (raw s V a).trace = if a then 0 else (((s : ℤ) : QL p)) * (q.val - 1) := by
  cases a
  · rw [raw, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, Nat.cast_ofNat, ← Lifting.tr, hv.2, ite_eq_right (by decide)]
    ring
  · rw [raw, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
      ite_eq_left rfl, sub_eq_zero]
    exact congrFun hv.1 ⟨_,tau_mem q⟩

lemma swap (L : LodeLaw r) (hne : q ≠ p) (hv : V.StSign s) (a b i j u v) :
    bead s (a,i,j) V * bead s (b,u,v) V = bead s (a,u,j) V * bead s (b,i,v) V := by
  let B := V.rho (frob q) - ((((s : ℤ) : QL p)) * q.val) • 1
  have ne : B ≠ 0 := by
    intro h
    have e := (scalar_diag (sign_sq _) hv.2 (frob_det hne V) ⟨_, sub_eq_zero.mp h⟩).2
    exact q.2.ne_one (by exact_mod_cast e)
  have kill (a : Bool) : B * twist s V a = 0 := by
    rw [twist, ← mul_assoc]
    suffices B * raw s V a = 0 by rw [this, zero_mul]
    cases a
    · exact column (sign_sq _) hv.2 (frob_det hne V)
    · dsimp only [B,raw]
      rw [sub_mul, L.st_column V hv, smul_mul_assoc, one_mul, sub_self]
  exact column_swap ne (kill a) (kill b) i j u v

variable {ι : Type} {z : ι → Lifting r}
open Wash

lemma trace_deep (hq : (q.val : ZMod p) = 1) (hz : ∀ k, (z k).StSign s) (a) :
    (fun k => (raw s (z k) a).trace) ∈
      Bead.tone.deep p (fun t => bead s t ∘ z) 2 := by
  obtain ⟨m, hm⟩ : (p.val : ℤ) ∣ ((q.val : ℤ) - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by rw [Int.cast_sub, Int.cast_natCast,
      Int.cast_one, hq, sub_self])
  let b : ℤ := if a then 0 else s * m
  have e : (fun k => (raw s (z k) a).trace) = b • (p.val : ι → QL p) := by
    have hm' : (q.val : QL p) - 1 = p.val * (m : QL p) := by exact_mod_cast hm
    funext k
    rw [trace_raw (hz k), hm', Pi.smul_apply, Pi.natCast_apply, zsmul_eq_mul]
    dsimp only [b]
    split
    · rw [Int.cast_zero, zero_mul]
    · rw [Int.cast_mul]; ring
  rw [e]
  exact zsmul_mem (Weight.prime_mem_deep _ _ _ (by decide)) _

lemma ties (L : LodeLaw r) (hne : q ≠ p) (hq : (q.val : ZMod p) = 1)
    (hz : ∀ k, (z k).StSign s) :
    Ties p Bead.tone (fun t => bead s t ∘ z) := by
  apply Bead.Moves.ties
  constructor
  · intro a i j
    have base : Dye p Bead.tone.toWeight (fun t => bead s t ∘ z)
        [some (a,0,1)] [some (a,1,0)] := by
      refine ⟨rfl, 1, ?_⟩
      simp only [stain_cons, stain_nil, drop_some, mul_one, Units.val_one, one_smul]
      have e : bead s (a,0,1) ∘ z - bead s (a,1,0) ∘ z =
          fun k => (raw s (z k) a).trace := by
        funext k
        change twist s (z k) a 0 1 - twist s (z k) a 1 0 = _
        rw [twist_one, twist_zero, sub_neg_eq_add, Matrix.trace_fin_two]
      rw [e]
      exact trace_deep hq hz a
    fin_cases i <;> fin_cases j
    · exact .refl _
    · exact base
    · exact base.symm
    · exact .refl _
  · intro a b i j u v
    refine Dye.of_eq rfl ?_
    simp only [stain_cons, stain_nil, drop_some, mul_one]
    exact funext (fun k => swap L hne (hz k) ..)

lemma raw_iff {R : Subalgebra ℤ_[p] (ι → QL p)} :
    (∀ t, bead s t ∘ z ∈ R) ↔ (∀ a, MatIn R (fun k => raw s (z k) a)) := by
  constructor
  · intro h a i j
    have t (m) : (fun k => twist s (z k) a i m) ∈ R := h (a,i,m)
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · simpa only [twist_one] using t 1
    · have e := t 0
      simp only [twist_zero] at e
      exact neg_mem_iff.mp e
  · rintro h ⟨a,i,j⟩
    change (fun k => twist s (z k) a i j) ∈ R
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · simp only [twist_zero]
      exact R.neg_mem (h a i 1)
    · simp only [twist_one]
      exact h a i 0

lemma generation [Finite ι] (L : LodeLaw r) (hur : r.Ur)
    {R : Subalgebra ℤ_[p] (ι → QL p)} :
    EntriesIn R z ↔ ∀ t, bead s t ∘ z ∈ R := by
  rw [raw_iff]
  have S : MatIn R (fun _ => (((s : ℤ) : QL p)) • 1) := by
    intro i j
    change (fun _ => (_ : QL p) * _) ∈ R
    exact R.mul_mem (intCast_mem _ _) (MatIn.one i j)
  constructor
  · rintro h (_|_) i j
    · exact R.sub_mem (h _ i j) (S i j)
    · exact R.sub_mem (h _ i j) (MatIn.one i j)
  intro h
  apply pool_test
  intro T ht
  have kill (g) (hg : MatIn R (fun k => (z k).rho g)) : T.jet g = 0 :=
    (T.jet_tick g).zero_iff.mpr (fun i j => ht ⟨pool_in z g i j, hg i j⟩)
  refine jet_ext T.isJet r.tangent.zero_mem (tap_wild L hur T) (kill _ ?_) (kill _ ?_)
  · simpa only [raw, sub_add_cancel] using (h true).add MatIn.one
  · simpa only [raw, sub_add_cancel] using (h false).add S

end Flat
open Flat

theorem st_flat {p q : Nat.Primes} {r : LRes p q} (L : LodeLaw r) (hne : q ≠ p)
    (b : Gauge r) (hur : r.Ur) (hs : Scalar (r.rho (frob q))) {s} {V : Lifting r}
    (hv : V.StSign s) :
    Nonempty (Chart b {W | W.StSign s}) := by
  obtain ⟨he,hq⟩ := scalar_base hne hs hv
  refine ⟨{ Index := Bead.Index
            Labels := Option Bool
            finiteIndex := inferInstance
            finiteLabels := inferInstance
            dim := ?_
            tone := Bead.tone
            clear := fun _ => Bead.clear
            coord := fun t => bead s t ∘ b.slice
            small := fun _ => small hur he
            generation := fun _ => generation L hur
            ties := fun hz => ties L hne hq (fun k => (b.slice_stSign ..).mpr (hz k)) }⟩
  rw [ite_eq_right hne, h0_scalar hur hs, Nat.card_eq_fintype_card]
  simp

end Still

end OAI.NumberTheory.RankCircuits.XL.Gal
