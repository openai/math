module

public import OAI.NumberTheory.ShaFiniteness.Jets.Patch
public import OAI.NumberTheory.ShaFiniteness.Jets.Arc

/-! # Reparameterization identity and ordinary path comparison -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Jet Classical Module
open scoped Matrix

variable {E : Geo} {K : Amb} {k : ℕ}

namespace Jet

def rows (S : End ℂ (Jet k ℂ)) {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix (ι × Fin k) (ι × Fin k) ℂ :=
  separate (fun _ => scan S)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


lemma rows_apply (S : End ℂ (Jet k ℂ)) (x y : ι × Fin k) :
    rows S x y = if x.1 = y.1 then cf x.2.rev (S (ind ^ y.2.rev.val)) else 0 := by
  rw [rows, separate_apply, scan_apply]

lemma change_flat (S : Jet k ℂ →ₐ[ℂ] Jet k ℂ) (M : Matrix ι ι (Jet k ℂ)) :
    rows S.toLinearMap * flat M = flat (M.map S) * rows S.toLinearMap := by
  ext x y
  rw [rows, separate_mul, mul_separate]
  have e := congrArg (fun N => N x.2 y.2) (scan_toe S (M x.1 y.1))
  simpa only [flat_apply, Matrix.map_apply, Matrix.mul_apply] using e

lemma rows_inverse (S : Jet k ℂ ≃ₐ[ℂ] Jet k ℂ) :
    rows (ι := ι) S.toAlgHom.toLinearMap * rows S.symm.toAlgHom.toLinearMap = 1 := by
  rw [rows, rows, ← map_mul, ← map_one separate]
  congr 1
  funext i
  rw [Pi.mul_apply, ← map_mul, Pi.one_apply, ← map_one scan]
  exact congrArg scan (LinearMap.ext S.apply_symm_apply)

lemma rows_unit (S : Jet k ℂ ≃ₐ[ℂ] Jet k ℂ) :
    IsUnit (rows (ι := ι) S.toAlgHom.toLinearMap) :=
  IsUnit.of_mul_eq_one _ (rows_inverse S)

lemma rows_upper (S : Jet k ℂ →ₐ[ℂ] Jet k ℂ) (x y : ι × Fin k)
    (h : y.2 < x.2) : rows S.toLinearMap x y = 0 := by
  rw [rows, separate_apply]; split
  · apply scan_upper _ _ h
    have : NeZero k := ⟨by omega⟩
    rw [ind_dvd, ← augmentation_eq]
    exact eq_zero_of_pow_eq_zero (n := k) (by rw [← map_pow, ← map_pow, ind_pow, map_zero, map_zero])
  · rfl

end Jet

variable {d j : ℕ} [NeZero d]

lemma Packet.reparam (H : Packet E d j) (a : Arc E K) (L : Chart E 0) (k) :
    flat (H.transfer (a.read k)) =
      rows (a.change L k).toAlgHom.toLinearMap *
        flat (H.transfer (L.jet k)) *
        rows (a.change L k).symm.toAlgHom.toLinearMap := by
  rw [change_flat, ← H.transfer_post H.clear0, a.post_change,
    mul_assoc, rows_inverse, mul_one]

namespace Patch

variable {n : ℕ} {b c : Pt} (p : Patch E K d n 0 b c)
  (a : Arc E K) (L : Chart E 0)

def before (j k) :=
  flat (p.left (a.read k) j) * rows (a.change L k).toAlgHom.toLinearMap

def after (j k) :=
  rows (a.change L k).symm.toAlgHom.toLinearMap * flat (p.right (Jet k ℂ) j)

lemma before_unit (j k) : IsUnit (p.before a L j k) :=
  ((p.left_unit _ _).map flat).mul (rows_unit _)

lemma after_unit (j k) : IsUnit (p.after a L j k) :=
  (rows_unit _).mul ((p.right_unit _).map flat)

/-- Path via reference-test comparison (before twisting by controlled gates).
For an ordinary switch term with center `P`, use a patch to restore
the test poles after the initial center translation. -/
theorem ordinary (hj : n ∣ j) (k) (H G : Packet E d j) {P} (h : H.Safe P)
    (hb : H.b + d • P = b) (hc : G.b = c) :
    (flat (H.transfer (along P (some a) k)) -
      p.before a L j k * flat (G.transfer (L.jet k)) * p.after a L j k *
        flat ((H.center P).map (con k))).rank ≤ (j/n * d^2) * k := by
  have ht := p.compare hj (H.slide h) G (H.slide h).clear0 G.clear0 hb hc (a.read k)
  have hr := (ht.right ((H.center P).map (con k))).flat_rank
  rw [sub_mul, ← Jet.algebraMap_eq, H.slide_transfer h _ (add_zero _) h.clear,
      map_sub, map_mul, map_mul, map_mul, G.reparam a L] at hr
  simpa only [Jet.algebraMap_eq, along, before, after, mul_assoc] using hr

end Patch
end OAI.NumberTheory.ShaFiniteness.Jets
