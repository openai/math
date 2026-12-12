module

public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Sheets
public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Relabel

/-! # Averaging worksheets and jets on the marked surface -/

@[expose] public noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

namespace Build
open PowerSeries

abbrev Ride (p : Point A Z) (x : p.Sheets) (z : ℂ) := A.directSection p.base x z

lemma ride_self (p : Point A Z) (x : p.Sheets) : Ride p x p.z = x.val := by simp [Ride, Point.z]

lemma analytic_ride (p : Point A Z) (x : p.Sheets) (b : A) {t : ℂ}
    (h : segment ℝ p.z t ⊆ Base L) :
    AnalyticAt ℂ (fun z => Ride p x z b) t :=
  A.analytic_directSection (x := p.base) x h b

lemma seg_self (p : Point A Z) : segment ℝ p.z p.z ⊆ Base L := by
  simp [p.base.property, Point.z]

lemma series_ride (p : Point A Z) (x : p.Sheets) (b : A) :
    taylorSeries p.z (fun z => Ride p x z b) = A.taylor x.val b := by
  rw [A.taylorSeries_eq_taylor _ (fun a => analytic_ride p x a (seg_self p)), ride_self]
  exact ((isOpen_U _).eventually_mem p.base.property).mono fun _ h =>
    A.z_directSection (x := p.base) x h

variable [DecidableEq Z]

def mix (p w : Point A Z) (f : p.Sheets → w.Sheets → ℂ) : Matrix Z Z ℂ :=
  (A.deg : ℂ)⁻¹ • ∑ x, ∑ y,
    f x y • (w.mark y * (p.mark x)⁻¹).pmat ℂ

lemma mix_band (p w : Point A Z) (f : p.Sheets → w.Sheets → ℂ) :
    mix p w f ∈ Band p w := by
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro x _
  apply Submodule.sum_mem
  intro y _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨x,y,rfl⟩

lemma wave_move (p w : Point A Z) (a b q : ℂ) (D j i : ℕ) :
    wave (p.move a) (w.move b) q D j i =
      mix p w (fun x y => sheet (Ride p x a) (Ride w y b) q D j i) := by
  unfold wave mix
  congr 1
  let E : p.Sheets ≃ (p.move a).Sheets := A.monodromy (direct p.base _)
  let F : w.Sheets ≃ (w.move b).Sheets := A.monodromy (direct w.base _)
  symm
  refine Fintype.sum_equiv E _ _ fun x => Fintype.sum_equiv F _ _ fun y => ?_
  change _ = _ • (w.mark (F.symm (F y)) * (p.mark (E.symm (E x)))⁻¹).pmat ℂ
  rw [E.symm_apply_apply, F.symm_apply_apply]
  rfl

lemma mix_apply (p w : Point A Z) (f : p.Sheets → w.Sheets → ℂ) (a b : Z) :
    mix p w f a b = (A.deg : ℂ)⁻¹ *
      ∑ x, ∑ y, (w.mark y * (p.mark x)⁻¹).pmat ℂ a b * f x y := by
  simp [mix, Matrix.sum_apply, mul_comm]

lemma jet_mix (p w : Point A Z) (f : p.Sheets → w.Sheets → ℂ → ℂ) {z}
    (hf : ∀ x y, AnalyticAt ℂ (f x y) z) (a b : Z) :
    AnalyticAt ℂ (fun t => mix p w (fun x y => f x y t) a b) z ∧
    ∀ n, coeff n (taylorSeries z (fun t => mix p w (fun x y => f x y t) a b)) =
      mix p w (fun x y => coeff n (taylorSeries z (f x y))) a b := by
  simp only [mix_apply]
  constructor
  · fun_prop
  intro n
  rw [taylorSeries_const_mul, coeff_C_mul, taylorSeries_fun_sum, map_sum]
  · congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [taylorSeries_fun_sum, map_sum]
    · simp only [taylorSeries_const_mul, coeff_C_mul]
    · intros; fun_prop
  · intros; fun_prop

def lift (p : Point A Z) (x : p.Sheets) (α : ℂ → ℂ) (z : ℂ) (a : A) : ℂ⟦X⟧ :=
  taylorSeries z (fun t => Ride p x (α t) a)

lemma jet_wave (p w : Point A Z) (D j i : ℕ) (a b : Z)
    {α β q : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ α z) (hb : AnalyticAt ℂ β z) (hq : AnalyticAt ℂ q z)
    (hα : segment ℝ p.z (α z) ⊆ Base L) (hβ : segment ℝ w.z (β z) ⊆ Base L) :
    let g := fun t => wave (p.move (α t)) (w.move (β t)) (q t) D j i a b
    AnalyticAt ℂ g z ∧
    ∀ n, coeff n (taylorSeries z g) = mix p w (fun x y => coeff n
      (join (lift p x α z) (lift w y β z) (taylorSeries z q) D j i)) a b := by
  simp only [wave_move]
  have H (x : p.Sheets) (y : w.Sheets) := jet_sheet
    (x := fun t => Ride p x (α t)) (y := fun t => Ride w y (β t))
    (fun c => (analytic_ride p x c hα).comp ha)
    (fun c => (analytic_ride w y c hβ).comp hb) hq D j i
  obtain ⟨hg, e⟩ := jet_mix p w _ (fun x y => (H x y).1) a b
  refine ⟨hg, fun n => ?_⟩
  rw [e]
  simp_rw [fun x y => (H x y).2]
  rfl

lemma analytic_air_entry (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z)
    {z : ℂ} (hz : segment ℝ w.z z ⊆ Base L) (a : Z) (b : Fin D × Z) :
    AnalyticAt ℂ (fun t => sheetTransport p q D (w.move t) a b) z := by
  simpa using! (jet_wave p w D b.1 0 a b.2
    analyticAt_const analyticAt_id (q := fun _ => q) analyticAt_const (seg_self p) hz).1

lemma coeff_sheetTransport (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z)
    (a : Z) (b : Fin D × Z) (n : ℕ) :
    coeff n (taylorSeries w.z (fun t => sheetTransport p q D (w.move t) a b)) =
      wave p w q D b.1 n a b.2 := by
  have ex (x : p.Sheets) : lift p x (fun _ => p.z) w.z = C ∘ x.val := by
    funext c; simp only [lift, ride_self, taylorSeries_const, Function.comp_apply]
  have ey (y : w.Sheets) : lift w y id w.z = A.taylor y.val := by
    funext c; exact series_ride w y c
  have h := (jet_wave p w D b.1 0 a b.2
    analyticAt_const analyticAt_id (q := fun _ => q)
      analyticAt_const (seg_self p) (seg_self w)).2 n
  simpa only [Point.move_self, ex, ey, taylorSeries_const, join_air_coeff] using! h

lemma coeff_exactTransport (p q : Point A Z) (D : ℕ) (a b : Fin D × Z) :
    coeff a.1.val (taylorSeries q.z (fun t => sheetTransport p q.z D (q.move t) a.2 b)) =
      exactTransport p q D a b := coeff_sheetTransport p q.z D q a.2 b a.1

lemma principal (hA : 0 < A.deg) (p : Point A Z) (q : ℂ) (D : ℕ)
    (a : Z) (b : Fin D × Z) (n : ℕ) (hn : n < 2*D) :
    coeff n (taylorSeries p.z (fun t => sheetTransport p q D (p.move t) a b -
      if a = b.2 then (t-q)^b.1.val else 0)) = 0 := by
  rw [taylorSeries_fun_sub (analytic_air_entry _ _ _ _ (seg_self p) a b),
    map_sub, coeff_sheetTransport, wave_same hA p q D b.1 n hn]
  · simp only [Matrix.smul_apply, Matrix.one_apply]
    split_ifs
    · rw [taylorSeries_fun_pow, taylorSeries_fun_sub,
        taylorSeries_fun_id, taylorSeries_const, map_sub, add_sub_assoc,
        smul_eq_mul, mul_one, sub_self] <;> fun_prop
    · simp
  · split_ifs <;> fun_prop

lemma jet_exactTransport (p w : Point A Z) (D : ℕ) (a b : Fin D × Z)
    {α β : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ α z) (hb : AnalyticAt ℂ β z)
    (hα : segment ℝ p.z (α z) ⊆ Base L) (hβ : segment ℝ w.z (β z) ⊆ Base L) :
    let g := fun t => exactTransport (p.move (α t)) (w.move (β t)) D a b
    AnalyticAt ℂ g z ∧
    ∀ n, coeff n (taylorSeries z g) = mix p w (fun x y => coeff n
      (join (lift p x α z) (lift w y β z) (taylorSeries z β) D b.1 a.1)) a.2 b.2 := by
  intro g
  obtain ⟨h,k⟩ := jet_wave p w D b.1 a.1 a.2 b.2 ha hb hb hα hβ
  have e : g =ᶠ[𝓝 z] (fun t => wave (p.move (α t)) (w.move (β t)) (β t) D b.1 a.1 a.2 b.2) := by
    filter_upwards [hb.continuousAt.eventually
      ((isOpen_U _).eventually_mem (hβ (right_mem_segment ..)))] with t ht
    simp only [g, exactTransport, Matrix.of_apply, w.move_z ht]
  exact ⟨h.congr e.symm, by rw [taylorSeries_congr e]; exact k⟩

end Build

def Vertex.path (P : Vertex A Z) (s : ℂ) := P.z + s * P.slope

@[simp] lemma Vertex.path_zero (P : Vertex A Z) : P.path 0 = P.z := by simp [path]

lemma Vertex.path_analytic (P : Vertex A Z) (s : ℂ) : AnalyticAt ℂ P.path s := by
  unfold Vertex.path; fun_prop

namespace Build
open PowerSeries

/-- Scalar power series whose truncations enter the trip. -/
def curl (P Q : Vertex A Z) (D j i : ℕ) (x : P.Sheets) (y : Q.Sheets) : ℂ⟦X⟧ :=
  join (lift P.toPoint x P.path 0) (lift Q.toPoint y Q.path 0)
    (taylorSeries 0 Q.path) D j i

variable [DecidableEq Z]

lemma trip_coeff (P Q : Vertex A Z) (D M : ℕ) {n : ℕ} (hn : n ≤ M)
    (a b : Fin D × Z) :
    (trip P Q D M a b).coeff n = mix P.toPoint Q.toPoint
      (fun x y => coeff n (curl P Q D b.1 a.1 x y)) a.2 b.2 := by
  rw [trip, Matrix.of_apply, coeff_trunc, ite_eq_left (Nat.lt_succ_of_le hn)]
  exact (jet_exactTransport P.toPoint Q.toPoint D a b
    (P.path_analytic 0) (Q.path_analytic 0)
    (by rw [P.path_zero]; exact seg_self _)
    (by rw [Q.path_zero]; exact seg_self _)).2 n

lemma trip_degree (P Q : Vertex A Z) (D M : ℕ) (a b : Fin D × Z) :
    (trip P Q D M a b).natDegree ≤ M :=
  Nat.lt_succ_iff.mp (natDegree_trunc_lt ..)

lemma trip_band (P Q : Vertex A Z) (D M : ℕ) (i j : Fin D) (s : ℂ) :
    ((trip P Q D M).map (Polynomial.eval s)).submatrix (Prod.mk i) (Prod.mk j) ∈
      Band P.toPoint Q.toPoint := by
  let v (n : ℕ) := mix P.toPoint Q.toPoint (fun x y => coeff n (curl P Q D j i x y))
  have mem : ∑ n ∈ Finset.range (M+1), s^n • v n ∈ Band P.toPoint Q.toPoint :=
    Submodule.sum_mem _ (fun _ _ => Submodule.smul_mem _ _ (mix_band _ _ _))
  refine (Set.mem_of_eq_of_mem ?_ mem)
  symm
  ext a b
  rw [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.map_apply,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (trip_degree ..))]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [trip_coeff P Q D M (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)),
    Matrix.smul_apply, smul_eq_mul]
  exact mul_comm ..

lemma wave_band (p w : Point A Z) (q : ℂ) (D j i : ℕ) :
    wave p w q D j i ∈ Band p w :=
  mix_band p w _

end Build
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
