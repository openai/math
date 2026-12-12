module

public import OAI.NumberTheory.Transcendence.Curves.Taylor.Transfer
public import OAI.NumberTheory.Transcendence.Curves.Taylor.WindowKit
public import OAI.NumberTheory.Transcendence.Curves.RCost.DetCost
import OAI.NumberTheory.Transcendence.Curves.Taylor.Growth
import OAI.NumberTheory.Transcendence.Curves.Taylor.Economy
import OAI.NumberTheory.Transcendence.Curves.Taylor.Change
import OAI.NumberTheory.Transcendence.Curves.Taylor.RationalGrowth
import OAI.NumberTheory.Transcendence.Curves.Cover.Different
import OAI.NumberTheory.Transcendence.Curves.RCost.Wjets
import OAI.NumberTheory.Transcendence.Curves.RCost.SplitMap
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Orbit

/-!
# Transfer bounds

From an economical splitting frame:

* Take the frame and its trace dual. Normalize at the slot fiber;
  we already have good short-jet bounds for the normalized frame.
* Bound short jets of the normalized dual by series inversion.
* This controls an entire-function window at all places
  (sections of bounded pole degree after clearing).
* The joint short-jet height gives a simultaneous archimedean local
  bound by Galois compatibility.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover.TransferProof

open Arith Real PowerSeries
open scoped Classical

variable {k : Type} [Field k] {L : Line k} {A : Cover L}

abbrev Frames (A : Cover L) := A.Frame (Fin A.deg)

def mk (F : Frames A) : A.Transfer where
  u b i := if b then A.traceDual F.toBasis i else F i
  dual ι _ hx b i j := by
    cases b
    · exact (A.isSplitting hx).coord F.toBasis i j
    · simpa [mul_comm, eq_comm] using (A.isSplitting hx).coord F.toBasis j i

variable {ρ : k →+* qbar} {c : qbar}

abbrev degree (M : Line qbar) := M.d.natDegree + 1

def factor (M : Line qbar) (c : qbar) : PowerSeries qbar := Polynomial.taylor c M.d

def core (T : A.Transfer) (b : Bool) (p q : A.Fiber ρ c) : PowerSeries qbar :=
  factor (L.map ρ) c ^ b.toNat * T.series b p.val q.val

def seed (T : A.Transfer) (ρ : k →+* qbar) (c : qbar) :
    Bool × A.Fiber ρ c × A.Fiber ρ c × Fin (degree (L.map ρ)+1) → qbar :=
  fun (b,p,q,i) => coeff i (core T b p q)

theorem inverse (F : Frames A) (hc : L.d.eval₂ ρ c ≠ 0) (p r : A.Fiber ρ c) :
    (∑ q, core (mk F) false p q * core (mk F) true r q) =
      if p = r then factor (L.map ρ) c else 0 := by
  simp only [core, Bool.toNat_false, pow_zero, one_mul, Bool.toNat_true, pow_one,
    show ∀ x y, x * (factor (L.map ρ) c * y) = _ from fun x y => mul_left_comm .., ← Finset.mul_sum]
  let X (b) := Matrix.of fun (s : A.Fiber ρ c) i => A.taylor s.val ((mk F).u b i)
  let E (b) := (mk F).evalMat b ρ c
  let Y b := (E b).map C
  have e : (E true).transpose * E false = 1 := (mk F).transpose_mul_evalMat true hc
  have y : (Y true).transpose * Y false = 1 := by
    change (E true).transpose.map C * (E false).map C = 1
    rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  have x : X false * (X true).transpose = 1 :=
    (A.isSplitting hc).taylor.matrix_mul F.toBasis
  change _ * ((X false * (Y true).transpose) *
    (X true * (Y false).transpose).transpose) p r = _
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (Y false), y, Matrix.one_mul, x, Matrix.one_apply]
  simp

theorem recurrence (F : Frames A) (hc : L.d.eval₂ ρ c ≠ 0)
    (v : Emb qbar) {a : ℝ} (ha : 0 ≤ a) (D : ℕ)
    (hf : ∀ i, i ≤ D → v.abv (coeff i (factor (L.map ρ) c)) ≤ exp a)
    (h : ∀ p q : A.Fiber ρ c, ∀ i, i ≤ D →
      v.abv (coeff i (core (mk F) false p q)) ≤ exp a)
    (b : Bool) (r p : A.Fiber ρ c) (i : ℕ) (hi : i ≤ D) :
    v.abv (coeff i (core (mk F) b r p)) ≤
      exp ((D+1) * (v.arch (log 2 + ((D+1) + A.deg)) + a)) := by
  let s := v.arch (log 2 + ((D+1) + A.deg)) + a
  have has : a ≤ s :=
    le_add_of_nonneg_left (v.arch_nonneg (add_nonneg (log_nonneg (by norm_num)) (by positivity)))
  have hs := ha.trans has
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr hi) 1) hs))
  cases b
  · exact (h r p i hi).trans (exp_le_exp.mpr
      (has.trans (le_mul_of_one_le_left hs (by simp))))
  induction i using Nat.strong_induction_on generalizing p with
  | h i ih =>
    have e := congrArg (coeff i) (inverse F hc p r)
    simp_rw [map_sum, coeff_mul] at e
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (a := (0,i)) (by simp)] at e
    have lead (q : A.Fiber ρ c) :
        coeff 0 (core (mk F) false p q) = if p=q then 1 else 0 := by
      simp [core, Transfer.K_same]
    simp only [lead, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at e
    rw [eq_sub_of_add_eq e, show (i+1:ℝ)*s =
      v.arch (log 2) + (v.arch (D+1) + (v.arch A.deg + (a + i * s))) by
        rw [add_mul, one_mul]; dsimp only [s]; rw [Emb.arch_add, Emb.arch_add]; ring]
    refine v.abv_sub_le ?_ (v.abv_sum_le_of_card ?_ ?_)
    · split
      · refine (hf i hi).trans (exp_le_exp.mpr ?_)
        linarith only [v.arch_nonneg (show 0 ≤ (D:ℝ)+1 by positivity),
          v.arch_nonneg (Nat.cast_nonneg A.deg),
          mul_nonneg (Nat.cast_nonneg i) hs]
      · rw [map_zero, map_zero]; positivity
    · simp; linarith only [show (i:ℝ) ≤ D by exact_mod_cast hi, add_one_le_exp ((D:ℝ)+1)]
    · rintro ⟨j,k⟩ hjk
      obtain ⟨ne,sum⟩ := Finset.mem_erase.mp hjk
      simp at sum ne
      have hk : k < i := by omega
      refine v.abv_sum_le_of_card (by rw [Finset.card_univ, A.card_fiber hc]
                                      linarith [add_one_le_exp A.deg]) fun q _ =>
        v.abv_mul_le (h _ _ _ (by omega)) ((ih k hk q (by omega)).trans
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hs)))

def col (T : A.Transfer) (b : Bool) (q : A.Pt ρ) : A.map ρ :=
  ∑ i, q (T.u (!b) i) • A.change ρ (T.u b i)

def cleared (T : A.Transfer) (b : Bool) (q : A.Pt ρ) : A.map ρ :=
  (L.map ρ).d ^ b.toNat • col T b q

theorem series_eq (T : A.Transfer) (b : Bool) (q : A.Pt ρ)
    (p : (A.map ρ).Pt (.id qbar)) :
    (A.map ρ).taylor p (col T b q) =
      T.series b ((A.change ρ).pt (.id _) p) q := by
  simp [col, Transfer.series, taylor_smul, smul_eq_C_mul, mul_comm]

theorem core_eq (T : A.Transfer) (b : Bool) (q : A.Fiber ρ c)
    (p : (A.map ρ).Fiber (.id qbar) c) :
    (A.map ρ).taylor p.val (cleared T b q.val) =
      core T b ((A.change ρ).fiber (.id _) c p) q := by
  rw [cleared, Algebra.smul_def, map_pow, map_mul, map_pow,
    fiber_taylor_poly, series_eq]; rfl

theorem membership [CharZero k] (F : Frames A) (b : Bool) (q : A.Pt ρ) :
    cleared (mk F) b q ∈ (A.map ρ).W (degree (L.map ρ)) := by
  let u := A.change ρ
  rw [cleared, col, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_comm]
  refine Submodule.smul_mem _ _ ?_
  cases b
  · simp only [Bool.toNat_false, pow_zero, one_smul]
    change u (F i) ∈ _
    rw [← u.frame_apply]
    refine (A.map ρ).W_mono ?_ ((u.frame F).mem_W i)
    have := (u.frame F).wt_le i
    unfold degree; omega
  · have h := (u.frame F).d_traceDual_W i
    rw [u.frame_toBasis, u.traceDual, u.basis_apply] at h
    rw [Bool.toNat_true, pow_one]
    exact (A.map ρ).W_mono (by unfold degree; omega) h

def fk (M : Line qbar) (c : qbar) (i : Fin (degree M+1)) :=
  coeff i.val (factor M c)

def primary (M : Line qbar) (c : qbar) (N : ℝ) : ℝ :=
  let d : ℝ := degree M + 1
  d * (log 2 + (d + N) +
    (d * (Echelon.expense N + 2 * log 2) + affineHeight (fk M c)))

theorem cheap_seed [CharZero k] {T : Cover L} (hs : A.SplitBy T) (hT : T.Regular)
    (a : k) (ha : L.d.eval₂ ρ (ρ a) ≠ 0)
    {N : ℝ}
    (cost : RCost.jetCost (A.map ρ) (ρ a) (degree (L.map ρ)) (2*degree (L.map ρ)+1) ≤ N)
    (dim : (Module.finrank qbar ((A.map ρ).W (degree (L.map ρ))) : ℝ) ≤ N)
    (da : (A.deg : ℝ) ≤ N) (dt : (T.deg : ℝ) ≤ N) :
    ∃ F : Frames A, affineHeight (seed (mk F) ρ (ρ a)) ≤ primary (L.map ρ) (ρ a) N := by
  let M := L.map ρ
  let c := ρ a
  let d := degree M
  have hc : M.d.eval c ≠ 0 := (Polynomial.eval_map _ _).trans_ne ha
  obtain ⟨F,l,bl,hl⟩ := Economy.economical (A.change ρ) a hs hT hc (Nat.le_succ _) cost dim dt
  have fin := Set.finite_range (fk M c)
  have arch := Emb.budget_arch (K := qbar)
    (show 0 ≤ log 2 + (((d : ℝ)+1) + A.deg) from
      add_nonneg (log_nonneg (by norm_num)) (by positivity))
  refine ⟨F, ((arch.add (bl.add (Emb.budget_logsAff fin))).mul
    (by positivity : 0 ≤ (d : ℝ)+1)).mono ?_ |>.aff ?_⟩
  · dsimp [primary]; gcongr
  rintro v ⟨b,r,p,i⟩
  have nl := bl.nonneg v
  have na := v.logsAff_nonneg fin
  refine recurrence F ha v (add_nonneg nl na) d ?_ ?_ b r p _ (Nat.le_of_lt_succ i.isLt)
  · exact fun n hn => (v.abv_le_exp_logsAff fin ⟨n, Nat.lt_succ_of_le hn⟩).trans
      (exp_le_exp.mpr (le_add_of_nonneg_left nl))
  · intro p q n hn
    obtain ⟨p,rfl⟩ := ((A.change ρ).fiber (.id _) c).surjective p
    rw [← core_eq, cleared, Bool.toNat_false, pow_zero, one_smul]
    refine le_trans ?_ (exp_le_exp.mpr (le_add_of_nonneg_right na))
    refine hl v _ ?_ (p, ⟨n,Nat.lt_succ_of_le hn⟩)
    intro s
    change v.abv (s.val (col (mk F) false q.val)) ≤ 1
    rw [← (A.map ρ).constantCoeff_taylor, series_eq, Transfer.constantCoeff_series]
    change v.abv ((mk F).K false ((A.change ρ).fiber (.id _) c s).val q.val) ≤ _
    rw [Transfer.K_same]
    split <;> simp

variable [NumberField k]

def bill (F : Frames A) (ρ : k →+* qbar) (a : k) :=
  affineHeight (seed (mk F) ρ (ρ a))

theorem orbit (F : Frames A) (a : k) (v : Emb qbar) (i) :
    v.abv (seed (mk F) ρ (ρ a) i) ≤ exp ((Module.finrank ℚ k : ℝ) * bill F ρ a) := by
  let E := ρ.toRatAlgHom.fieldRange
  have he : Module.finrank ℚ k = E.fixingSubgroup.index :=
    ρ.toRatAlgHom.equivFieldRange.toLinearEquiv.finrank_eq.trans
      E.finrank_eq_fixingSubgroup_index
  have : E.fixingSubgroup.FiniteIndex := ⟨by rw [← he]; exact Module.finrank_pos.ne'⟩
  rw [he]
  refine v.abv_le_index (Set.finite_range _) _ ?_ i
  rintro g hg ⟨b,p,q,j⟩
  let σ := g.toAlgHom.toRingHom
  have fix (x) : σ (ρ x) = ρ x :=
    (IntermediateField.mem_fixingSubgroup_iff ..).mp hg _ ⟨x,rfl⟩
  have comp : σ.comp ρ = ρ := RingHom.ext fix
  let e := A.mapFiberOf σ comp (fix a)
  refine ⟨⟨b,e p,e q,j⟩,?_⟩
  dsimp only [seed]
  change _ = σ _
  have fm : PowerSeries.map σ (factor (L.map ρ) (ρ a)) = factor (L.map ρ) (ρ a) := by
    ext n : 1
    simp only [factor, coeff_map, Polynomial.coeff_coe]
    change σ ((Polynomial.taylor _ (L.d.map ρ)).coeff _) = _
    rw [← Polynomial.coeff_map, Polynomial.map_taylor, fix, Polynomial.map_map, comp]
    rfl
  rw [← coeff_map]
  unfold core
  rw [map_mul (PowerSeries.map σ), map_pow (PowerSeries.map σ), fm,
    Transfer.map_series_of _ σ b _ _ (e p).val (e q).val]
    <;> exact fun _ => (mapFiberOf_apply ..).symm

variable (F : Frames A) (ρ) (a : k)

theorem norm_bound {v : Emb qbar} {l : ℝ} (wa : (A.map ρ).Window (ρ a) v l)
    {m : ℝ} (h : ∀ i, v.abv (seed (mk F) ρ (ρ a) i) ≤ exp m)
    (b : Bool) (q : A.Fiber ρ (ρ a)) :
    (A.map ρ).spectral v.hom (cleared (mk F) b q.val) ≤
      exp ((degree (L.map ρ)+1) * l + m) := by
  rw [exp_add]
  refine wa.bound (membership F b _) (exp_nonneg _) ?_
  rintro ⟨p,j⟩
  rw [jets_apply, core_eq]
  exact h ⟨b,_,q,j⟩

theorem height_bound (Z : Finset qbar) {l : Emb qbar → ℝ} {H : ℝ}
    (bud : Emb.Budget l H)
    (wa : ∀ v, (A.map ρ).Window (ρ a) v (l v))
    (w : ∀ x ∈ Z, (L.map ρ).d.eval x ≠ 0 → ∀ v, (A.map ρ).Window x v (l v))
    (m : ℕ) :
    affineHeight ((mk F).coeffs ρ a Z m) ≤
      (2*degree (L.map ρ)+3+m)*H + bill F ρ a := by
  have fin := Set.finite_range (seed (mk F) ρ (ρ a))
  refine ((bud.mul (by positivity : 0 ≤ 2*(degree (L.map ρ) : ℝ)+3+m)).add
    (Emb.budget_logsAff fin)).aff ?_
  rintro v ⟨⟨x,p⟩,q,b,i⟩
  obtain ⟨p,rfl⟩ := ((A.change ρ).fiber (.id _) x.val).surjective p
  have ord := ((A.map ρ).eval_isUnit p.val).ne_zero
  rw [p.property] at ord
  change v.abv (coeff _ ((mk F).series b ((A.change ρ).pt _ p.val) q.val)) ≤ _
  rw [← series_eq]
  refine ((w _ x.property ord v).clearing (membership F b q.val) p i).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_bound ρ F a (wa v)
    (v.abv_le_exp_logsAff fin) b q) (exp_nonneg _)).trans ?_
  rw [← exp_add, exp_le_exp, ← add_assoc, ← add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (bud.nonneg v)) le_rfl
  have hi : (i.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  cases b <;> simp <;> linarith

def front (L : Line k) : ℝ :=
  let x := L.d.leadingCoeff⁻¹
  (minpoly ℚ x).natDegree * height x

lemma front_nonneg : 0 ≤ front L :=
  mul_nonneg (Nat.cast_nonneg _) (height_nonneg _)

theorem arch_bound {l : Emb qbar → ℝ} {C : ℝ}
    (wa : ∀ v, (A.map ρ).Window (ρ a) v (l v))
    (wl : ∀ v, v.base = none → l v ≤ C)
    (ι : k →+* ℂ) (b : Bool) (p : A.Pt ι) (q : A.Fiber ι (ι a))
    {R : ℝ} (hR : 0 ≤ R)
    (hp : ‖A.z p‖ ≤ exp R)
    (hd : ∀ z ∈ L.poles ι, exp (-R) ≤ ‖A.z p - z‖) :
    ‖(mk F).K b p q.val‖ ≤
      exp (front L + (degree (L.map ρ)+1)*C + Module.finrank ℚ k * bill F ρ a +
        (degree (L.map ρ)+(L.d.natDegree : ℝ)) * R) := by
  have den : (‖L.d.eval₂ ι (A.z p)‖^b.toNat)⁻¹ ≤ exp (front L + L.d.natDegree * R) := by
    cases b
    · simp only [Bool.toNat_false, pow_zero, inv_one]
      exact one_le_exp (add_nonneg front_nonneg (by positivity))
    · rw [Bool.toNat_true, pow_one, exp_add, exp_nat_mul]
      refine (L.inv_norm_eval_d_le ι (exp_pos R) _
        (by simpa [dist_eq_norm, exp_neg] using hd)).trans ?_
      rw [← norm_inv, ← map_inv₀]
      exact mul_le_mul_of_nonneg_right (norm_map_le ..) (by positivity)
  have ne := norm_ne_zero_iff.mpr (A.eval_isUnit p).ne_zero
  rw [← inv_mul_cancel_left₀ (pow_ne_zero b.toNat ne) ‖(mk F).K b p q.val‖]
  obtain ⟨σ,rfl⟩ := Emb.exists_comp_eq ρ ι
  obtain ⟨q,rfl⟩ := (A.mapFiber (ι := ρ) (x := ρ a) σ).surjective q
  obtain ⟨p,rfl⟩ := ((A.change ρ).pt σ).surjective p
  have eq : (mk F).K b ((A.change ρ).pt σ p) (A.mapFiber σ q).val =
      p (col (mk F) b q.val) := by
    simp [Transfer.K,col,Sol.map_smul,mul_comm]
  refine (mul_le_mul_of_nonneg_right den (by positivity)).trans ?_
  rw [eq, Change.z_pt, ← (A.change ρ).line.eval₂_d, ← norm_pow_poly_smul]
  let v : Emb qbar := ⟨none,σ⟩
  have y := ((A.map ρ).spectralBounds_complex σ).growth (membership F b q.val) p
  rw [Change.z_pt] at hp
  have z := y.trans (mul_le_mul (norm_bound ρ F a (wa v) (orbit F a v) b q)
    (pow_le_pow_left₀ (by positivity) (max_le (one_le_exp hR) hp) _) (by positivity)
    (exp_nonneg _))
  refine (mul_le_mul_of_nonneg_left z (exp_nonneg _)).trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (wl v rfl)
    (show 0 ≤ (degree (L.map ρ):ℝ) + 1 by positivity)]

def Poly (f : ℝ → ℝ) := ∃ n : ℕ, ∀ x, 2 ≤ x → |f x| ≤ x^n

namespace Poly

variable {f g : ℝ → ℝ}

theorem const (a : ℝ) : Poly (fun _ => a) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt |a| (by norm_num : (1:ℝ) < 2)
  exact ⟨n, fun _ h => hn.le.trans (pow_le_pow_left₀ (by norm_num) h _)⟩

theorem id : Poly (fun x => x) :=
  ⟨1, fun x hx => by rw [pow_one, abs_of_pos (by linarith)]⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  refine ⟨m+n+1, fun x hx => ?_⟩
  have h : 1 ≤ x := by linarith
  rw [pow_succ']
  refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hx
    (pow_nonneg (zero_le_one.trans h) (m+n))))
  rw [two_mul]
  exact add_le_add ((hm x hx).trans (pow_le_pow_right₀ h (by omega)))
    ((hn x hx).trans (pow_le_pow_right₀ h (by omega)))

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  refine ⟨m+n, fun x hx => ?_⟩
  rw [abs_mul, pow_add]
  exact mul_le_mul (hm x hx) (hn x hx) (abs_nonneg _) (pow_nonneg (by linarith) _)

end Poly

def size (A T : Cover L) := A.deg + (T.deg : ℝ) + 2

lemma seed_poly [RCost.DetCost] (ha : L.d.eval₂ ρ (ρ a) ≠ 0) :
    ∃ f, Poly f ∧ ∀ A T : Cover L, A.SplitBy T → T.Regular →
      ∃ F : Frames A, bill F ρ a ≤ f (size A T) := by
  obtain ⟨C,hC,h⟩ := RCost.DetCost.spec (L.map ρ) (ρ a)
    ((Polynomial.eval_map _ _).trans_ne ha)
  let D := degree (L.map ρ)
  let N (x : ℝ) := C * x * x + x * (D+1)
  have pn : Poly N := ((Poly.const C).mul Poly.id |>.mul Poly.id).add
    (Poly.id.mul (Poly.const _))
  refine ⟨fun x => primary (L.map ρ) (ρ a) (N x), ?_, ?_⟩
  · dsimp only [primary, Echelon.expense]
    repeat' first | exact pn | exact Poly.const _ | apply Poly.add | apply Poly.mul
  intro A T hs hT
  specialize h _ _ (hs.map ρ) (hT.map ρ) D le_rfl (by unfold D degree; omega)
    (2*D+1) (by omega) (by unfold D degree; omega)
  rw [(A.change ρ).deg, (T.change ρ).deg] at h
  have hd := (A.map ρ).frame.finrank_W_le D
  rw [(A.change ρ).deg, show ((D : ℤ)+1).toNat = D+1 by omega] at hd
  let x := size A T
  have da : (A.deg : ℝ) ≤ x := by unfold x size; linarith
  have dt : (T.deg : ℝ) ≤ x := by unfold x size; linarith
  have hx : 1 ≤ x := by unfold x size; linarith
  have x0 := zero_le_one.trans hx
  have C0 := zero_le_one.trans hC
  have dim : x * (D+1) ≤ N x := le_add_of_nonneg_left (by positivity)
  have xn : x ≤ N x := (le_mul_of_one_le_right x0 (by simp : (1:ℝ) ≤ D+1)).trans dim
  refine cheap_seed hs hT a ha ?_ ?_ (da.trans xn) (dt.trans xn)
  · exact h.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left da C0) (log_le_self x0) (log_nonneg hx)
      (mul_nonneg C0 x0)).trans (le_add_of_nonneg_right (by positivity)))
  · exact le_trans (by exact_mod_cast hd)
      ((mul_le_mul_of_nonneg_right da (by positivity : (0:ℝ) ≤ D+1)).trans dim)

end OAI.NumberTheory.Transcendence.Curves.Cover.TransferProof

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open TransferProof Arith Real

public theorem HasTransferQuant.assemblyStep [WindowKit] [RCost.DetCost] :
    HasTransferQuant := by
  classical
  intro k _ _ L ρ a ha Z
  have ha' : L.d.eval₂ ρ (ρ a) ≠ 0 := by simpa using ha
  obtain ⟨f,pf,cheap⟩ := seed_poly ρ a ha'
  obtain ⟨C,hC,w⟩ := WindowKit.family (L.map ρ) (insert (ρ a) Z)
  let D : ℝ := degree (L.map ρ)
  let arch (x) := front L + (D+1)*C + Module.finrank ℚ k * f x
  let fee (x) := (2*D+3) * (C*x) + f x
  let H x := 1 + arch x + fee x
  have poly : Poly H := by
    dsimp only [H, arch, fee]
    repeat' first | exact pf | exact Poly.const _ | exact Poly.id | apply Poly.add | apply Poly.mul
  obtain ⟨n,p⟩ := poly
  obtain ⟨t,ht⟩ := exists_nat_gt (max C (D+L.d.natDegree))
  let b := n+t
  have hb : max C (D+L.d.natDegree) ≤ b := ht.le.trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  obtain ⟨cb,db⟩ := max_le_iff.mp hb
  refine ⟨b, by exact_mod_cast hC.trans cb, ?_⟩
  intro A T hs hT
  let x := size A T
  have x2 : 2 ≤ x := by unfold x size; linarith
  have x1 : 1 ≤ x := by linarith
  have x0 := zero_le_one.trans x1
  obtain ⟨F,hF⟩ := cheap _ _ hs hT
  have f0 : 0 ≤ f x := (affineHeight_nonneg _).trans hF
  have budget := (hs.map ρ).budget (hT.map ρ)
  rw [(T.change ρ).deg] at budget
  obtain ⟨l,cost,loss,win⟩ := w T.deg
  have C0 := zero_le_one.trans hC
  have cost' := cost.mono (mul_le_mul_of_nonneg_left (show log (T.deg+2) ≤ log x by
    apply log_le_log (by positivity); unfold x size; linarith) C0)
  have wa := win (ρ a) (Finset.mem_insert_self ..)
    ((Polynomial.eval_map _ _).trans_ne ha') budget
  have D0 : 0 ≤ D := Nat.cast_nonneg _
  have fL : 0 ≤ front L := front_nonneg
  have h1 : 0 ≤ arch x := by unfold arch; positivity
  have h2 : 0 ≤ fee x := by unfold fee; positivity
  refine ⟨H x, by unfold H; linarith,
    fun _ => (le_abs_self _).trans ((p _ x2).trans (pow_le_pow_right₀ x1 (Nat.le_add_right ..))),
    TransferProof.mk F, ?_, ?_⟩
  · intro m
    refine (height_bound ρ F a Z cost' wa (fun y hy hz =>
      win y (Finset.mem_insert_of_mem hy) hz budget) m).trans ?_
    rw [add_mul, add_right_comm]
    refine add_le_add ?_ ?_
    · refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (log_le_self x0) C0) (by positivity)) hF).trans ?_
      exact le_add_of_nonneg_left (add_nonneg zero_le_one h1)
    · rw [← mul_assoc, mul_comm _ C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cb (Nat.cast_nonneg _))
        (log_nonneg x1)
  · intro ι side p q R hR hp hd
    refine (arch_bound ρ F a wa loss ι side p q hR hp hd).trans (exp_le_exp.mpr
      (add_le_add ?_ (mul_le_mul_of_nonneg_right db hR)))
    refine (add_le_add_right (mul_le_mul_of_nonneg_left hF (by positivity)) _).trans ?_
    change arch x ≤ 1 + arch x + fee x
    linarith only [h2]

public theorem HasTransferQual.assemblyStep (h : HasTransferQuant) : HasTransferQual :=
  HasTransfer.mono h (fun _ => trivial)

end OAI.NumberTheory.Transcendence.Curves.Cover
