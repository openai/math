module

public import OAI.NumberTheory.RankCircuits.W.Shell
public import OAI.NumberTheory.RankCircuits.W.Xi

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace W

variable {p : Nat.Primes}

private lemma D_int (p : Nat.Primes) (x : ℤ) :
    ∃ y : ℤ, D (x : Ainf p) = y ∧ p.val * y = x - x ^ p.val := by

  have e : (p.val:ℤ) ∣ x - x ^ p.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr (map_intCast (frobenius (ZMod p.val) p.val) x).symm
  obtain ⟨y,hy⟩ := e
  refine ⟨y,regular.left ?_,hy.symm⟩
  beta_reduce
  rw [D_spec,map_intCast]
  simpa using congrArg (Int.cast : ℤ → Ainf p) hy

lemma unit_int {x : ℤ} (hx : ¬(p.val:ℤ) ∣ x) : IsUnit (x : Ainf p) := by
  have h : Prime (p.val:ℤ) := Nat.prime_iff_prime_int.mp p.prop
  obtain ⟨a,b,e⟩ := h.coprime_iff_not_dvd.mpr hx
  have e' : (b:Ainf p) * x = 1 + -(a * (p.val:Ainf p)) := by
    rw [← sub_eq_add_neg,eq_sub_iff_add_eq']
    simpa using congrArg (Int.cast : ℤ → Ainf p) e
  exact isUnit_of_mul_isUnit_right (show IsUnit ((b:Ainf p) * x) by
    rw [e']; exact unit_one_add (by simp))


/-- Separation of residues by δ iterates. -/
lemma digit_separate {x y : ℤ} {k : ℕ} (h : ¬x ≡ y [ZMOD (p.val:ℤ)^k]) :
    ∃ i < k, IsUnit (D^[i] (x:Ainf p) - D^[i] (y:Ainf p)) := by
  contrapose! h
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    have h0 : (p.val:ℤ) ∣ x-y := by
      by_contra g
      exact h 0 (by omega) (by simpa using unit_int g)
    rcases k with _|n
    · simpa using h0
    have hp : (p.val:ℤ)^(n+1) ∣ x-y := ih (fun i hi => h i (by omega))
    have he : (p.val:ℤ)^(n+1+1) ∣ x^p.val-y^p.val := by
      nth_rw 1 [← sub_add_cancel x y]
      apply p.prop.dvd_add_pow_sub_pow_of_dvd
      · exact (pow_dvd_pow _ (show n+1+1 ≤ (n+1)*p.val by nlinarith [p.prop.two_le])).trans
          (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hp _)
      · rw [pow_succ']; exact mul_dvd_mul_left _ hp
    obtain ⟨a,ha,hx⟩ := D_int p x
    obtain ⟨b,hb,hy⟩ := D_int p y

    have hx' : (p.val:ℤ)^(n+1) ∣ a-b := ih (by
      intro i hi
      rw [← ha,← hb]
      exact h (i+1) (by omega))
    rw [show x-y = (x^p.val-y^p.val) + p.val*(a-b) by linarith]
    exact dvd_add he (by rw [pow_succ']; exact mul_dvd_mul_left _ hx')

end W

namespace Spectrum

open W

/-- Elementary finite interpolation. -/
lemma interpolate {R α : Type*} [CommRing R] [Finite α] (B : Subring (α → R))
    (hc : ∀ r, (fun _ => r) ∈ B) (f : α → R)
    (sep : ∀ i j, f i ≠ f j → ∃ g ∈ B, IsUnit (g i - g j)) :
    f ∈ B := by
  classical
  let := Fintype.ofFinite α
  have localize (i : α) : ∃ g ∈ B, g i = 1 ∧ ∀ j, f i ≠ f j → g j = 0 := by
    have pair (j : α) : ∃ g ∈ B, g i = 1 ∧ (f i ≠ f j → g j = 0) := by
      by_cases h : f i = f j
      · exact ⟨1,B.one_mem,rfl,fun e => False.elim (e h)⟩
      obtain ⟨g,hg,u⟩ := sep i j h
      obtain ⟨r,e⟩ := isUnit_iff_exists_inv.mp u
      exact ⟨_,B.mul_mem (B.sub_mem hg (hc (g j))) (hc r), e,fun _ => by simp⟩

    choose g hg hi hj using pair
    refine ⟨∏ j, g j, B.prod_mem fun _ _ => hg _, by simp [hi], ?_⟩
    intro j h
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hj j h)
  have aux (s : Finset α) : ∃ z ∈ B, ∀ i ∈ s, z i = f i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,B.zero_mem,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨z,hz,h⟩ := ih
      obtain ⟨g,hg,hi,e⟩ := localize i
      refine ⟨_,B.add_mem hz (B.mul_mem hg (B.sub_mem (hc (f i)) hz)),?_⟩
      simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Finset.mem_insert]
      rintro j (rfl|hj)
      · simp [hi]
      rw [h j hj]
      by_cases h : f i = f j
      · simp [h]
      · simp [e j h]
  obtain ⟨z,hz,h⟩ := aux Finset.univ
  rwa [← show z = f from funext fun _ => h _ (Finset.mem_univ _)]

variable {S : Scene} {p : Nat.Primes} {α : Type}

lemma Model.Symbol.wval_D {M : Model S (Cp p)} (x : M.Symbol α) (f) :
    x.wval (fun i => D (f i)) = D (x.wval f) := by
  apply regular.left
  beta_reduce
  rw [D_spec,phi_wval,← map_pow,← map_sub,← map_natCast x.wval,← map_mul]
  exact congrArg _ (funext fun i => by simp [D_spec])


lemma Model.Symbol.wval_iter {M : Model S (Cp p)} (x : M.Symbol α) (f) (i : ℕ) :
    x.wval (fun a => D^[i] (f a)) = D^[i] (x.wval f) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply',wval_D,ih]

namespace World

variable {w : World S p α} {F : Frame S} {d : ℝ} {k : ℕ}

private lemma slope_const (r : Ainf p) :
    w.M.Slope F k d 0 (w.x.wval (fun _ => r)) := by
  change w.M.Slope _ _ _ _ (w.x.wval (algebraMap _ _ r))
  rw [AlgHom.commutes,w.M.algebraMap_apply]
  exact Model.slope_scalar r

private def slopeRing (w : World S p α) (F : Frame S) (k : ℕ) (d : ℝ) :
    Subring (α → Ainf p) where
  carrier := {f | w.M.Slope F k d 0 (w.x.wval f)}
  zero_mem' := slope_const 0
  one_mem' := slope_const 1
  add_mem' := by
    simp only [Set.mem_ofPred_eq,map_add]
    exact fun hf hg => Model.Slope.add hf hg
  neg_mem' := by
    simp only [Set.mem_ofPred_eq,map_neg]
    exact fun hf => (w.M.slope_filtered ..).neg hf
  mul_mem' := by
    simp only [Set.mem_ofPred_eq,map_mul]
    intro f g hf hg
    simpa using hf.mul hg


/-- Integer digits slope readout on finite alphabets. -/
lemma finite_digit [Finite α] (hw : w.Forward) (x : α → ℤ)
    (hx : w.M.Slope F k d 0 (w.x.wval (fun a => x a)))
    (f : α → Ainf p) (hf : ∀ i j, x i ≡ x j [ZMOD (p.val:ℤ)^k] → f i = f j) (n : ℕ) :
    w.M.Slope F n d 0 (w.x.wval f) := by
  rw [Model.slope_iff (hw.wval F f)]
  intro m _
  rw [← w.x.wval_iter]
  apply interpolate (w.slopeRing F 1 d) (fun _ => slope_const _)
  intro i j h
  obtain ⟨l,hl,u⟩ := digit_separate
    (show ¬x i ≡ x j [ZMOD (p.val:ℤ)^k] from fun e => h (congrArg _ (hf i j e)))
  refine ⟨fun a => D^[l] (x a:Ainf p), ?_, u⟩
  change w.M.Slope ..
  rw [w.x.wval_iter]
  exact (Model.slope_iff hx.forward).mp hx l hl

lemma Forward.mapped_digit {β : Type} (hw : w.Forward) (f : α → β) :
    (w.map f).Forward := by
  intro F U h g v
  rw [proj_map]
  exact hw F U h g _


lemma slope_dvd (hw : w.Forward) (f : α → Ainf p) (hf : ∀ i, (p.val:Ainf p)^k ∣ f i) :
    w.M.Slope F k d 0 (w.x.wval f) := by
  refine ⟨hw.wval F f,?_⟩
  choose z hz using hf
  have e : f = (p.val:α → Ainf p)^k * z := funext fun i => by simpa using hz i
  intro U _ _ b _
  apply Model.deep_e
  rw [e,map_mul,map_pow,map_natCast]
  exact deep_of_p_pow_dvd (dvd_mul_right ..)

open Set
open scoped Pointwise

lemma slope_digit (hw : w.Forward) (x : α → ℤ)
    (hx : w.M.Slope F k d 0 (w.x.wval (fun a => x a)))
    (f : α → Ainf p) (hf : ∀ i j, x i ≡ x j [ZMOD (p.val:ℤ)^k] → f i = f j) (n : ℕ) :
    w.M.Slope F n d 0 (w.x.wval f) := by
  let r := (p.val:ℤ)^k
  have hr : 0 < r := pow_pos (by exact_mod_cast p.prop.pos) _
  let y : α → Ico 0 r := fun i => ⟨x i % r, Int.emod_nonneg _ hr.ne', Int.emod_lt_of_pos _ hr⟩
  obtain ⟨g,rfl⟩ := (Function.factorsThrough_iff (f:=y) f).mp
    (fun i j h => hf i j (congrArg Subtype.val h))
  rw [← w.x.wval_map]
  apply finite_digit (k:=k) (hw.mapped_digit y) Subtype.val _ g _ n

  · change w.M.Slope _ _ _ _ ((w.x.map y).wval _)
    rw [Model.Symbol.wval_map]
    rw [← sub_add_cancel (w.x.wval _) (w.x.wval (fun i => x i))]
    apply Model.Slope.add _ hx
    rw [← map_sub]
    apply slope_dvd hw
    intro i
    have h : r ∣ (y i:ℤ) - x i := Int.modEq_iff_dvd.mp (Int.mod_modEq _ r).symm
    simpa [r] using map_dvd (Int.castRingHom (Ainf p)) h
  · intro i j h
    apply congrArg g
    apply Subtype.ext
    rwa [Int.ModEq,Int.emod_eq_of_lt i.prop.1 i.prop.2,Int.emod_eq_of_lt j.prop.1 j.prop.2] at h

lemma digit_readout (hw : w.Forward) (x : α → ℤ) {a} (ha : 0 < a) (k : ℕ)
    (F : Frame S) {d} (hd : 0 ≤ d)
    (hx : w.Hit (.shell p F a ha k) 0 d (fun j => x j))
    (z : α → Bool) (hz : ∀ i j, x i ≡ x j [ZMOD (p.val : ℤ)^k] → z i = z j)
    (b : Band) :
    w.N ((Word.leaf (fun j => if z j then 1 else 0)).cut F (F.slab b)
      (F.slab_cell b)) ≤ Real.exp (-(d*b.a)) := by
  let f : α → Ainf p := fun j => if z j then 1 else 0
  have s := slope_digit hw x (hx.slope hw hd (fun _ _ => map_intCast ..)) f
    (fun i j h => by simp [f,hz i j h])

  have g := norm_le_of_deep (fun n => (s n).deep _ (F.slab_cell b)
    ⟨b.a,b.b,Subset.rfl⟩ (d*b.a) (fun q hq => by
      rw [zero_add,mul_comm]
      exact mul_le_mul_of_nonneg_right hq.1.le hd))
  rw [w.M.ghost_e F (F.slab_cell b),zpow_zero,one_smul,w.x.ghost_wval] at g
  simpa [N,Model.Symbol.eval,f,apply_ite] using g

end World
end Spectrum
end OAI.NumberTheory.RankCircuits
