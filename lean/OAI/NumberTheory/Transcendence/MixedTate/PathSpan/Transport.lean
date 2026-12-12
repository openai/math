module

public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Continuation
public import OAI.NumberTheory.Transcendence.Curves.Paths.Matrices

/-!
# Complexification and variation of the critical functions

This file realizes the model for Continuation.lean. We write T(γ) for the
matrix of left multiplication by holonomy. A Tate frame P determines
B = P conj(P⁻¹), so SV = B S (sign S). Transport along a path preserves
rational structures by the atlas axioms, hence B' conj(T) = T B.
We complexify SV as
  T(γ) B conj(T(δ))⁻¹ S
and take its logarithm (all polynomially).

At loops, appending a loop to γ with sufficiently high order multiplies this
expression at left by a unipotent matrix with similarly high shift. The
first-order change in log is especially simple. This will yield translations
of any chosen critical function while fixing the lower ones.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.PathSpan

open Curves
open scoped ComplexConjugate

namespace Mono

abbrev Mat (L : ℕ) := Matrix (Slot L) (Slot L) ℂ

variable {L : ℕ}

def deg (i : Slot L) : ℤ := i.val.length

abbrev Gap (d : ℤ) (M : Mat L) := ShiftGE deg deg d M
def Good (M : Mat L) := Gap 1 (M-1)

lemma Good.nonneg {M : Mat L} (h : Good M) : Gap 0 M := by
  simpa using (ShiftGE.down h (show 0 ≤ 1 by decide)).add .one

lemma Good.mul {M N : Mat L} (h : Good M) (g : Good N) : Good (M*N) := by
  rw [Good, show M*N-1 = (M-1)*N + (N-1) by rw [sub_mul,one_mul]; abel]
  exact (ShiftGE.mul_zero h g.nonneg).add g

lemma nilpotent {M : Mat L} (h : Gap 1 M) {n : ℕ} (hn : L < n) : M^n = 0 := by
  ext i j
  apply h.pow n
  have : i.val.length ≤ L := i.isLe
  rw [mul_one,deg,deg]
  omega

section RationalFunctions

/-- Polynomial inverse on unitriangular matrices. -/
def geo (M : Mat L) := ∑ i ∈ Finset.range (L+1), (1-M)^i

lemma mul_geo {M : Mat L} (h : Good M) : M * geo M = 1 := by
  have h' : Gap 1 (1-M) := by simpa using ShiftGE.sub .zero h
  have e := mul_neg_geom_sum (1-M) (L+1)
  rwa [nilpotent h' (by omega), sub_zero, sub_sub_cancel] at e

open Groups

def coef (n : ℕ) : ℚ := (-1)^(n+1) / n

def logPoly (M : Mat L) := ∑ i ∈ Finset.range (L+2), coef i • (M-1)^i

lemma logPoly_sv (p : TMatrix (Slot L)) (hp : p.deg = deg) :
    logPoly p.sv = p.logSV := by
  have h := p.triDeg_sv.sub_one
  rw [hp] at h
  rw [TMatrix.logSV, nilLog_eq p.isUnip_svGL, TMatrix.svGL_val,
    NilSeries.logOnePlus_eq_sum (nilpotent h (n := L+2) (by omega))]
  rfl

lemma pow_diff {X Y : Mat L} {d} (hx : Gap 1 X) (hy : Gap 1 Y)
    (hd : Gap d (X-Y)) (n : ℕ) : Gap (d + n) (X^(n+1)-Y^(n+1)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ, pow_succ Y (n+1), show X^(n+1)*X - Y^(n+1)*Y =
        (X^(n+1)-Y^(n+1))*X + Y^(n+1)*(X-Y) by rw [sub_mul,mul_sub]; abel]
    exact ((ih.mul hx).down (by omega)).add (((hy.pow _).mul hd).down (by omega))

lemma log_change {A B : Mat L} (ha : Good A) (hb : Good B)
    {d} (hd : Gap d (A-1)) (i j) (hle : deg i - deg j ≤ d) :
    logPoly (A*B) i j - logPoly B i j = (A-1) i j := by
  have e : (A*B-1)-(B-1) = (A-1)*B := by rw [sub_mul, one_mul]; abel
  have gap : Gap d ((A*B-1)-(B-1)) := e.symm ▸ hd.mul_zero hb.nonneg
  rw [← Matrix.sub_apply, logPoly, logPoly, ← Finset.sum_sub_distrib,
    Matrix.sum_apply, Finset.sum_eq_single_of_mem 1 (by simp)]
  · rw [← smul_sub, pow_one, pow_one, e, show coef 1 = 1 by norm_num [coef], one_smul]
    have t := hd.mul hb (i := i) (j := j) (by omega)
    rwa [mul_sub, mul_one, Matrix.sub_apply, sub_eq_zero] at t
  · intro n _ hn
    rw [← smul_sub,Matrix.smul_apply]
    cases n with
    | zero => simp
    | succ m =>
      rw [pow_diff (ha.mul hb) hb gap m (by omega), smul_zero]

end RationalFunctions

section Diff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → Mat L}

def MDiff (f : E → Mat L) := ∀ i j, Differentiable ℂ (fun x => f x i j)

lemma MDiff.const (M : Mat L) : MDiff (fun _ : E => M) :=
  fun _ _ => differentiable_const _

lemma MDiff.sub (hf : MDiff f) (hg : MDiff g) : MDiff (fun x => f x - g x) :=
  fun i j => (hf i j).sub (hg i j)

lemma MDiff.mul (hf : MDiff f) (hg : MDiff g) : MDiff (fun x => f x * g x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum (fun k _ => (hf i k).mul (hg k j))

lemma MDiff.pow (hf : MDiff f) (n : ℕ) : MDiff (fun x => (f x)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using MDiff.const (E := E) (1 : Mat L)
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

lemma MDiff.geo (hf : MDiff f) : MDiff (fun x => geo (f x)) := by
  intro i j
  simp only [Mono.geo,Matrix.sum_apply]
  exact Differentiable.fun_sum fun n _ => ((MDiff.const 1).sub hf).pow n i j

lemma MDiff.log (hf : MDiff f) : MDiff (fun x => logPoly (f x)) := by
  intro i j
  simp only [logPoly,Matrix.sum_apply,Matrix.smul_apply,Rat.smul_def]
  exact Differentiable.fun_sum fun n _ =>
    (differentiable_const _).mul ((hf.sub (.const 1)).pow n i j)

end Diff

abbrev Book (L : ℕ) := TWords ℂ Bool L

open Curves.Series

/-- Left multiplication operator. -/
def left : Book L →ₗ[ℂ] Mat L :=
  toMatrix.toLinearMap ∘ₗ LinearMap.mul _ _

lemma left_mul (s t : Book L) : left (s*t) = left s * left t := by
  change toMatrix _ = toMatrix _ * toMatrix _
  rw [← toMatrix_comp]
  congr 1
  exact LinearMap.ext (fun _ => mul_assoc ..)

lemma left_one : left (1 : Book L) = 1 := by
  change toMatrix _ = _
  rw [← toMatrix_id]
  congr 1
  exact LinearMap.ext (fun _ => one_mul _)

lemma left_apply (s : Book L) (i j : Slot L) :
    left s i j = (s * W j : Book L) i := toMatrix_apply ..

lemma left_gap {s : Book L} {d : ℕ} (h : s.OrderGE d) :
    Gap d (left s) := by
  intro i j hij
  rw [left_apply]
  exact h.mul (orderGE_W _) _ (by unfold deg at hij; omega)

def start : Slot L := ⟨[],by simp⟩

lemma left_start (s : Book L) (i) : left s i start = s i := by
  rw [left_apply, show (start : Slot L).val = [] from rfl, W_nil,mul_one]

def T (v : Vec L) : Mat L := left (ofFn v)

lemma T_star (v : Vec L) : T (star v) = (T v).map conj := by
  have e : (ofFn (star v) : Book L) = Series.map conj (ofFn v) :=
    text_ext fun i => by simp
  ext i j
  rw [T, T, Matrix.map_apply, left_apply, left_apply, ← Series.map_apply, map_mul, map_W, e]

lemma diff_T {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → Vec L}
    (hf : Differentiable ℂ f) : MDiff (fun x => T (f x)) := by
  intro i j
  have e (v : Vec L) : T v i j = ∑ k : Slot L, v k * left (W k) i j := by
    rw [T, ← sum_W (ofFn v)]
    simp [Matrix.sum_apply]
  simp_rw [e]
  exact Differentiable.fun_sum fun k _ =>
    (differentiable_pi.mp hf k).mul (differentiable_const _)

variable {x y z : plane}

lemma aug_hol (γ : πpath x y) : aug (hol L γ) = 1 := by rw [aug_apply]; exact holonomy_nil ..

def transport (L : ℕ) (γ : πpath x y) : Mat L := left (hol L γ)

lemma T_input (γ : πpath base y) : T (input L γ) = transport L γ := rfl

lemma good_transport (γ : πpath x y) : Good (transport L γ) := by
  rw [Good, transport, ← left_one, ← map_sub]
  apply left_gap (d := 1)
  rw [orderGE_one, map_sub, aug_hol,map_one,sub_self]

lemma hol_trans (γ : πpath x y) (δ : πpath y z) :
    hol L (γ.trans δ) = hol L δ * hol L γ := holonomy_trans ..

lemma hol_refl : hol L (.refl x) = 1 := holonomy_refl ..

lemma transport_trans (γ : πpath x y) (δ : πpath y z) :
    transport L (γ.trans δ) = transport L δ * transport L γ := by
  simp only [transport,hol_trans,left_mul]

lemma transport_refl : transport L (.refl x) = 1 := by
  rw [transport,hol_refl,left_one]

section Intertwining

variable (A : Atlas L)

def fr (x : plane) := (A.net standard).frame (port x) (port 0)

abbrev cmp (x : plane) := (fr A x).mat

lemma deg_cmp (x : plane) : (cmp A x).deg = deg := funext ((fr A x).deg)

lemma rational_transport (γ : πpath x y)
    (v : Book L) (hv : v ∈ (fr A x).rational) :
    hol L γ * v ∈ (fr A y).rational := by
  refine (A.net standard).mul _ (port x) _ _ ?_ _ hv
  rw [A.ordinary _ _ _ y.property x.property]
  exact poleHolonomy_mem standard _ γ

def B (x : plane) : Mat L :=
  (cmp A x).P.val * ((cmp A x).P⁻¹).val.map conj

lemma coordinates (γ : πpath x y) : ∃ R : Mat L, R.map conj = R ∧
    transport L γ * (cmp A x).P.val = (cmp A y).P.val * R := by
  let M := transport L γ * (cmp A x).P.val
  have h (j) : ofFn (fun i => M i j) ∈ (fr A y).rational := by
    convert rational_transport A γ _ ((fr A x).col_mem j) using 1
    rw [← (fr A x).col_sum j, Finset.mul_sum]
    apply text_ext
    intro i
    simp only [ofFn_apply, M, Matrix.mul_apply, transport, left_apply,
      mul_smul_comm, Series.sum_apply, Series.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)
  obtain ⟨R,e,rat⟩ := (fr A y).coordinates M h
  refine ⟨R, ?_,e⟩
  ext i j
  obtain ⟨r,hr⟩ := rat i j
  rw [Matrix.map_apply,hr,map_ratCast]

lemma intertwine (γ : πpath x y) :
    transport L γ * B A x = B A y * (transport L γ).map conj := by
  obtain ⟨R,re,e⟩ := coordinates A γ
  have t : R * ((cmp A x).P⁻¹).val = ((cmp A y).P⁻¹).val * transport L γ := by
    rw [← mul_one (transport L γ), ← Units.mul_inv (cmp A x).P,
      ← mul_assoc (transport L γ), e, mul_assoc (cmp A y).P.val,
      ← mul_assoc, Units.inv_mul, one_mul]
  have u := congrArg (fun M => M.map conj) t
  rw [Matrix.map_mul,Matrix.map_mul,re] at u
  rw [B,B, ← mul_assoc,e,mul_assoc,u,mul_assoc]

def mixed (v w : Vec L) : Mat L :=
  T v * B A base * geo (T w) * (gradeUnit deg (-1)).val

abbrev along (γ : πpath base y) (δ : πpath base z) :=
  mixed A (input L γ) (star (input L δ))

lemma mixed_diag (γ : πpath base y) :
    along A γ γ = (cmp A y).sv := by
  have h : Good ((transport L γ).map conj) := by
    have g := ShiftGE.map' (good_transport (L := L) γ) conj (map_zero _)
    rw [Matrix.map_sub, Matrix.map_one _ (map_zero _) (map_one _)] at g
    · exact g
    · exact map_sub _
  rw [along, mixed, T_star, T_input, intertwine, mul_assoc (B A y), mul_geo h,
    mul_one,TMatrix.sv,deg_cmp,B]

lemma along_append (γ : πpath base y) (ε : πpath y x) (δ : πpath base z) :
    along A (γ.trans ε) δ = transport L ε * along A γ δ := by
  simp only [along,mixed,T_input,transport_trans,mul_assoc]

lemma good_along (γ : πpath base y) (δ : πpath base z) :
    Good (along A γ δ) := by
  have e : γ = δ.trans (δ.symm.trans γ) := by
    rw [← Path.Homotopic.Quotient.trans_assoc]
    simp
  rw [e,along_append,mixed_diag]
  apply Good.mul (good_transport _)
  have h := (cmp A z).triDeg_sv.sub_one
  rw [deg_cmp] at h
  exact h

def row (k : ℕ) : Slot L :=
  if h : k+2 ≤ L then ⟨tailWord k,by simpa⟩ else start

lemma row_val {k : ℕ} (hk : k+2 ≤ L) : (row (L := L) k).val = tailWord k := by
  simp [row,hk]

lemma row_deg {k : ℕ} (hk : k+2 ≤ L) :
    deg (row (L := L) k) - deg (start (L := L)) = ↑(k+2) := by
  simp [deg,row_val hk,start]

lemma fn_log (k : ℕ) (hk : k+2 ≤ L) (x : plane) :
    A.fn k x = logPoly (cmp A x).sv (row k) start := by
  rw [logPoly_sv _ (deg_cmp ..),Atlas.fn,← row_val hk,Atlas.action,Net.D]
  change (fr A x).D _ 1 _ = _
  rw [show (1 : Book L) = W (start (L := L)) by exact W_nil.symm,
    WFrame.D_W,Op.mat_of_shift]
  · rfl
  · rw [← cmp,deg_cmp,row_deg hk]
    rfl

def model : Model A where
  fn k x := logPoly (mixed A x.1 x.2) (row k) start
  diff k := by
    have h : MDiff (fun v : Vec L × Vec L => mixed A v.1 v.2) :=
      (((diff_T differentiable_fst).mul (.const (B A base))).mul
        (diff_T differentiable_snd).geo).mul (.const (gradeUnit deg (-1)).val)
    exact h.log (row k) start
  diag k hk _ γ := by rw [fn_log _ _ hk, ← mixed_diag A γ]

lemma translation {d k : ℕ} (hk : k+2 ≤ L) (hle : k+2 ≤ d)
    (γ : πpath base y) (δ : πpath base z) (ε : πpath y x)
    (h : (hol L ε - 1).OrderGE d) :
    (model A).fn k (input L (γ.trans ε), star (input L δ)) -
      (model A).fn k (input L γ, star (input L δ)) =
        (hol L ε - 1 : Book L) (tailWord k) := by
  have e : transport L ε - 1 = left (hol L ε - 1) := by
    rw [transport,map_sub,left_one]
  have hd : Gap d (transport L ε - 1) := e.symm ▸ left_gap h
  change logPoly (along A (γ.trans ε) δ) (row k) start -
    logPoly (along A γ δ) (row k) start = _
  rw [along_append,log_change (good_transport ε) (good_along ..) hd _ _
    (by rw [row_deg hk]; exact_mod_cast hle), e, left_start,row_val hk]

end Intertwining
end Mono
end OAI.NumberTheory.Transcendence.MixedTate.PathSpan
