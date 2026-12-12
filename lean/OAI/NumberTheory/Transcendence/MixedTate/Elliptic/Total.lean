module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Kuga
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormFun
public import OAI.NumberTheory.Transcendence.Shared.TupleProd

/-!
# Differential forms on the Kuga cover

Flat real coordinates `X i j` with `t i = z × X i 0 + X i 1`.
Given a tensor-valued form on the base, multiply it out to a scalar
form on the cover using differentials of the flat coordinates.
We give equivariance and the formula for the holomorphic volume form
`dz ∧ ∏ dt i`.
-/

@[expose] public section
noncomputable section

open Filter Topology UpperHalfPlane MatrixGroups
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open Analytic Form

variable {M n : ℕ}

namespace KCover

/-! ## Coordinates -/

def flat (z : ℍ) (t : ℂ) : Fin 2 → ℝ :=
  ![t.im / (z : ℂ).im, t.re - t.im / (z : ℂ).im * (z : ℂ).re]

lemma flat_eq (z : ℍ) (t : ℂ) : (z : ℂ) * flat z t 0 + flat z t 1 = t := by
  apply Complex.ext
  · simp [flat]; ring
  · simp [flat, mul_div_cancel₀ _ z.im_pos.ne']

lemma flat_unique (z : ℍ) (t : ℂ) (c : Fin 2 → ℝ)
    (h : (z : ℂ) * c 0 + c 1 = t) (j : Fin 2) : flat z t j = c j := by
  subst t
  fin_cases j <;> simp [flat, mul_div_cancel_left₀ _ z.im_pos.ne']
  ring

/-- Real coordinates on the fibers from Gauss–Manin flat directions. -/
def X (i : Fin n) (j : Fin 2) (w : KCover n) : ℝ := flat w.1 (w.2 i) j

lemma X_eq (i : Fin n) (w : KCover n) :
    (w.1 : ℂ) * X i 0 w + X i 1 w = w.2 i := flat_eq ..

/-- Affine law under the modular action and arbitrary real translations.
Written so `γ`, not `γ⁻¹`, appears. -/
lemma X_action (i : Fin n) (γ : SL(2, ℤ)) (c : Fin 2 → ℝ) {w w' : KCover n}
    (hz : w'.1 = γ • w.1)
    (ht : w'.2 i = w.2 i / denom γ w.1 + ((c 0 : ℂ) * w'.1 + c 1))
    (j : Fin 2) :
    ∑ k, (γ k j : ℝ) * (X i k w' - c k) = X i j w := by
  symm
  refine flat_unique w.1 (w.2 i)
    (fun j => ∑ k, (γ k j : ℝ) * (X i k w' - c k)) ?_ j
  have hd := denom_ne_zero (γ : GL (Fin 2) ℝ) w.1
  have hz' : (w'.1 : ℂ) = num γ w.1 / denom γ w.1 := by
    rw [hz]; exact coe_smul_of_det_pos (by simp) _
  have e : num γ w.1 * (X i 0 w' - (c 0 : ℂ)) +
      denom γ w.1 * (X i 1 w' - (c 1 : ℂ)) = w.2 i := by
    have h := X_eq i w'
    rw [ht, hz'] at h
    field_simp at h
    linear_combination h
  simp [Fin.sum_univ_two]
  rw [← e]
  simp [num, denom]
  ring

@[fun_prop] lemma smoothAt_X (i : Fin n) (j : Fin 2) (w : KCover n) : SmoothAt (X i j) w := by
  have hd : (w.1 : ℂ).im ≠ 0 := w.1.im_pos.ne'
  have hz : SmoothAt (fun u => (u.1 : ℂ)) w := regAt_upper_coe.comp regAt_fst
  have ht : SmoothAt (fun u => u.2 i) w := regAt_snd.apply i
  have h := ht.im.div hz.im hd
  fin_cases j
  · exact h
  · exact ht.re.sub (h.mul hz.re)


/-! ## Coordinate zero-forms -/

def zForm : Form ℍ :=
  ofFun (fun z => z) (fun _ _ => regAt_upper_coe)

def tForm (i : Fin n) : Form (KCover n) :=
  ofFun (fun w => w.2 i) (fun _ _ => regAt_snd.apply i)

def XForm (i : Fin n) (j : Fin 2) : Form (KCover n) :=
  ofFun (fun w => X i j w) (fun _ _ => (smoothAt_X ..).ofReal)

abbrev dz := d zForm
abbrev dt (i : Fin n) := d (tForm i)
abbrev dX (i : Fin n) (j : Fin 2) := d (XForm i j)

lemma zDeg : zForm.HasDeg 0 := hasDeg_ofFun _
lemma tDeg (i : Fin n) : (tForm i).HasDeg 0 := hasDeg_ofFun _
lemma XDeg (i : Fin n) (j : Fin 2) : (XForm i j).HasDeg 0 := hasDeg_ofFun _

@[simp] lemma value_zForm (z : ℍ) : zForm.value z = z := value_ofFun (by trivial)
@[simp] lemma value_tForm (i : Fin n) (w) : (tForm i).value w = w.2 i := value_ofFun (by trivial)
@[simp] lemma value_XForm (i : Fin n) (j : Fin 2) (w) :
    (XForm i j).value w = X i j w := value_ofFun (by trivial)

@[simp] lemma bar_XForm (i : Fin n) (j : Fin 2) : bar (XForm i j) = XForm i j := by
  apply (XDeg i j).bar.ext (XDeg i j)
  simp

lemma bar_dX (i : Fin n) (j : Fin 2) : bar (dX i j) = dX i j := by
  rw [dX, ← d_bar, bar_XForm]


abbrev base (n : ℕ) : Form ℍ →ₐ[ℂ] Form (KCover n) :=
  pullGlobal Prod.fst (fun _ => regAt_fst)

@[simp] lemma value_base (a : Form ℍ) (w : KCover n) :
    (base n a).value w = a.value w.1 :=
  value_pull a (by trivial)

lemma baseDeg {a : Form ℍ} {r : ℤ} (h : a.HasDeg r) : (base n a).HasDeg r :=
  h.pull _ _

@[simp] lemma d_base (n : ℕ) (a : Form ℍ) : d (base n a) = base n (d a) :=
  d_pull _

lemma dzDeg : dz.HasDeg 1 := zDeg.d

lemma dz_dz : dz * dz = 0 := dzDeg.mul_self_odd (by decide)

lemma tForm_eq (i : Fin n) :
    tForm i = base n zForm * XForm i 0 + XForm i 1 := by
  refine (tDeg i).ext (((baseDeg zDeg).mul (XDeg i 0)).add (XDeg i 1)) ?_
  simp [X_eq]

lemma dt_eq (i : Fin n) :
    dt i = base n dz * XForm i 0 + (base n zForm * dX i 0 + dX i 1) := by
  rw [dt, tForm_eq, map_add, d_mul, d_base, (baseDeg zDeg).sign_eq]
  simp [add_assoc, dz, dX]

lemma dz_dt (i : Fin n) :
    base n dz * dt i = base n dz * (base n zForm * dX i 0 + dX i 1) := by
  rw [dt_eq, mul_add, ← mul_assoc, ← map_mul, dz_dz, map_zero, zero_mul, zero_add]


/-! ## Volume and total forms -/

/-- Holomorphic volume form in `(z,t)` coordinates. -/
def vol (n : ℕ) : Form (KCover n) :=
  base n dz * tupleProd dt

/-- Total form on the cover from tensor-valued form on the base.
Using flat coordinates, so this commutes with differential. -/
def total : ((Fin n → Fin 2) → Form ℍ) →ₗ[ℂ] Form (KCover n) where
  toFun a := tensorSum (fun b => base n (a b)) dX
  map_add' a b := by simp [tensorSum, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by simp [tensorSum, Finset.smul_sum]

variable (a : (Fin n → Fin 2) → Form ℍ)

lemma total_apply :
    total a = ∑ b, base n (a b) * tupleProd (fun i => dX i (b i)) := rfl

section

variable {T : Type*} [TopologicalSpace T] [Plots T] {U : TopologicalSpace.Opens T}

lemma _root_.OAI.NumberTheory.Transcendence.Analytic.Form.hasDeg_tupleProd {x : Fin n → Form T U} {r : ℤ}
    (h : ∀ i, (x i).HasDeg r) : (tupleProd x).HasDeg (n*r) := by
  induction n with
  | zero => simpa using hasDeg_one
  | succ n ih =>
    rw [tupleProd_succ, Nat.cast_succ, add_comm (n : ℤ) 1, add_mul, one_mul]
    exact (h 0).mul (ih (fun i => h i.succ))


lemma _root_.OAI.NumberTheory.Transcendence.Analytic.Form.d_tupleProd_closed {x : Fin n → Form T U}
    (h : ∀ i, d (x i) = 0) : d (tupleProd x) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [tupleProd_succ, d_mul, h, ih (fun i => h i.succ), zero_mul, mul_zero, add_zero]

lemma _root_.OAI.NumberTheory.Transcendence.Analytic.Form.value_tupleProd (α : Fin n → Form T U) {t : T}
    (h : t ∈ U) : (tupleProd α).value t = ∏ i, (α i).value t := by
  simp_rw [← valueHom_apply _ h]
  rw [map_tupleProd, tupleProd_eq_prod]

end

lemma totalDeg {r : ℤ} (h : ∀ b, (a b).HasDeg r) : (total a).HasDeg (r+n) := by
  rw [total_apply, ← mul_one (n : ℤ)]
  exact hasDeg_sum fun b _ => (baseDeg (h b)).mul (hasDeg_tupleProd (fun i => (XDeg i (b i)).d))

lemma volDeg (n : ℕ) : (vol n).HasDeg (n+1) := by
  rw [add_comm, ← mul_one (n : ℤ)]
  exact (baseDeg dzDeg).mul (hasDeg_tupleProd (fun i => (tDeg i).d))

@[simp] lemma d_vol (n : ℕ) : d (vol n) = 0 := by
  rw [vol, d_mul, d_tupleProd_closed (fun _ => d_d _)]
  simp [dz]


lemma d_total : d (total a) = total (fun b => d (a b)) := by
  rw [total_apply, total_apply, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [d_mul, d_tupleProd_closed (fun _ => d_d _), d_base, mul_zero, add_zero]

set_option backward.isDefEq.respectTransparency false in
lemma bar_total : bar (total a) = total (fun b => bar (a b)) := by
  simp only [total_apply, map_sum, map_mul, map_tupleProd, bar_dX, base, pullGlobal, bar_pull]

lemma base_mul_total (c : Form ℍ) : base n c * total a = total (fun b => c * a b) := by
  simp [total_apply, Finset.mul_sum, mul_assoc]

/-- Tensor power of the tautological vector `(z,1)`. -/
def tau (b : Fin n → Fin 2) : Form ℍ :=
  tupleProd (fun i => ![zForm, 1] (b i))

lemma tauDeg (b : Fin n → Fin 2) : (tau b).HasDeg 0 := by
  rw [← mul_zero (n : ℤ)]
  apply hasDeg_tupleProd
  intro i
  generalize b i = j
  fin_cases j
  · exact zDeg
  · exact hasDeg_one

@[simp] lemma value_tau (b : Fin n → Fin 2) (z : ℍ) :
    (tau b).value z = ∏ i, ![(z : ℂ), 1] (b i) := by
  rw [tau, value_tupleProd _ (by trivial)]
  apply Finset.prod_congr rfl
  intro i _
  generalize b i = j
  fin_cases j
  · exact value_zForm z
  · exact value_one (by trivial)


lemma vol_total (n : ℕ) : vol n = total (fun b => tau b * dz) := by
  simp_rw [fun b : Fin n → Fin 2 => (tauDeg b).comm_zero dz]
  change base n dz * tupleProd dt = tensorSum (fun b => base n (dz * tau b)) dX
  simp only [tau, map_mul, map_tupleProd]
  rw [tensorSum_simple (c := fun _ j => base n (![zForm, 1] j))]
  · symm
    apply tupleProd_congr_after
    · intro i
      simpa [Fin.sum_univ_two] using (dz_dt i).symm
    · intro i; exact ⟨_, (baseDeg dzDeg).comm_one (dt i)⟩
  · intro _ j _ _
    apply HasDeg.comm_zero
    apply baseDeg
    fin_cases j
    · exact zDeg
    · exact hasDeg_one

lemma vol_formula (n : ℕ) (c : Form ℍ) :
    base n c * vol n = total (fun b => c * tau b * dz) := by
  simp only [vol_total, base_mul_total, mul_assoc]

/-! ## Equivariance -/

/-- Pull on the base. -/
abbrev mobiusPull (γ : SL(2, ℤ)) : Form ℍ →ₐ[ℂ] Form ℍ :=
  pullGlobal (γ • ·) (fun _ => regAt_smul_SL ..)

section

variable (γ : SL(2, ℤ)) {g : KCover n → KCover n} (hg : ∀ w, SmoothAt g w)
  (hz : ∀ w, (g w).1 = γ • w.1)


variable (c : Fin n → Fin 2 → ℝ)
  (ht : ∀ w i, (g w).2 i =
    w.2 i / denom γ w.1 + ((c i 0 : ℂ) * (g w).1 + c i 1))

include hz

set_option backward.isDefEq.respectTransparency false in
lemma pull_base (f : Form ℍ) :
    pullGlobal g hg (base n f) = base n (mobiusPull γ f) := by
  simp only [base, mobiusPull, pullGlobal, ← pull_comp]
  apply pull_congr
  exact fun w _ => hz w

include ht

set_option backward.isDefEq.respectTransparency false in
lemma pull_XForm (i : Fin n) (j : Fin 2) :
    ∑ k, (γ k j : ℂ) •
      (pullGlobal g hg (XForm i k) - algebraMap ℂ _ (c i k : ℂ)) = XForm i j := by
  refine HasDeg.ext ?_ (XDeg i j) ?_
  · exact hasDeg_sum (fun _ _ =>
      (((XDeg ..).pull _ _).sub (hasDeg_algebraMap _)).smul _)
  · intro w hw
    simp only [value_sum, value_smul, value_sub, value_XForm, pullGlobal, value_pull _ hw,
      value_algebraMap _ hw]
    exact_mod_cast X_action i γ (c i) (hz w) (ht w i) j

set_option backward.isDefEq.respectTransparency false in
lemma pull_dX (i : Fin n) (j : Fin 2) :
    ∑ k, (γ k j : ℂ) • pullGlobal g hg (dX i k) = dX i j := by
  simpa [pullGlobal, dX, d_pull] using congrArg d (pull_XForm γ hg hz c ht i j)


/-- Equivariance of totalization. -/
lemma pull_total (b : (Fin n → Fin 2) → Form ℍ)
    (ha : ∀ s, mobiusPull γ (a s) =
      ∑ t : Fin n → Fin 2, (∏ i, (γ (s i) (t i) : ℂ)) • b t) :
    pullGlobal g hg (total a) = total b := by
  change pullGlobal g hg (tensorSum (fun s => base n (a s)) dX) =
    tensorSum (fun t => base n (b t)) dX
  rw [map_tensorSum]
  refine tensorSum_transform (fun _ k j => (γ k j : ℂ)) ?_ (pull_dX γ hg hz c ht)
  intro s
  simp only [pull_base γ hg hz, ha, map_sum, map_smul]

end

end KCover

namespace Deck

/-- Translation in flat coordinates. -/
def shift (d : Deck M n) (i : Fin n) : Fin 2 → ℤ :=
  ![d.a i * M, d.b i]

lemma snd_act (d : Deck M n) (w : KCover n) (i : Fin n) :
    (d.act w).2 i = w.2 i / denom d.γ w.1 +
      (((d.shift i 0 : ℝ) : ℂ) * (d.act w).1 + ((d.shift i 1 : ℝ) : ℂ)) := by
  simp [shift, act, mul_assoc]

abbrev actPull (d : Deck M n) : Form (KCover n) →ₐ[ℂ] Form (KCover n) :=
  pullGlobal d.act (fun _ => regAt_act ..)


open KCover

lemma invariant_total (d : Deck M n) (a : (Fin n → Fin 2) → Form ℍ)
    (ha : ∀ s, mobiusPull d.γ (a s) =
      ∑ t : Fin n → Fin 2, (∏ i, (d.γ (s i) (t i) : ℂ)) • a t) :
    d.actPull (total a) = total a :=
  pull_total a d.γ _ d.fst_act (fun i j => d.shift i j) d.snd_act a ha

end Deck


/-! ## Descent of smooth forms -/

namespace ChartAt

variable {X Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {f : X → Y}

lemma pull_injective (hf : ∀ x, ChartAt f x) (hs : Function.Surjective f) :
    Function.Injective (pullGlobal f (fun x => (hf x).regAt)) := by
  intro α β h
  apply Form.ext
  intro m q s hq
  obtain ⟨x, hx⟩ := hs (q s)
  obtain ⟨g, hg, _, hr⟩ := (hf x).exists_inverse
  rw [hx] at hg hr
  have hp : SmoothAt (g ∘ q) s := hg.smoothAt.comp hq.smoothAt
  have he : f ∘ g ∘ q =ᶠ[𝓝 s] q := hq.continuousAt.tendsto.eventually hr
  rw [← α.eval_congr he, ← β.eval_congr he]
  simpa only [eval_pullGlobal hp] using congrArg (fun (a : Form X) => a.eval (g ∘ q) s) h

lemma exists_form (hf : ∀ x, ChartAt f x) (hs : Function.Surjective f) (α : Form X)
    (ha : ∀ x y, f x = f y → ∃ (g : X → X) (hg : ∀ x, SmoothAt g x),
      g x = y ∧ (∀ x, f (g x) = f x) ∧ pullGlobal g hg α = α) :
    ∃ β : Form Y, pullGlobal f (fun x => (hf x).regAt) β = α := by
  choose e he heq using fun x => hf x
  let a (x : X) : Form Y (e x).openTarget :=
    pull (V := ⊤) (e x).symm (fun _ h => (e x).symm.smoothAt h) (fun _ _ => trivial) α


  have mem (x) : f x ∈ (e x).openTarget := by
    rw [← heq x]; exact (e x).map_source (he x)
  have ri (x) {y} (hy : y ∈ (e x).openTarget) : f ((e x).symm y) = y := by
    rw [← heq x]; exact (e x).right_inv hy
  obtain ⟨β, hβ⟩ := Form.gluing (U := ⊤) a (by
    intro z _; obtain ⟨x, rfl⟩ := hs z; exact ⟨x, mem x⟩) (by
    rintro x y _ _ hx hy m q s rfl hq
    obtain ⟨g, hg, hxy, hgf, hga⟩ := ha _ _ ((ri x hx).trans (ri y hy).symm)
    have hp : SmoothAt ((e x).symm ∘ q) s := ((e x).symm.smoothAt hx).comp hq
    have hm : (g ∘ (e x).symm ∘ q) s ∈ (e y).source := by
      simpa only [Function.comp_apply, hxy] using (e y).map_target hy
    have eq : g ∘ (e x).symm ∘ q =ᶠ[𝓝 s] (e y).symm ∘ q := by
      filter_upwards [hq.continuousAt ((e x).open_target.mem_nhds hx),
        ((hg _).comp hp).continuousAt ((e y).open_source.mem_nhds hm)]
        with t ht ht'
      change _ = (e y).symm (q t)
      rw [← (e y).left_inv ht', heq y, Function.comp_apply, hgf, Function.comp_apply, ri x ht]
    dsimp only [a]
    erw [eval_pull ⟨hq, hx⟩, eval_pull ⟨hq, hy⟩, ← α.eval_congr eq,
      ← eval_pullGlobal (hg := hg) hp, hga])


  refine ⟨β, Form.ext (fun m q s hq => ?_)⟩
  have hp : SmoothAt (f ∘ q) s := (hf _).regAt.comp hq.smoothAt
  rw [eval_pullGlobal hq.smoothAt,
    hβ (q s) ((f ∘ q) s) trivial (mem _) rfl hp]
  dsimp only [a]
  erw [eval_pull ⟨hp, mem _⟩, ← heq (q s)]
  exact α.eval_congr (hq.continuousAt.tendsto.eventually ((e _).eventually_left_inv (he _)))

end ChartAt

namespace Model

variable (S : Model M)

abbrev unifPull : Form ((S.kuga n).pt Qc) →ₐ[ℂ] Form (KCover n) :=
  pullGlobal S.unif (fun w => S.regAt_unif w)

lemma unifPull_injective : Function.Injective (S.unifPull (n := n)) :=
  ChartAt.pull_injective S.chart_unif (S.surj_unif n)

lemma exists_unifPull (α : Form (KCover n)) (h : ∀ d : Deck M n, d.actPull α = α) :
    ∃ β, S.unifPull β = α := by
  refine ChartAt.exists_form S.chart_unif (S.surj_unif n) α ?_
  intro x y he
  obtain ⟨d, hd⟩ := S.unif_eq_iff.mp he
  exact ⟨d.act, fun _ => d.regAt_act _, hd, S.unif_deck d, h d⟩


lemma deg_unifPull_iff (α : Form ((S.kuga n).pt Qc)) (r : ℤ) :
    (S.unifPull α).HasDeg r ↔ α.HasDeg r := by
  rw [← proj_eq_self_iff, ← proj_eq_self_iff]
  rw [show proj r (S.unifPull α) = S.unifPull (proj r α) from proj_pull ..]
  exact S.unifPull_injective.eq_iff

end Model

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
