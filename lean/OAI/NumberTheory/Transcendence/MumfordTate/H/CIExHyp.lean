module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIExceptionSpec
import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgFamily
import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgMonomial
import OAI.NumberTheory.Transcendence.Arith.Adele.Ideal


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Ex

open Filter MvPolynomial
open scoped Matrix
open Arith

variable {P : Format} {K : Type} [Field K]

def Stable (r : ℕ → ℕ → Prop) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i j, r (φ i) (φ j)

namespace Stable

variable {r r' : ℕ → ℕ → Prop}

lemma mono (h : Stable r) (hr : ∀ i j, r i j → r' i j) : Stable r' :=
  have ⟨_,e,hφ⟩ := h
  ⟨_,e, fun i j => hr _ _ (hφ i j)⟩

lemma sub {φ : ℕ → ℕ} (e : StrictMono φ) (h : Stable (fun i j => r (φ i) (φ j))) :
    Stable r :=
  have ⟨_,d,h'⟩ := h
  ⟨_,e.comp d,h'⟩

lemma finite {α : Type*} {s : Set α} (hs : s.Finite) {R : ℕ → α → Prop}
    (h : ∀ i, ∃ a ∈ s, R i a)
    (hr : ∀ a ∈ s, ∀ i j, R i a → R j a → r i j) : Stable r := by
  have h' := (Eventually.of_forall (f := atTop) h).frequently
  obtain ⟨a,ha,e⟩ := hs.frequently_exists.mp h'
  obtain ⟨φ,d,hφ⟩ := extraction_of_frequently_atTop e
  exact ⟨φ,d, fun i j => hr a ha _ _ (hφ i) (hφ j)⟩

lemma finite_range {α : Type*} (f : ℕ → α) (h : (Set.range f).Finite) :
    Stable (fun i j => f i = f j) :=
  finite h (R := fun i a => f i = a)
    (fun i => ⟨_,Set.mem_range_self i,rfl⟩) (fun _ _ _ _ a b => a.trans b.symm)

end Stable

section NF
variable [NumberField K]

lemma shaf_iff : P.Shafarevich K ↔
    (∀ f : ℕ → Eqns P K, (∀ n, (f n).Good) →
      (∀ᶠ v in cofinite, ∀ n, (f n).GoodReduction v) →
      Stable (fun i j => (f i).ProjEquiv (f j))) := by
  constructor
  · intro h f hf hg
    obtain ⟨s,hs,e⟩ := h _ (eventually_cofinite.mp hg)
    refine Stable.finite hs (fun i => e _ ⟨hf i,?_⟩)
      (fun _ _ _ _ a b => a.trans b.symm)
    intro v hv
    exact not_not.mp hv i
  · intro h S hS
    rw [Format.finiteClasses_iff_seq]
    intro f hf
    have e : ∀ᶠ v in cofinite, ∀ n, (f n).GoodReduction v :=
      (show ∀ᶠ v in cofinite, v ∉ S by simpa [eventually_cofinite] using hS).mono
        (fun v hv n => (hf n).2 _ hv)
    obtain ⟨_,d,H⟩ := h f (fun n => (hf n).1) e
    exact ⟨_,_,d Nat.zero_lt_one,H 0 1⟩

abbrev Cp (v : FinPlace K) := v.place.Completion
abbrev Op (v : FinPlace K) := Local.integers (Cp v)
abbrev embed (v : FinPlace K) := algebraMap K (Cp v)
abbrev incl (v : FinPlace K) := algebraMap (Op v) (Cp v)


/-- Pick a global scalar per example meeting local targets up to units off
a finite set of places independent of the example. -/
lemma scale {ι : Type*} (Q : ι → (v : FinPlace K) → Cp v → Prop)
    (h : ∀ᶠ v in cofinite, ∀ i, ∃ x, x ≠ 0 ∧ Q i v x)
    (h1 : ∀ i, ∀ᶠ v in cofinite, Q i v 1) :
    ∃ c : ι → Kˣ, ∀ᶠ v in cofinite, ∀ i, ∃ x, Q i v x ∧ ‖x‖ = ‖embed v (c i)‖ := by
  obtain ⟨s,hs,hc⟩ := Idele.exists_clears K
  have aux (i : ι) : ∃ c : Kˣ,
      ∀ v, Place.fin v ∉ places K s → (∃ x, x ≠ 0 ∧ Q i v x) →
        ∃ x, Q i v x ∧ ‖x‖ = ‖embed v c‖ := by
    have aux v : ∃ x : (Cp v)ˣ, (Q i v 1 → x = 1) ∧ ((∃ y, y ≠ 0 ∧ Q i v y) → Q i v x) := by
      by_cases h1 : Q i v 1
      · exact ⟨1, fun _ => rfl, fun _ => h1⟩
      by_cases h2 : ∃ y, y ≠ 0 ∧ Q i v y
      · obtain ⟨y,ne,hy⟩ := h2
        exact ⟨Units.mk0 y ne, fun a => (h1 a).elim, fun _ => hy⟩
      · exact ⟨1, fun _ => rfl, fun a => (h2 a).elim⟩
    choose x hx gx using aux
    let I : Idele K := ⟨Place.rec (fun _ => 1) x, Place.eventually_iff_fin.mpr
      ((h1 i).mono (fun v hv => show x v ∈ _ by rw [hx v hv]; exact one_mem _))⟩
    obtain ⟨y,hy,c,e⟩ := hc.factor I
    refine ⟨c, fun v hv hq => ⟨_,gx v hq,?_⟩⟩
    have e1 := (Place.mem_subgroup_fin v _).mp (Idele.mem_level.mp hy _ hv)
    change ‖(I (.fin v)).val‖ = _
    rw [e]
    change ‖(y (.fin v)).val * embed v c‖ = _
    rw [norm_mul,e1,one_mul]
  choose c hc using aux
  have t : ∀ᶠ v in cofinite, v ∉ places K s := by
    simpa [eventually_cofinite] using places_finite (K := K) hs
  exact ⟨c,(h.and (Place.eventually_iff_fin.mp t)).mono
    fun v hv i => hc i v hv.2 (hv.1 i)⟩

lemma eventual_le (x : K) :
    ∀ᶠ v in cofinite, ‖embed v x‖ ≤ 1 :=
  (Place.eventually_iff_fin.mp (Place.eventually_le_one x)).mono fun _ h =>
    le_of_eq_of_le (Place.norm_algebraMap ..) h

lemma eventual_one {x : K} (h : x ≠ 0) :
    ∀ᶠ v in cofinite, ‖embed v x‖ = 1 :=
  (Place.eventually_iff_fin.mp (Place.eventually_one h)).mono fun _ h' =>
    (Place.norm_algebraMap ..).trans h'

open Eqns in
lemma spread {f : Eqns P K} (hf : f.Good) :
    ∀ᶠ v in cofinite, ∃ F : Eqns P (Op v), F.Good ∧ F.map (incl v) = f.map (embed v) := by
  let a := f.classify (Int.castRingHom K)
  have e := f.universal_map_classify (Int.castRingHom K)
  obtain ⟨d,hd,h⟩ := (universal P ℤ).good_basic a (e.symm ▸ hf)
  filter_upwards [eventual_one hd,
    eventually_all.mpr (fun i => eventual_le (a (X i)))] with v hv t
  let b := eval₂Hom (Int.castRingHom (Op v))
    (fun i => ⟨_,Local.mem_integers.mpr (t i)⟩)
  have w : (incl v).comp b = (embed v).comp a := by
    ext i
    · simp [a,b]
    · simp only [b, RingHom.comp_apply, eval₂Hom_X']
      rfl
  refine ⟨_,h b (Local.isUnit_iff_norm.mpr ?_), ?_⟩
  · change ‖((incl v).comp b) d‖ = 1
    rw [w]
    exact hv
  · rw [← Eqns.map_comp,w,Eqns.map_comp,e]


abbrev red (v : FinPlace K) := IsLocalRing.residue (Op v)

lemma eventual_nat {n : ℕ} (h : n ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, (n : IsLocalRing.ResidueField (Op v)) ≠ 0 := by
  filter_upwards [eventual_one (K := K) (Nat.cast_ne_zero.mpr h)] with v hv
  rw [← map_natCast (red v)]
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr
  apply Local.isUnit_iff_norm.mpr
  change ‖incl v n‖ = 1
  simpa using hv

end NF

/-! ## Hypersurfaces -/

abbrev Deg := {d : ℕ // 2 ≤ d}

abbrev hyp (d : Deg) (m : ℕ) : Format :=
  ⟨m, 1, fun _ => d, fun _ => d.2⟩

abbrev V (m : ℕ) (R : Type) := Fin (m+2) → R

variable {d : Deg} {m : ℕ} {R S : Type} [CommRing R] [CommRing S]

abbrev Form (d : Deg) (m : ℕ) (R : Type) [CommRing R] := Eqns (hyp d m) R

def form {p : MvPolynomial (Fin (m+2)) R} (hp : p.IsHomogeneous (d : ℕ)) :
    Form d m R :=
  ⟨fun _ => p, fun _ => hp⟩

abbrev val (f : Form d m R) (x : V m R) := eval x (f 0)

lemma val_smul (a : R) (f : Form d m R) (x) : val (a • f) x = a * val f x := by
  simp [val, MvPolynomial.smul_eq_C_mul]

lemma jac [EquationTests] (f : Form d m K) :
    f.Good ↔ ∀ (L : Type) [Field L] (a : K →+* L) (x : V m L), x ≠ 0 →
      val (f.map a) x = 0 →
        (∀ i, eval x (pderiv i (f.map a 0)) = 0) → False := by
  rw [EquationTests.jac]
  simp only [linearIndependent_unique_iff, ne_eq, funext_iff, Pi.zero_apply]
  simp only [Unique.forall_iff]
  rfl

def lin (J : Type) [Fintype J] [DecidableEq J] (R : Type) [CommRing R] :
    GL J R ≃* ((J → R) ≃ₗ[R] (J → R)) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv ..)

lemma lin_apply {J : Type} [Fintype J] [DecidableEq J] (A : GL J R) (x) :
    lin J R A x = A.val *ᵥ x :=
  Matrix.GeneralLinearGroup.toLin_apply ..

def Rel (f g : Form d m K) : Prop :=
  ∃ (e : V m K ≃ₗ[K] V m K) (u : K), u ≠ 0 ∧ ∀ x, val g (e x) = u * val f x

lemma rel_iff [EquationTests] [CharZero K] (hm : 0 < m)
    {f g : Form d m K} (hf : f.Good) (hg : g.Good) :
    Rel f g ↔ f.ProjEquiv g := by
  simp only [Eqns.ProjEquiv, EquationTests.lift hm (by intros; rfl) hf hg]
  constructor
  · rintro ⟨e,u,h,he⟩
    obtain ⟨A,rfl⟩ := (lin (hyp d m).J K).surjective e
    obtain ⟨B,hB⟩ := (lin (hyp d m).I K).surjective
      (Units.mk0 u h • LinearEquiv.refl K _)
    refine ⟨A,B,fun x i => ?_⟩
    rw [← lin_apply A, ← lin_apply B, hB, Subsingleton.elim i 0]
    exact he _
  · rintro ⟨A,B,h⟩
    refine ⟨lin _ _ A, B.val.det, (Matrix.GeneralLinearGroup.det B).ne_zero, fun x => ?_⟩
    rw [lin_apply]
    unfold val
    rw [h, Matrix.det_unique]
    simp [Matrix.mulVec, dotProduct]

lemma good_smul [EquationTests] {f : Form d m K} (hf : f.Good) {c : K} (hc : c ≠ 0) :
    (c • f).Good := by
  rw [jac]
  intro L _ a x hx h g
  rw [Eqns.map_smul', val_smul] at h
  refine (jac _).mp hf _ a x hx ((mul_eq_zero.mp h).resolve_left ((map_ne_zero _).mpr hc)) (fun i => ?_)
  specialize g i
  rw [Eqns.map_smul', Eqns.smul_apply, Derivation.map_smul, MvPolynomial.smul_eq_C_mul,
    map_mul, eval_C] at g
  exact (mul_eq_zero.mp g).resolve_left ((map_ne_zero _).mpr hc)

section
variable [NumberField K]

/-- Local condition allowing scalar u. -/
def Target (f : Form d m K) (v : FinPlace K) (u : Cp v) : Prop :=
  ∃ F : Form d m (Op v), F.Good ∧
    ∃ e : V m (Cp v) ≃ₗ[Cp v] V m (Cp v),
      ∀ x, val (F.map (incl v)) (e x) = u * val (f.map (embed v)) x

abbrev Reduces (f : Form d m K) (v : FinPlace K) := ∃ u, u ≠ 0 ∧ Target f v u

lemma reduces_iff [EquationTests] (hm : 0 < m) {f : Form d m K} (hf : f.Good) (v : FinPlace K) :
    Reduces f v ↔ f.GoodReduction v := by
  constructor
  · rintro ⟨u,ne,F,h,e,t⟩
    exact ⟨_,h,(rel_iff hm (hf.map _) (h.map _)).mp ⟨e,u,ne,t⟩⟩
  · rintro ⟨F,h,he⟩
    obtain ⟨e,u,ne,t⟩ := (rel_iff hm (hf.map _) (h.map _)).mpr he
    exact ⟨u,ne,F,h,e,t⟩

/-- Finiteness for good reduction. Includes binary forms. -/
def Finiteness (d : Deg) (m : ℕ) (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (f : ℕ → Form d m K), (∀ n, (f n).Good) →
    (∀ᶠ v in cofinite, ∀ n, Reduces (f n) v) →
    Stable (fun i j => Rel (f i) (f j))

variable [EquationTests]

lemma fin_iff (hm : 0 < m) :
    Finiteness d m K ↔ (hyp d m).Shafarevich K := by
  rw [Finiteness, shaf_iff]
  refine forall_congr' fun f => forall_congr' fun hf => ?_
  simp only [reduces_iff hm (hf _), rel_iff hm (hf _) (hf _)]

lemma Target.scale {f : Form d m K} {v : FinPlace K} {u}
    (h : Target f v u) (c : Kˣ) (e : ‖u‖ = ‖embed v c‖) :
    Target ((c : K) • f) v 1 := by
  obtain ⟨F,hF,g,t⟩ := h
  have un : ‖u‖ ≠ 0 := by simp [e]
  have dn : ‖embed v c / u‖ = 1 := by rw [norm_div, ← e, div_self un]
  let b : Op v := ⟨_,Local.mem_integers.mpr dn.le⟩
  refine ⟨b • F, EquationTests.of_residue _ ?_, g, fun x => ?_⟩
  · rw [Eqns.map_smul']
    exact good_smul (hF.map _) ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr
      (Local.isUnit_iff_norm.mpr dn))
  · rw [Eqns.map_smul', Eqns.map_smul', val_smul, val_smul, t, one_mul, ← mul_assoc]
    rw [show incl v b * u = embed v c from div_mul_cancel₀ _ (norm_ne_zero_iff.mp un)]

lemma fin_of_normalized
    (h : ∀ (f : ℕ → Form d m K), (∀ n, (f n).Good) →
      (∀ᶠ v in cofinite, ∀ n, Target (f n) v 1) →
      Stable (fun i j => Rel (f i) (f j))) :
    Finiteness d m K := by
  intro f hf hg
  have t1 n : ∀ᶠ v in cofinite, Target (f n) v 1 := by
    filter_upwards [spread (hf n)] with v hv
    obtain ⟨F,hF,e⟩ := hv
    exact ⟨_,hF, .refl .., fun x => by rw [e,one_mul]; rfl⟩
  obtain ⟨c,t⟩ := scale (fun n => Target (f n)) hg t1
  apply (h _ (fun i => good_smul (hf i) (c i).ne_zero)
    (t.mono fun v hv i => by
      obtain ⟨u,hu,e⟩ := hv i
      exact hu.scale _ e)).mono
  rintro i j ⟨e,u,ne,t⟩
  refine ⟨e,u * (c i) / (c j),by simp [ne], fun x => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (c j).ne_zero, mul_comm _ (c j : K), mul_assoc]
  simpa only [val_smul] using t x

end

/-! ## Suspension -/

def susp (f : Form d m R) : Form d (m+1) R :=
  form ((f.homog 0).rename_isHomogeneous (f := Fin.succ) |>.add
    (isHomogeneous_X_pow 0 _))

lemma susp_eq (f : Form d m R) (i) :
    susp f i = rename Fin.succ (f 0) + X 0 ^ d.val := rfl

lemma map_susp (f : Form d m R) (a : R →+* S) :
    (susp f).map a = susp (f.map a) := by
  ext1; simp [susp_eq,map_rename]

abbrev tail (x : V (m+1) R) : V m R := x ∘ Fin.succ

lemma val_susp (f : Form d m R) (x) :
    val (susp f) x = val f (tail x) + x 0 ^ d.val := by
  simp [val,susp_eq,eval_rename,tail]

lemma susp_d (f : Form d m R) (i : Fin (m+2)) :
    pderiv i.succ (susp f 0) = rename Fin.succ (pderiv i (f 0)) := by
  rw [susp_eq, map_add, pderiv_rename (Fin.succ_injective _), Derivation.leibniz_pow]
  simp [pderiv_X]

lemma val_zero {f : Form d m K} {x} (hd : (d.val : K) ≠ 0)
    (h : ∀ i, eval x (pderiv i (f 0)) = 0) : val f x = 0 := by
  have e := congrArg (eval x) (f.homog 0).sum_X_mul_pderiv.symm
  simpa [hyp,nsmul_eq_mul,h,hd] using e

lemma good_susp [EquationTests] {f : Form d m K} (hf : f.Good) (hd : (d.val : K) ≠ 0) :
    (susp f).Good := by
  rw [jac]; intro L _ a x hx
  rw [map_susp,val_susp]
  intro h g
  have g' (i : Fin (m+2)) : eval (tail x) (pderiv i (f.map a 0)) = 0 := by
    have := g i.succ
    rwa [susp_d,eval_rename] at this
  have a0 := val_zero (by simpa using ((map_ne_zero a).mpr hd)) g'
  rw [a0,zero_add] at h
  exact (jac _).mp hf _ a _ (fun he => hx (funext (Fin.cases (eq_zero_of_pow_eq_zero h)
    (fun i => congrFun he i)))) a0 g'

abbrev consE : (R × V m R) ≃ₗ[R] V (m+1) R := Fin.consLinearEquiv R (fun _ => R)

lemma val_cons (f : Form d m R) (y : R × V m R) :
    val (susp f) (consE y) = val f y.2 + y.1 ^ d.val := by
  rw [val_susp]
  change val f (consE.symm (consE y)).2 + (consE.symm (consE y)).1 ^ _ = _
  rw [LinearEquiv.symm_apply_apply]


lemma Target.suspends [NumberField K] [EquationTests] {f : Form d m K} {v : FinPlace K}
    (h : Target f v 1) (hd : (d.val : IsLocalRing.ResidueField (Op v)) ≠ 0) :
    Reduces (susp f) v := by
  obtain ⟨F,hF,e,t⟩ := h
  refine ⟨1, one_ne_zero, susp F, EquationTests.of_residue _ ?_,
    consE.symm.trans (((LinearEquiv.refl _ _).prodCongr e).trans consE), ?_⟩
  · rw [map_susp]
    exact good_susp (hF.map _) hd
  · rw [map_susp,map_susp]
    intro x
    obtain ⟨y,rfl⟩ := consE.surjective x
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      val_cons, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, t, one_mul]


/-- Suspension presentation of F. -/
structure Frame (F : Form d (m+1) K) (f : Form d m K) where
  e : V (m+1) K ≃ₗ[K] K × V m K
  u : K
  ne : u ≠ 0
  shape (x) : val F x = u * (val f (e x).2 + (e x).1 ^ d.val)

namespace Frame

variable {F : Form d (m+1) K} {f g : Form d m K} (a : Frame F f) (b : Frame F g)

lemma exists_of_rel (h : Rel (susp f) F) : Nonempty (Frame F f) := by
  obtain ⟨e,u,ne,t⟩ := h
  refine ⟨e.symm.trans consE.symm,u,ne, fun x => ?_⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  obtain ⟨z,rfl⟩ := consE.surjective y
  simp [t,val_cons]

def head : V (m+1) K →ₗ[K] K :=
  (LinearMap.fst ..).comp a.e.toLinearMap

abbrev dir := a.e.symm (1,0)

@[simp] lemma head_dir : a.head a.dir = 1 := by
  simp [head,dir]

lemma shift (x) (t : K) :
    val F (x + t • a.dir) - val F x =
      a.u * ((a.head x + t) ^ d.val - a.head x ^ d.val) := by
  rw [a.shape,a.shape]
  simp [dir,head,← mul_sub]

def second (d : ℕ) (r s t : R) :=
  ((r + s + t)^d - (r + s)^d) - ((r + t)^d - r^d)

lemma mixed (x) (y) (t : K) :
    a.u * second d (a.head x) (a.head y) t =
      val F (x + y + t • a.dir) - val F (x + y) -
        (val F (x + t • a.dir) - val F x) := by
  rw [second, a.shift,a.shift,map_add,mul_sub]

lemma comm (x) (s t : K) :
    a.u * second d (a.head x) (a.head (s • b.dir)) t =
      b.u * second d (b.head x) (b.head (t • a.dir)) s := by
  rw [a.mixed,b.mixed,add_right_comm]
  abel

lemma second_ne [CharZero K] {d : ℕ} (hd : 2 < d) :
    second d (-1 : K) 1 1 ≠ second d 0 1 1 := by
  have h : second d (-1 : ℤ) 1 1 ≠ second d 0 1 1 := by
    have h : (-1 : ℤ)^d ≤ 1 := by
      simpa [abs_pow] using le_abs_self ((-1 : ℤ)^d)
    have hp : (2 : ℤ)^3 ≤ 2^d := pow_le_pow_right₀ (by decide) hd
    simp [second,show d ≠ 0 by omega,show (1:ℤ)+1=2 by decide]
    omega
  unfold second at *
  exact_mod_cast h

lemma ker_le [CharZero K] (hd : 2 < d.val) (h : a.head b.dir ≠ 0) :
    LinearMap.ker b.head ≤ LinearMap.ker a.head := by
  intro x (hx : b.head x = 0)
  change a.head x = 0
  by_contra ne
  let y := -(a.head x)⁻¹ • x
  let s := (a.head b.dir)⁻¹
  have h1 := a.comm b y s 1
  have h2 := a.comm b 0 s 1
  simp [s,y,hx,ne,h] at h1 h2
  exact second_ne hd (mul_left_cancel₀ a.ne (h1.trans h2.symm))

lemma ker_eq [CharZero K] (hd : 2 < d.val) (h : a.head b.dir ≠ 0) :
    LinearMap.ker a.head = LinearMap.ker b.head := by
  have le := a.ker_le b hd h
  refine le.antisymm' (b.ker_le a hd (fun h0 => ?_))
  have := le (show a.dir ∈ LinearMap.ker b.head from h0)
  simp at this

lemma rel (hle : LinearMap.ker a.head ≤ LinearMap.ker b.head) : Rel f g := by
  let p := a.e.symm.trans b.e
  let q := ((LinearMap.snd ..).comp p.toLinearMap).comp (LinearMap.inr ..)
  have e (x : V m K) : b.e (a.e.symm (0,x)) = (0,q x) := by
    refine Prod.ext (LinearMap.mem_ker.mp (hle ?_)) rfl
    simp [head]
  have hi : Function.Injective q := by
    intro x y h
    exact Prod.mk.inj (a.e.symm.injective (b.e.injective
      ((e x).trans ((congrArg (Prod.mk 0) h).trans (e y).symm)))) |>.2
  refine ⟨LinearEquiv.ofBijective q ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩,
    a.u / b.u, div_ne_zero a.ne b.ne, fun x => ?_⟩
  have w := (b.shape _).symm.trans (a.shape (a.e.symm (0,x)))
  have hd : d.val ≠ 0 := (lt_of_lt_of_le (by decide) d.2).ne'
  simp only [e, LinearEquiv.apply_symm_apply, zero_pow hd, add_zero] at w
  rw [div_mul_eq_mul_div, eq_div_iff b.ne,mul_comm]
  exact w

lemma stable [CharZero K] (hd : 2 < d.val) {g : ℕ → Form d m K}
    (a : ∀ i, Frame F (g i)) :
    Stable (fun i j => Rel (g i) (g j)) := by
  let s := Set.range fun i => (a i).dir
  obtain ⟨t,sub,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := K) s).mp
    (IsNoetherian.noetherian _)
  refine Stable.finite t.finite_toSet (R := fun i v => (a i).head v ≠ 0) ?_ ?_
  · intro i
    by_contra! h
    have le : Submodule.span K s ≤ LinearMap.ker (a i).head := by
      rw [e,Submodule.span_le]
      exact fun v hv => h v hv
    have := le (Submodule.subset_span (Set.mem_range_self i))
    simp at this
  · intro v hv
    obtain ⟨k,rfl⟩ := sub hv
    intro i j hi hj
    exact (a i).rel (a j)
      (((a i).ker_eq (a k) hd hi).trans ((a j).ker_eq (a k) hd hj).symm).le

end Frame

variable [NumberField K] [EquationTests]

lemma descend (hd : 2 < d.val) (h : Finiteness d (m+1) K) : Finiteness d m K := by
  apply fin_of_normalized
  intro f hf hg
  have ne : d.val ≠ 0 := by omega
  obtain ⟨φ,e,t⟩ := h _ (fun n => good_susp (hf n) (by exact_mod_cast ne))
    ((hg.and (eventual_nat ne)).mono fun v hv i => (hv.1 i).suspends hv.2)
  exact Stable.sub e (Frame.stable hd fun i => (Frame.exists_of_rel (t i 0)).some)

abbrev NonExceptional (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ P : Format, 0 < P.m → ¬ P.Exceptional → P.Shafarevich K

lemma hyp_fin (h : NonExceptional K) (hd : 2 < d.val) :
    Finiteness d m K := by
  apply descend hd
  apply descend hd
  apply descend hd
  apply (fin_iff (by omega)).mpr
  refine h _ (Nat.succ_pos _) ?_
  rintro (⟨-,e⟩|⟨-,-,e⟩)
  · exact hd.ne' (e 0)
  · change m + 1 + 1 + 1 ≤ 2 at e
    omega

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Ex
