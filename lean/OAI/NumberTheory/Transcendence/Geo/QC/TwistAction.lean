module

public import OAI.NumberTheory.Transcendence.Geo.QC.LineDuality
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Twisting and cohomology API
* `ModSh.twistBy`, `Hom.tw`, `twistMul`, and equivs when different
  ways of forming the twist are used
* `DualTwist.factor`: suppose the powers of a line bundle satisfy duality
  in degree m with dualizing twist s. For sheaves M and N
  which are e.g. finite sums of such powers, f : M → O factors
  through u : M → N if on degree m cohomology after twist s,
  f kills the kernel of u.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.ModSh

open Function

/-! ## Calculating maps on cohomology -/
section
variable {S : Site} {R : RingSh S}
  {M : ModSh R} {N : ModSh R} {P : ModSh R} {Q : ModSh R}
  {ι : Type*} {n : ℤ}

namespace Hom

lemma H_comp_apply (g : N.Hom P) (f : M.Hom N) (x : M.H n) :
    g.H n (f.H n x) = (g.comp f).H n x := by rw [comp_H]; rfl

lemma H_eq_of_stalk {f g : M.Hom N} (h : ∀ p x, f p x = g p x) (x : M.H n) :
    f.H n x = g.H n x := by
  have : f = g := Hom.ext (funext fun p ↦ LinearMap.ext (h p))
  rw [this]

lemma H_square_of_stalk {f : M.Hom N} {g : N.Hom P} {u : M.Hom Q} {v : Q.Hom P}
    (h : ∀ p x, g p (f p x) = v p (u p x)) (x : M.H n) :
    g.H n (f.H n x) = v.H n (u.H n x) := by
  rw [H_comp_apply, H_comp_apply]
  exact H_eq_of_stalk h x

def evalH (N : ModSh R) (x : M.H n) : M.Hom N →+ N.H n where
  toFun f := f.H n x
  map_zero' := by simp
  map_add' f g := by rw [add_H]; rfl

lemma evalH_apply (x : M.H n) (f : M.Hom N) : evalH N x f = f.H n x := rfl

lemma H_decomp {A : ι → ModSh R} [Fintype ι]
    (u : ∀ i, M.Hom (A i)) (v : ∀ i, (A i).Hom M)
    (h : ∀ p x, ∑ i, v i p (u i p x) = x)
    (x : M.H n) :
    ∑ i, (v i).H n ((u i).H n x) = x := by
  have hfg : ∑ i, (v i).comp (u i) = Hom.id M :=
    Hom.ext (funext fun p ↦ LinearMap.ext fun z ↦ by simpa using h p z)
  simp_rw [H_comp_apply, ← evalH_apply, ← map_sum, hfg]
  rw [evalH_apply, id_H]; rfl

end Hom
end

/-! ## Twists -/
variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {P : ModSh R}

abbrev twistBy (M : ModSh R) (L : LineBundle R) (t : ℤ) := M.twist (L^t)

def Hom.tw (f : M.Hom N) (L : LineBundle R) (t : ℤ) :
    (M.twistBy L t).Hom (N.twistBy L t) :=
  f.twist _

variable (L : LineBundle R)
@[simp]
lemma Hom.tw_stalk (f : M.Hom N) (t : ℤ) (x) : f.tw L t x = f x := rfl

theorem ShortExact.tw {f : M.Hom N} {g : N.Hom P} (h : ShortExact f g) (t : ℤ) :
    ShortExact (f.tw L t) (g.tw L t) :=
  ⟨h.inj,h.exact,h.surj⟩

/-- Identity on stalks. -/
def untwistZero (M : ModSh R) (L : LineBundle R) :
    (M.twistBy L 0).Equiv M where
  stalk _ := LinearEquiv.refl _ _
  good := Sheets.map_of_regAt fun _ _ h ↦ twist_one_regAt.mp h

@[simp]
lemma untwistZero_stalk (M : ModSh R) (x) :
    M.untwistZero L x = LinearEquiv.refl _ _ := rfl

/-- Identity on stalks. -/
def shiftLine (t u v : ℤ) (h : t + u = v) :
    ((L.powMod t).twistBy L u).Equiv (L.powMod v) where
  stalk _ := LinearEquiv.refl _ _
  good := Sheets.map_of_regAt fun x s hs ↦ by
    change (L ^ v).RegAt x s
    rw [← h, zpow_add, mul_comm]
    exact hs

@[simp]
lemma shiftLine_stalk (t u v) (h) (x) :
    shiftLine L t u v h x = LinearEquiv.refl _ _ := rfl

/-- Identity on stalks. -/
def selfTwLine (t : ℤ) : (R.self.twistBy L t).Equiv (L.powMod t) :=
  shiftLine L 0 t t (zero_add _)

@[simp]
lemma selfTwLine_stalk (t) (x) :
    selfTwLine L t x = LinearEquiv.refl _ _ := rfl

lemma smul_tw_regAt {a : R.Raw} {d t u : ℤ} {x : X} (ha : (L^d).RegAt x a)
    (e : d+t = u) {s : M.Raw} (hs : (M.twistBy L t).RegAt x s) :
    (M.twistBy L u).RegAt x (a • s) := by
  change M.TwRegAt _ _ _
  subst u
  rw [zpow_add]
  exact TwRegAt.smul hs ha

/-- Multiplication on twists. -/
def twistMul (M : ModSh R) (L : LineBundle R) (t u : ℤ)
    {d : ℤ} {a : R.Raw} (ha : (L^d).Reg a) (e : d+t = u) :
    (M.twistBy L t).Hom (M.twistBy L u) where
  stalk x := LinearMap.lsmul _ (M x) (a x)
  good := Sheets.map_of_regAt fun x _ ↦ smul_tw_regAt L (ha x) e

@[simp]
lemma twistMul_apply (t u : ℤ) {d} {a} (ha : (L^(d:ℤ)).Reg a) (e) (x y) :
    M.twistMul L t u ha e x y = a x • y := rfl

theorem reg_powCoeff (t u : ℤ) (f : (L.powMod t).Hom (L.powMod u)) :
    (L ^ (u-t)).Reg (fun x ↦ f x (1 : R x)) := by
  rw [zpow_sub, mul_comm]
  exact fun _ ↦ twRegOn_lineCoeff f (Set.mem_univ _)

theorem exists_powMul (t u : ℤ) (f : (L.powMod t).Hom (L.powMod u)) :
    ∃ s, L.powMul t u s = f := by
  refine ⟨LineBundle.sectionOfReg _ _ (reg_powCoeff L t u f),
    Hom.ext (funext fun x ↦ LinearMap.ext fun a ↦ ?_)⟩
  rw [LineBundle.powMul_apply, LineBundle.sectionOfReg_apply]
  exact (mul_comm (G := R x) _ _).trans (lineCoeff_apply f x a)

lemma Equiv.bijective_toHom_H (e : M.Equiv N) (n : ℤ) :
    Bijective (e.toHom.H n) :=
  e.toHom.bijective_H (fun x ↦ (e x).bijective) _

/-! ## Trace factorization -/

variable {K : Type*} [Field K] (α : K →+* R.Sections)

@[implicit_reducible]
def homAction (M : ModSh R) (N : ModSh R) : Module K (M.Hom N) where
  smul a f := (N.smulEnd (α a)).comp f
  smul_add _ _ _ := Hom.ext (funext fun _ ↦ LinearMap.ext fun _ ↦ smul_add (α _ _ ()) _ _)
  smul_zero _ := Hom.ext (funext fun _ ↦ LinearMap.ext fun _ ↦ smul_zero _)
  add_smul a b f := by
    change (smulEnd N (α _)).comp _ = _
    rw [map_add]
    exact Hom.ext (funext fun _ ↦ LinearMap.ext fun _ ↦ add_smul _ _ _)
  zero_smul f := by
    change (smulEnd N (α _)).comp _ = _
    rw [map_zero]
    exact Hom.ext (funext fun _ ↦ LinearMap.ext fun _ ↦ zero_smul _ _)
  one_smul f := by
    change (smulEnd N (α _)).comp _ = _
    rw [map_one]
    exact Hom.ext (funext fun _ ↦ LinearMap.ext fun _ ↦ one_smul _ _)
  mul_smul a b f := by
    change (smulEnd N (α _)).comp _ = _
    rw [map_mul]
    exact Hom.ext (funext fun _ ↦ LinearMap.ext fun _ ↦ mul_smul _ _ _)

private def pullTest (P : ModSh R) (u : M.Hom N) :
    letI := homAction α N P
    letI := homAction α M P
    (N.Hom P) →ₗ[K] M.Hom P :=
  letI := homAction α N P
  letI := homAction α M P
  { toFun f := f.comp u
    map_add' _ _ := Hom.ext (funext fun _ ↦ LinearMap.ext fun _ ↦ rfl)
    map_smul' _ _ := Hom.ext (funext fun _ ↦ LinearMap.ext fun _ ↦ rfl) }

variable {m : ℤ} (tr : P.H m →+ K)

/-- A duality property in degree m: cohomology is dual via trace to
the space of maps to P. -/
structure DualAt (M : ModSh R) : Prop where
  sep (x : M.H m) : (∀ f : M.Hom P, tr (f.H m x) = 0) → x = 0
  surj :
    letI := homAction α M P
    ∀ l : M.Hom P →ₗ[K] K, ∃ x, ∀ f, tr (f.H m x) = l f

variable {α tr}

namespace DualAt

theorem factor (hM : DualAt α tr M) (hN : DualAt α tr N)
    (u : M.Hom N) (f : M.Hom P)
    (h : ∀ x, u.H m x = 0 → f.H m x = 0) :
    ∃ g : N.Hom P, g.comp u = f := by
  let := homAction α M P
  let := homAction α N P
  change f ∈ LinearMap.range (pullTest α P u)
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := LinearMap.range _), Submodule.mem_dualCoannihilator]
  intro l hl
  obtain ⟨x,hx⟩ := hM.surj l
  rw [← hx, h x _, map_zero]
  apply hN.sep
  intro g
  rw [Hom.H_comp_apply, hx]
  exact (Submodule.mem_dualAnnihilator ..).mp hl _ ⟨g,rfl⟩

theorem of_decomp {ι : Type*} [Fintype ι] {A : ι → ModSh R}
    (h : ∀ i, DualAt α tr (A i))
    (u : ∀ i, M.Hom (A i)) (v : ∀ i, (A i).Hom M)
    (huv : ∀ p x, ∑ i, v i p (u i p x) = x) :
    DualAt α tr M where
  sep x hx := by
    have hz i : (u i).H m x = 0 := (h i).sep _ fun _ ↦ by rw [Hom.H_comp_apply,hx]
    rw [← Hom.H_decomp u v huv x]
    simp [hz]
  surj := by
    let := fun i ↦ homAction α (A i) P
    let := homAction α M P
    intro l
    choose y hy using fun i ↦ (h i).surj (l.comp (pullTest α P (u i)))
    refine ⟨∑ i, (v i).H m (y i), fun f ↦ ?_⟩
    simp_rw [map_sum, Hom.H_comp_apply, hy, LinearMap.comp_apply]
    rw [← map_sum]
    congr 1
    change ∑ i, (f.comp (v i)).comp (u i) = _
    exact Hom.ext (funext fun p ↦ LinearMap.ext fun x ↦ by
      simp only [Hom.sum_stalk, Hom.comp_stalk, LinearMap.sum_apply, LinearMap.comp_apply, ← map_sum, huv])

theorem of_equiv (h : DualAt α tr N) (e : M.Equiv N) :
    DualAt α tr M :=
  of_decomp (A := fun _ : Unit ↦ N) (fun _ ↦ h)
    (fun _ ↦ e.toHom) (fun _ ↦ e.symm.toHom) (by simp)

theorem twPi {L : LineBundle R} {t : ℤ} {ι : Type*} [Finite ι] {A : ι → ModSh R}
    (h : ∀ i, DualAt α tr ((A i).twistBy L t)) :
    DualAt α tr ((pi A).twistBy L t) := by
  classical
  cases nonempty_fintype ι
  apply of_decomp h (fun i ↦ (proj A i).tw L t) (fun i ↦ (single A i).tw L t)
  intro p x
  change ∑ i, (Pi.single i (x i) : ∀ i, A i |>.stalk p) = x
  funext i
  rw [Finset.sum_apply]
  exact Fintype.sum_pi_single i x

end DualAt

/-! Apply duality of powers. -/
variable {L} {s : ℤ}

abbrev addTrace (t : L.Trace α m s) : (L.powMod s).H m →+ K :=
  t.toAddMonoidHom

theorem dualAt_pow {t : L.Trace α m s} (ht : L.IsDualizing α m s t) (i : ℤ) :
    DualAt α (addTrace t) (L.powMod i) where
  sep x h := by
    let := Module.compHom (L.powMod (s-i)).Sections α
    apply (ht i).1
    rw [map_zero]
    exact LinearMap.ext fun y ↦ h (L.powMul i s y)
  surj := by
    let := homAction α (L.powMod i) (L.powMod s)
    let := Module.compHom (L.powMod (s-i)).Sections α
    intro l
    let u : (L.powMod (s-i)).Sections →ₗ[K] (L.powMod i).Hom (L.powMod s) :=
      { toFun := L.powMul i s
        map_add' := L.powMul_add _ _
        map_smul' := fun c ↦ L.powMul_smul _ _ (α c) }
    obtain ⟨x,hx⟩ := (ht i).2 (l.comp u)
    refine ⟨x, fun f ↦ ?_⟩
    obtain ⟨y,rfl⟩ := exists_powMul L _ _ f
    exact LinearMap.congr_fun hx y

def DualTwist (L : LineBundle R) (α : K →+* R.Sections) (m s : ℤ) (M : ModSh R) :=
  ∀ ⦃t : L.Trace α m s⦄, L.IsDualizing α m s t →
    DualAt α (addTrace t) (M.twistBy L s)

namespace DualTwist

theorem pow (i : ℤ) : DualTwist L α m s (L.powMod i) :=
  fun _ ht ↦ (dualAt_pow ht (i+s)).of_equiv (shiftLine L i s _ rfl)

theorem self : DualTwist L α m s R.self := pow 0

theorem pi {ι : Type*} [Finite ι] {A : ι → ModSh R} (h : ∀ i, DualTwist L α m s (A i)) :
    DualTwist L α m s (ModSh.pi A) :=
  fun _ ht ↦ DualAt.twPi fun i ↦ h i ht

theorem factor (hM : DualTwist L α m s M) (hN : DualTwist L α m s N)
    (ht : L.HasDuality α m s) (u : M.Hom N) (f : M.Hom R.self)
    (h : ∀ x, (u.tw L s).H m x = 0 → (f.tw L s).H m x = 0) :
    ∃ g : N.Hom R.self, g.comp u = f := by
  obtain ⟨t,ht⟩ := ht
  obtain ⟨g,hg⟩ := (hM ht).factor (hN ht) (u.tw L s)
    ((selfTwLine L s).toHom.comp (f.tw L s)) (fun x hx ↦ by rw [← Hom.H_comp_apply,h x hx,map_zero])
  exact ⟨(twistHomEquiv N R.self (L^s)).symm ((selfTwLine L s).symm.toHom.comp g),
    Hom.ext (funext fun x ↦ LinearMap.ext fun y ↦ by
      have hxy := congrArg (fun k : (M.twistBy L s).Hom (L.powMod s) ↦ Hom.stalk k x y) hg
      exact hxy)⟩

end DualTwist
end OAI.NumberTheory.Transcendence.ModSh
