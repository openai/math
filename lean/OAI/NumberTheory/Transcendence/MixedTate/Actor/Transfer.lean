module

import Mathlib.NumberTheory.Padics.ProperSpace
public import OAI.NumberTheory.Transcendence.MixedTate.Actor.Series
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor

/-!
# Specializing the loop periods

We work with a partial specialization of complex numbers (via its graph).
Under a specialization of all the loop periods coming from a Betti
substitution, we show the torsor calculations are themselves integral
(over the Betti coefficient ring).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic

open Curves Series Function

/-- Graph of a partial specialization. -/
structure Graph where
  edge : ℂ → ℂ → Prop
  rat (q : ℚ) : edge q q
  add {a a' b b'} : edge a a' → edge b b' → edge (a+b) (a'+b')
  mul {a a' b b'} : edge a a' → edge b b' → edge (a*b) (a'*b')
  eq_zero {b} : edge 0 b → b = 0

namespace Graph

variable (g : Graph) {a a' b b' : ℂ}

theorem zero : g.edge 0 0 := by simpa using g.rat 0
theorem one : g.edge 1 1 := by simpa using g.rat 1

theorem int (z : ℤ) : g.edge z z := by simpa using g.rat z

theorem neg (h : g.edge a a') : g.edge (-a) (-a') := by
  simpa using g.mul (g.rat (-1)) h

theorem uniq (h : g.edge a a') (k : g.edge a b') : a' = b' :=
  sub_eq_zero.mp (g.eq_zero (by
    rw [sub_eq_add_neg]; simpa using g.add h (g.neg k)))

theorem sum {ι : Type*} (s : Finset ι) {v w : ι → ℂ}
    (h : ∀ i, g.edge (v i) (w i)) : g.edge (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using g.zero
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact g.add (h i) ih

theorem pow (h : g.edge a a') (n : ℕ) : g.edge (a^n) (a'^n) := by
  induction n with
  | zero => simpa using g.one
  | succ n ih => rw [pow_succ, pow_succ]; exact g.mul ih h

open MvPolynomial in
theorem mv {ι : Type*} {v w : ι → ℂ}
    (h : ∀ i, g.edge (v i) (w i)) (p : MvPolynomial ι ℚ) :
    g.edge (aeval v p) (aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C q => simpa using g.rat q
  | add _ _ ih jh => simpa using g.add ih jh
  | mul_X _ i ih => simpa using g.mul ih (h i)

open MvPolynomial in
theorem exists_of_rel {ι : Type*} {v w : ι → ℂ}
    (h : ∀ p : MvPolynomial ι ℚ, aeval v p = 0 → aeval w p = 0) :
    ∃ g : Graph, ∀ i, g.edge (v i) (w i) := by
  refine ⟨⟨fun a b => ∃ p : MvPolynomial ι ℚ, aeval v p = a ∧ aeval w p = b,
    ?_, ?_, ?_, ?_⟩, fun i => ⟨MvPolynomial.X i, by simp⟩⟩
  · exact fun q => ⟨MvPolynomial.C q, by simp⟩
  · rintro _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩
    exact ⟨p+q, by simp⟩
  · rintro _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩
    exact ⟨p*q, by simp⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h p hp

/-- Close under fractions with nonzero specialized denominator. -/
def frac : Graph where
  edge x y := ∃ a b, g.edge a b ∧ b ≠ 0 ∧ g.edge (a*x) (b*y)
  rat q := ⟨1, 1, g.one, one_ne_zero, by simpa using g.rat q⟩
  eq_zero := by
    rintro y ⟨a, b, _, hb, h⟩
    rw [mul_zero] at h
    exact (mul_eq_zero.mp (g.eq_zero h)).resolve_left hb
  mul := by
    rintro x y z w ⟨a, b, h, hb, h'⟩ ⟨c, d, k, hd, k'⟩
    refine ⟨_, _, g.mul h k, mul_ne_zero hb hd, ?_⟩
    convert g.mul h' k' using 1 <;> ring
  add := by
    rintro x y z w ⟨a, b, h, hb, h'⟩ ⟨c, d, k, hd, k'⟩
    refine ⟨_, _, g.mul h k, mul_ne_zero hb hd, ?_⟩
    convert g.add (g.mul h' k) (g.mul h k') using 1 <;> ring

theorem to_frac (h : g.edge a b) : g.frac.edge a b :=
  ⟨1, 1, g.one, one_ne_zero, by simpa⟩

theorem inv_frac (h : g.edge a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    g.frac.edge a⁻¹ b⁻¹ :=
  ⟨a, b, h, hb, by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]; exact g.one⟩

open scoped ComplexConjugate

def starGraph : Graph where
  edge x y := conj x = y
  rat _ := by simp
  add h k := by simp [h, k]
  mul h k := by simp [h, k]
  eq_zero h := by simpa using h.symm

/-- Conjugate then specialize. -/
def preStar : Graph where
  edge x y := g.edge (conj x) y
  rat q := by simpa using g.rat q
  add h k := by simpa using g.add h k
  mul h k := by simpa using g.mul h k
  eq_zero h := g.eq_zero (by simpa using h)

def Conjugates : Prop := ∀ a, g.edge a (conj a)

open Filter in
/-- Eventual part of a sequence of graphs. -/
def eventual (G : ℕ → Graph) : Graph where
  edge x y := ∀ᶠ n in atTop, (G n).edge x y
  rat q := Eventually.of_forall fun n => (G n).rat q
  add h k := (h.and k).mono fun n e => (G n).add e.1 e.2
  mul h k := (h.and k).mono fun n e => (G n).mul e.1 e.2
  eq_zero h := let ⟨n, e⟩ := h.exists; (G n).eq_zero e

/-- Two series specializing one to the other. -/
def Twin (F H : U ℂ) : Prop := ∀ w, g.edge (F.val w) (H.val w)

namespace Twin

variable {g} {F F' H H' : U ℂ}

theorem uniq (h : g.Twin F F') (k : g.Twin F H') : F' = H' :=
  Subtype.ext (Series.ext fun w _ => g.uniq (h w) (k w))

theorem mul (h : g.Twin F F') (k : g.Twin H H') : g.Twin (F*H) (F'*H') := by
  intro w
  rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_apply _ _ (by simp), mul_apply _ _ (by simp)]
  exact g.sum _ fun _ => g.mul (h _) (k _)

theorem proj (h : g.Twin F F') (i : Bool) : g.Twin (axis i F) (axis i F') := by
  intro w
  rw [axis_val, axis_val]
  split
  · exact h _
  · exact g.zero

end Twin

/-- Subring of pairs. -/
def pairs : Subring (ℂ × ℂ) where
  carrier := {p | g.edge p.1 p.2}
  zero_mem' := g.zero
  one_mem' := g.one
  add_mem' := g.add
  mul_mem' := g.mul
  neg_mem' := g.neg

def first : g.pairs →+* ℂ :=
  (RingHom.fst ℂ ℂ).comp g.pairs.subtype

def second : g.pairs →+* ℂ :=
  (RingHom.snd ℂ ℂ).comp g.pairs.subtype

theorem first_injective : Injective g.first := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨x, y⟩, h⟩ (e : x = 0)
  subst x
  exact Subtype.ext (Prod.ext rfl (g.eq_zero h))

theorem mem_first (h : g.edge a b) : a ∈ g.first.range :=
  ⟨⟨(a, b), h⟩, rfl⟩

theorem twin_of_carry (f : U g.pairs) :
    g.Twin (carry g.first f) (carry g.second f) := by
  intro w
  rw [val_carry, val_carry, map_apply, map_apply]
  exact (f.val w).property

theorem Twin.inv {g : Graph} {F F' : U ℂ} (h : g.Twin F F') : g.Twin F⁻¹ F'⁻¹ := by
  obtain ⟨f, rfl⟩ := exists_carry g.first g.first_injective F (fun w => g.mem_first (h w))
  rw [h.uniq (g.twin_of_carry f), ← map_inv, ← map_inv]
  exact g.twin_of_carry _

/-- A normalized solution also specializes under a specialization of
the original series (assuming leading terms invertible in the graph). -/
theorem specialize {z y y' : Bool → U ℂ} (h : Solution z y)
    (hy : ∀ i, g.Twin (y i) (y' i))
    (hu : ∀ i, ∃ w w', g.edge w w' ∧ (dia y i).val [i] * w = 1) :
    ∃ z', Solution z' y' ∧ ∀ i, g.Twin (z i) (z' i) := by
  have ex (j) : ∃ f, g.Twin (z j) f := by
    obtain ⟨f, e⟩ := exists_carry g.first g.first_injective (z j) (h.recover g.first.range
      (fun i w => g.mem_first (hy i w))
      (fun i => let ⟨_, _, a, b⟩ := hu i; ⟨_, g.mem_first a, b⟩) j)
    rw [← e]
    exact ⟨_, g.twin_of_carry f⟩
  choose z' hz using ex
  refine ⟨z', ⟨?_, ?_⟩, hz⟩
  · intro i
    have e : g.Twin (z i * dia y i) (z' i * dia y' i) :=
      (hz i).mul ((hy i).proj i)
    rw [h.inter] at e
    exact e.uniq ((hy i).mul (hz i))
  · intro i j k
    have e := (hz j).proj i
    rw [h.norm i j k] at e
    exact e.uniq ((hz k).proj i)

end Graph

/-! ## Transfer calculation -/

/-- Exponential of a period times an individual letter. -/
def circ (t : ℂ) (i : Bool) : U ℂ := ⟨Series.exp (t • X i), by simp⟩

theorem circ_leading (t : ℂ) : Leading (circ t) t := by
  intro i j
  simp [circ, exp_apply_singleton, X_apply]

theorem circ_add (t v : ℂ) (i : Bool) :
    circ (t+v) i = circ t i * circ v i := by
  apply Subtype.ext
  simp only [circ, add_smul]
  exact exp_add (((Commute.refl _).smul_left t).smul_right v)

theorem circ_axis (t : ℂ) (i : Bool) : axis i (circ t i) = circ t i := by
  apply Subtype.ext
  simp [axis, val_runU, send, circ, subst_exp, mask, x_val]

@[simp] theorem circ_zero (i : Bool) : circ 0 i = 1 := Subtype.ext (by simp [circ])

theorem circ_int (n : ℤ) (t : ℂ) (i : Bool) :
    circ (n*t) i = circ t i ^ n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, circ_add, ih, zpow_add_one]
  | pred n ih =>
    rw [zpow_sub_one, ←ih, eq_mul_inv_iff_mul_eq, ←circ_add]; congr 2
    push_cast
    ring

theorem Graph.circ_twin (g : Graph) {t u : ℂ} (h : g.edge t u) (i : Bool) :
    g.Twin (circ t i) (circ u i) := by
  intro w
  simp only [circ, Series.exp, univariate_smul_X_apply]
  split
  · exact g.mul (g.rat _) (g.pow h _)
  · exact g.zero

/-- Complex loop comparison in coordinates. -/
structure LoopModel where
  t : ℂ
  nz : t ≠ 0
  /-- The two positive loop periods -/
  L : Bool → U ℂ
  /-- Two transports *to* the basepoint, relating the tamely normalized
  exponentials to the loops via conjugation -/
  B : Bool → U ℂ
  inter (i) : B i * circ t i = L i * B i
  norm (i j k) : axis i (B j) = axis i (B k)

namespace LoopModel

variable (m : LoopModel)

theorem diag (i : Bool) : dia m.L i = circ m.t i :=
  Solution.of_inter _ m.inter (circ_axis _) i

theorem solution : Solution m.B m.L where
  inter i := by rw [diag, m.inter]
  norm := m.norm

theorem leading : Leading m.L m.t := by
  intro i j
  rw [letter_inter (m.inter i), circ_leading _ i]

theorem bijective : Bijective (runU m.L) :=
  m.leading.bijective (isUnit_iff_ne_zero.mpr m.nz)

def A : U ℂ := (m.B true)⁻¹ * m.B false

def psi : PowS ℂ →ₐ[ℂ] PowS ℂ :=
  (ad (m.B false)⁻¹).comp (send m.L)

@[simp] theorem aug_psi (f) : aug (m.psi f) = aug f := by simp [psi]

def psiU (f : U ℂ) : U ℂ :=
  (m.B false)⁻¹ * runU m.L f * m.B false

theorem val_psiU (f : U ℂ) : (m.psiU f).val = m.psi f.val := by
  rw [psi, AlgHom.comp_apply, ad_apply, inv_inv]
  rfl

theorem psiU_eq_one (f : U ℂ) (h : m.psiU f = 1) : f = 1 := by
  rw [psiU, mul_assoc, inv_mul_eq_one] at h
  apply m.bijective.1
  rw [map_one]
  exact mul_eq_right.mp h.symm

theorem psiU_false : m.psiU (x false) = circ m.t false := by
  rw [psiU, runU_x, mul_assoc, ←m.inter, inv_mul_cancel_left]

theorem psiU_true :
    m.A * m.psiU (x true) = circ m.t true * m.A := by
  rw [A, psiU, runU_x]
  apply mul_left_cancel (a := m.B true)
  simp only [←mul_assoc, mul_inv_cancel, one_mul]
  rw [m.inter, mul_inv_cancel_right]

variable {R : Type} [CommRing R]

/-- The specialization input for one Galois element. -/
structure Switch (e : R →+* ℂ) (g : Graph) (c : R) (z : Bool → U R) : Prop where
  inj : Injective e
  unit : IsUnit c
  t : g.edge m.t (e c * m.t)
  ti : g.edge m.t⁻¹ (e c * m.t)⁻¹
  loop (i) : g.Twin (m.L i) (runU m.L (carry e (z i)))

namespace Switch

variable {m} {e : R →+* ℂ} {g : Graph} {c : R} {z : Bool → U R}
variable (s : m.Switch e g c z)
include s

theorem diag_shift (i : Bool) :
    runU (dia m.L) (carry e (dia z i)) = circ (e c * m.t) i := by
  change runU _ (carry e (axis i (z i))) = _
  rw [carry_axis, ← m.solution.axis_run]
  have h := (s.loop i).proj i
  change g.Twin (dia m.L i) _ at h
  rw [m.diag] at h
  exact h.uniq (g.circ_twin s.t i)

theorem diag_letter (i : Bool) :
    (dia z i).val [i] = c := by
  have h := congrArg (fun f : U ℂ => f.val [i]) (s.diag_shift i)
  rw [m.leading.dia.run, val_carry, map_apply, circ_leading _ i, ite_eq_left rfl,
    mul_comm (e c)] at h
  exact s.inj (mul_left_cancel₀ m.nz h)

theorem diag_unit (i : Bool) : IsUnit ((dia z i).val [i]) := by
  rw [s.diag_letter]
  exact s.unit

/-- If the cyclotomic value is an ordinary integer, the diagonal
projection is the corresponding power. -/
theorem diag_int (n : ℤ) (hn : c = n) (i : Bool) :
    dia z i = x i ^ n := by
  apply carry_inj s.inj
  apply (m.leading.dia.bijective (isUnit_iff_ne_zero.mpr m.nz)).1
  rw [s.diag_shift, map_zpow, carry_x, map_zpow, runU_x, m.diag, hn, map_intCast, circ_int]

/-- Solve for the two Betti displacement series integral over the
specified coefficient ring. -/
theorem displacement :
    ∃ d : Bool → U R, Solution d z ∧
      g.Twin m.A (m.A * m.psiU (carry e ((d true)⁻¹ * d false))) := by
  obtain ⟨b', hb', ht⟩ := g.specialize m.solution s.loop (fun i =>
    ⟨_, _, s.ti, by rw [m.diag, circ_leading _ i, ite_eq_left rfl, mul_inv_cancel₀ m.nz]⟩)
  obtain ⟨d', hd', hb⟩ := m.solution.uncomp (z := fun i => carry e (z i))
    hb' m.leading (isUnit_iff_ne_zero.mpr m.nz)
  obtain ⟨d, hd, hdd⟩ := hd'.descend (a' := z) s.inj (fun i => rfl) s.diag_unit
  refine ⟨d, hd, ?_⟩
  have h := (ht true).inv.mul (ht false)
  rw [hb, hb] at h
  rw [psiU, map_mul, map_inv, hdd, hdd, map_mul, map_inv, A]
  simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] at h ⊢
  exact h

end Switch


open scoped ComplexConjugate

/-- Produce the arithmetic Hoffman input from transfer on loops. -/
theorem actor
    (period_m : m.t = period) (kz : IsKZ m.A.val)
    (real : ∀ w, conj (m.A.val w) = m.A.val w)
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
    (e : ℤ_[2] →+* ℂ) (χ : Γ →* ℤ_[2]) (hχ : Continuous χ)
    (c g : Γ) (hc : χ c = -1) (hg : χ g = 5)
    (z : Γ → Bool → U ℤ_[2]) (cont : Continuous z)
    (zone : z 1 = x)
    (zmul : ∀ s t, z (s*t) = fun i => runU (z s) (z t i))
    (hswitch : ∀ s, ∃ G : Graph,
      m.Switch e G (χ s) (z s) ∧ (s = c → G.Conjugates)) :
    ActorAssembly := by
  choose G hs hconj using hswitch
  choose d hd ht using fun s => (hs s).displacement
  have hu s := (hs s).diag_unit
  have cont_d : Continuous d := solution_continuous hd hu cont
  have done : d 1 = fun _ => 1 := (hd 1).unique (by rw [zone]; exact .one) (hu 1)
  have dmul (s t) : d (s*t) = fun i => runU (z s) (d t i) * d s i :=
    (hd _).unique (by rw [zmul]; exact (hd s).comp (hd t)) (hu (s*t))
  let h (s) := (d s true)⁻¹ * d s false
  have hc' : h c = 1 := by
    have eq : (G c).Twin m.A m.A := by
      intro w
      simpa [real] using hconj c rfl (m.A.val w)
    apply carry_inj (hs c).inj
    rw [map_one]
    exact m.psiU_eq_one _ (mul_eq_left.mp ((ht c).uniq eq))
  let φ (s) := (ad (d s false)⁻¹).comp (send (z s))
  let f (s) (u) := (d s false)⁻¹ * runU (z s) u * d s false
  have fval s u : φ s u.val = (f s u).val := by
    unfold φ
    rw [AlgHom.comp_apply, ad_apply, inv_inv]
    rfl
  have ff s : f s (x false) = dia (z s) false := by
    unfold f
    rw [runU_x, mul_assoc, ←(hd s).inter, inv_mul_cancel_left]
  have ft s : h s * f s (x true) = dia (z s) true * h s := by
    unfold h f
    rw [runU_x]
    apply mul_left_cancel (a := d s true)
    rw [←mul_assoc (d s true) (dia _ _), (hd s).inter]
    simp [mul_assoc]
  have fc i : f c (x i) = (x i)⁻¹ := by
    have fdiag : f c (x i) = dia (z c) i := by
      cases i
      · exact ff c
      · simpa [hc'] using ft c
    rw [fdiag, (hs c).diag_int (-1) (by simpa), zpow_neg, zpow_one]
  have p s (n : ℕ) (hn : χ s = n) :
      φ s (1 + X false) = (1 + X false)^n ∧
        (h s).val * φ s (1 + X true) = (1 + X true)^n * (h s).val := by
    have e' (i) : dia (z s) i = x i ^ n := by
      simpa using (hs s).diag_int n (by simpa) i
    constructor
    · rw [← x_val, fval, ff, e']
      rfl
    · rw [← x_val, fval]
      exact congrArg Subtype.val ((ft s).trans (by rw [e']))
  refine ⟨m.A.val, Γ, inferInstance, inferInstance, ⟨{
    kz := kz
    compact := inferInstance
    ι := e
    injective := (hs c).inj
    χ := χ
    c := c
    g := g
    χ_c := hc
    χ_g := hg
    continuous_χ := hχ
    h := fun s => (h s).val
    φ := φ
    aug_h := fun s => aug_principal _
    h_one := by simp [h, done]
    h_c := by rw [hc']; rfl
    aug_φ := by simp [φ]
    ψ := m.psi
    aug_ψ := m.aug_psi
    ψ_X := by
      rw [← x_val, ← val_psiU, psiU_false, ← period_m]
      rfl
    ψ_Y := by
      rw [← x_val, ← val_psiU, ← period_m]
      exact congrArg Subtype.val m.psiU_true
    φ_ker := fun {s} ks => by simpa using p s 1 (by simpa)
    φ_g := p g 5 (by simpa)
    φ_c := fun i => by
      rw [← x_val, fval, fc]
      exact congrArg Subtype.val (mul_inv_cancel (x i))
    continuous_h := ?_
    h_mul := ?_
    transfer := ?_
  }⟩⟩
  · intro w
    have : Continuous h := by unfold h; fun_prop
    exact (continuous_get w).comp this.subtype_val
  · intro s t
    rw [fval]
    have e' : h (s*t) = h s * f s (h t) := by
      simp [h, dmul, f, mul_assoc]
    exact congrArg Subtype.val e'
  · intro s p
    rw [←period_m, ←val_carry, ←val_psiU]
    intro hp
    apply (G s).eq_zero
    rw [←hp]
    apply (G s).mv
    rintro (_|w)
    · exact (hs s).t
    · exact ht s w

end LoopModel

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic
