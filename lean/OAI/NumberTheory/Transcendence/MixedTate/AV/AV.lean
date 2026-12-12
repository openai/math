module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lattice

/-!
# Basic inputs for abelian varieties

* `HomTheory`: complex uniformization is full on AVs over algebraically
  closed fields.
* `RiemannTheory`: existence of a Riemann form. See also stronger
  polarization data later.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G : AGp S} {s : S.pt ℂ}

/-- Positive integral Riemann form (positivity convention:
`form v (I • v)` positive for nonzero v). -/
@[ext]
structure Riemann (G : AGp S) (s : S.pt ℂ) where
  form : G.Lie s →ₗ[ℝ] G.Lie s →ₗ[ℝ] ℝ
  alt (v : G.Lie s) : form v v = 0
  compat (v w : G.Lie s) : form (Complex.I • v) (Complex.I • w) = form v w
  integral (v w : G.lattice s) : ∃ n : ℤ, n = form v w
  pos (v : G.Lie s) : v ≠ 0 → 0 < form v (Complex.I • v)

class HomTheory : Prop where
  full {k : Type} [Field k] [IsAlgClosed k] {A B : AGp (Sp k)} {q : (Sp k).pt ℂ}
    (hA : A.AbVar) (hB : B.AbVar) (l : A.Lie q →ₗ[ℂ] B.Lie q)
    (hl : ∀ v ∈ A.lattice q, l v ∈ B.lattice q) :
    ∃ f : A ⟶ B, f.d q = l

class RiemannTheory : Prop where
  exists_form {S : Scheme.{0}} {G : AGp S} (h : G.AbVar) (s : S.pt ℂ) : Nonempty (G.Riemann s)

namespace Riemann

variable (P : G.Riemann s)

lemma skew (v w : G.Lie s) : P.form v w = -P.form w v := by
  have := P.alt (v + w)
  simpa [P.alt, add_eq_zero_iff_eq_neg] using this

lemma skew_I (v w : G.Lie s) :
    P.form (Complex.I • v) w = -P.form v (Complex.I • w) := by
  rw [← P.compat v, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_neg]

lemma rational (v w : G.latticeQ s) : ∃ q : ℚ, q = P.form v w := by
  obtain ⟨m,hm,hv⟩ := mem_latticeQ.mp v.property
  obtain ⟨n,hn,hw⟩ := mem_latticeQ.mp w.property
  obtain ⟨a,e⟩ := P.integral ⟨_,hv⟩ ⟨_,hw⟩
  change _ = P.form (m • v.val) (n • w.val) at e
  refine ⟨a / m / n, ?_⟩
  push_cast
  rw [e, map_nsmul, map_nsmul, LinearMap.smul_apply]
  simp only [nsmul_eq_mul]
  field_simp

def intForm : G.lattice s →ₗ[ℤ] G.lattice s →ₗ[ℤ] ℤ := by
  let f (v w) := (P.integral v w).choose
  have hf (v w) : (f v w : ℝ) = P.form v w := (P.integral v w).choose_spec
  refine LinearMap.mk₂ ℤ f ?_ ?_ ?_ ?_
  all_goals
    intros
    apply Int.cast_injective (α := ℝ)
    simp [hf]

@[simp] lemma intForm_cast (v w) : (P.intForm v w : ℝ) = P.form v w :=
  (P.integral v w).choose_spec

def ratForm : G.latticeQ s →ₗ[ℚ] G.latticeQ s →ₗ[ℚ] ℚ := by
  let f (v w) := (P.rational v w).choose
  have hf (v w) : (f v w : ℝ) = P.form v w := (P.rational v w).choose_spec
  refine LinearMap.mk₂ ℚ f ?_ ?_ ?_ ?_
  all_goals
    intros
    apply Rat.cast_injective (α := ℝ)
    simp [hf, Rat.smul_def]

@[simp] lemma ratForm_cast (v w) : (P.ratForm v w : ℝ) = P.form v w :=
  (P.rational v w).choose_spec

@[simp] lemma ratForm_incQ (v w : G.lattice s) :
    P.ratForm (G.incQ s v) (G.incQ s w) = P.intForm v w := by
  apply Rat.cast_injective (α := ℝ); simp

lemma form_alt : P.form.IsAlt := P.alt

lemma intForm_alt : P.intForm.IsAlt := by
  intro v
  apply Int.cast_injective (α := ℝ); simp [P.alt]

lemma ratForm_alt : P.ratForm.IsAlt := by
  intro v
  apply Rat.cast_injective (α := ℝ); simp [P.alt]

lemma form_nondegenerate : P.form.Nondegenerate := by
  have L : P.form.SeparatingLeft := by
    intro v hv
    by_contra h
    exact (P.pos v h).ne' (hv _)
  exact ⟨L, fun v hv => L v (fun w => by rw [P.skew, hv, neg_zero])⟩

lemma intForm_nondegenerate [ExpTheory] (h : G.AbVar) : P.intForm.Nondegenerate := by
  have L : P.intForm.SeparatingLeft := by
    intro v hv
    have e : P.form v = 0 := LinearMap.ext_on (h.span_lattice s) fun w hw =>
      (P.intForm_cast v ⟨w,hw⟩).symm.trans (by simp [hv])
    exact Subtype.ext (P.form_nondegenerate.1 v.val (by simp [e]))
  exact ⟨L, fun v hv => L v (fun w => P.intForm_alt.eq_iff.mpr (hv w))⟩

lemma ratForm_nondegenerate [ExpTheory] (h : G.AbVar) : P.ratForm.Nondegenerate := by
  have L : P.ratForm.SeparatingLeft := by
    intro v hv
    have e : P.form v = 0 := LinearMap.ext_on (h.span_latticeQ s) fun w hw =>
      (P.ratForm_cast v ⟨w,hw⟩).symm.trans (by simp [hv])
    exact Subtype.ext (P.form_nondegenerate.1 v.val (by simp [e]))
  exact ⟨L, fun v hv => L v (fun w => P.ratForm_alt.eq_iff.mpr (hv w))⟩

variable {T : Scheme.{0}} {H : AGp T} {t : T.pt ℂ}
variable (l : H.Lie t →ₗ[ℂ] G.Lie s) (hi : Function.Injective l)
variable (hz : ∀ v ∈ H.lattice t, l v ∈ G.lattice s)

def pull : H.Riemann t where
  form := P.form.compl₁₂ (l.restrictScalars ℝ) (l.restrictScalars ℝ)
  alt v := P.alt (l v)
  compat v w := by
    change P.form (l _) (l _) = P.form (l _) (l _)
    rw [map_smul l, map_smul l, P.compat]
  integral v w := P.integral ⟨_,hz _ v.property⟩ ⟨_,hz _ w.property⟩
  pos v hv := by
    change 0 < P.form (l _) (l _)
    rw [map_smul]
    exact P.pos _ ((map_ne_zero_iff l hi).mpr hv)

@[simp] lemma pull_form (v w : H.Lie t) :
    (P.pull l hi hz).form v w = P.form (l v) (l w) := rfl

end Riemann

lemma AbVar.exists_riemann [RiemannTheory] (h : G.AbVar) (s : S.pt ℂ) :
    Nonempty (G.Riemann s) :=
  RiemannTheory.exists_form h s

/-! ### Morphisms up to isogeny -/

variable [ExpTheory] [HomTheory]
variable {k : Type} [Field k] [IsAlgClosed k]
variable {A B : AGp (Sp k)} {q : (Sp k).pt ℂ}

lemma HomTheory.full_unique (hA : A.AbVar) (hB : B.AbVar)
    (l : A.Lie q →ₗ[ℂ] B.Lie q)
    (hl : ∀ v ∈ A.lattice q, l v ∈ B.lattice q) :
    ∃! f : A ⟶ B, f.d q = l := by
  obtain ⟨f,rfl⟩ := HomTheory.full hA hB l hl
  exact ⟨f,rfl,fun _ e => hA.d_injective q e⟩

lemma HomTheory.fullQ (hA : A.AbVar) (hB : B.AbVar)
    (l : A.Lie q →ₗ[ℂ] B.Lie q)
    (hl : ∀ v ∈ A.latticeQ q, l v ∈ B.latticeQ q) :
    ∃ n : ℕ, 0 < n ∧ ∃ f : A ⟶ B, f.d q = n • l := by
  obtain ⟨n,hn,he⟩ := exists_nsmul_maps_lattice hl
  exact ⟨n, hn, HomTheory.full hA hB _ he⟩

namespace Mark

open Matrix

variable {i j : Type*} [Fintype i] [Fintype j]

lemma exists_hom_nsmul (m : A.Mark q i) (m' : B.Mark q j)
    (hA : A.AbVar) (hB : B.AbVar) (P : Matrix j i ℚ)
    (h : P.map Rat.cast * m.J = m'.J * P.map Rat.cast) :
    ∃ n : ℕ, 0 < n ∧ ∃ f : A ⟶ B, m.Rep m' (f.d q) (n • P) := by
  obtain ⟨l,hl⟩ := m.exists_f m' h
  obtain ⟨n,h,f,e⟩ := HomTheory.fullQ hA hB l (@hl.latticeQ)
  exact ⟨n,h,f,e.symm ▸ hl.nsmul n⟩

omit [ExpTheory] [HomTheory] [Fintype j] in
lemma Rep.int {T : Scheme.{0}} {H : AGp T} {t : T.pt ℂ} {m : G.Mark s i} {m' : H.Mark t j}
    {l : G.Lie s →ₗ[ℂ] H.Lie t} {P : Matrix j i ℤ}
    (h : m.Rep m' l (P.map Int.cast)) (hm : m.Integral) (hm' : m'.Integral)
    (v : i → ℤ) :
    l (m.int hm v) = m'.int hm' (P *ᵥ v) := by
  have e : (P.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) =
      P.map (Int.castRingHom ℝ) := by ext; simp
  rw [int_apply, int_apply, h.real, e]
  exact congrArg m'.real (funext ((Int.castRingHom ℝ).map_mulVec P v)).symm

omit [ExpTheory] [HomTheory] [Fintype j] in
lemma Rep.lattice {T : Scheme.{0}} {H : AGp T} {t : T.pt ℂ} {m : G.Mark s i} {m' : H.Mark t j}
    {l : G.Lie s →ₗ[ℂ] H.Lie t} {P : Matrix j i ℤ}
    (h : m.Rep m' l (P.map Int.cast)) (hm : m.Integral) (hm' : m'.Integral) :
    ∀ v ∈ G.lattice s, l v ∈ H.lattice t := by
  rintro v hv
  obtain ⟨w,e⟩ := (m.int hm).surjective ⟨v,hv⟩
  rw [← show (m.int hm w).val = v from congrArg Subtype.val e, h.int hm hm']
  exact Subtype.property _

omit [ExpTheory] in
lemma exists_hom (m : A.Mark q i) (m' : B.Mark q j)
    (hm : m.Integral) (hm' : m'.Integral)
    (hA : A.AbVar) (hB : B.AbVar) (P : Matrix j i ℤ)
    (h : P.map Int.cast * m.J = m'.J * P.map Int.cast) :
    ∃ f : A ⟶ B, m.Rep m' (f.d q) (P.map Int.cast) := by
  have e : (P.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) =
      P.map Int.cast := by ext; simp
  rw [← e] at h
  obtain ⟨l,hl⟩ := m.exists_f m' h
  obtain ⟨f,rfl⟩ := HomTheory.full hA hB l (hl.lattice hm hm')
  exact ⟨f,hl⟩

end Mark

lemma HomTheory.fullIso (hA : A.AbVar) (hB : B.AbVar)
    (l : A.Lie q ≃ₗ[ℂ] B.Lie q)
    (hl : ∀ v, l v ∈ B.lattice q ↔ v ∈ A.lattice q) :
    ∃ e : A ≅ B, e.hom.d q = l.toLinearMap := by
  obtain ⟨f,hf⟩ := HomTheory.full hA hB l.toLinearMap (fun v => (hl v).mpr)
  obtain ⟨g,hg⟩ := HomTheory.full hB hA l.symm.toLinearMap (fun v hv =>
    (hl _).mp (by simpa using hv))
  exact ⟨⟨f,g, hA.d_injective q (by simp [hf,hg]), hB.d_injective q (by simp [hf,hg])⟩, hf⟩

section
omit [HomTheory] [IsAlgClosed k]

lemma AbVar.hom_ext (hA : A.AbVar) {f g : A ⟶ B} (q : (Sp k).pt ℂ)
    (h : ∀ v ∈ A.lattice q, f.d q v = g.d q v) : f = g :=
  hA.d_injective q (LinearMap.ext_on (hA.span_lattice_complex q) (fun {x} => h x))

lemma AbVar.dZ_injective (hA : A.AbVar) (q : (Sp k).pt ℂ) :
    Function.Injective (fun f : A ⟶ B => f.dZ q) :=
  fun _ _ h => hA.hom_ext q (fun _ hv => by
    simpa only [dZ_val] using congrArg (Subtype.val : B.lattice q → _)
      (DFunLike.congr_fun h ⟨_,hv⟩))

def dZHom (G H : AGp S) (s : S.pt ℂ) :
    (G ⟶ H) →ₗ[ℤ] (G.lattice s →ₗ[ℤ] H.lattice s) where
  toFun f := f.dZ s
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (by simp)
  map_smul' _ _ := LinearMap.ext fun _ => Subtype.ext (by simp)

@[simp] lemma dZHom_apply {H : AGp S} (f : G ⟶ H) :
    dZHom G H s f = f.dZ s := rfl

lemma AbVar.finite_hom (hA : A.AbVar) (q : (Sp k).pt ℂ) (B : AGp (Sp k)) :
    Module.Finite ℤ (A ⟶ B) :=
  Module.Finite.of_injective (dZHom A B q) (hA.dZ_injective q)

lemma AbVar.free_hom (hA : A.AbVar) (q : (Sp k).pt ℂ) (B : AGp (Sp k)) :
    Module.Free ℤ (A ⟶ B) :=
  have := hA.finite_hom q B
  have := hA.torsionFree q B
  inferInstance

lemma AbVar.countable_hom (hA : A.AbVar) (q : (Sp k).pt ℂ) (B : AGp (Sp k)) :
    Countable (A ⟶ B) :=
  have := hA.finite_hom q B
  Finsupp.Countable.of_moduleFinite (R := ℤ)

end

namespace Cart
variable {K : Type} [Field K] {U V : AGp (Sp K)} {u : Sp K ⟶ Sp k}
  (a : Cart u U A) (b : Cart u V B) (p : (Sp K).pt ℂ)

include p

omit [HomTheory] [IsAlgClosed k] in
lemma liftMap_injective_of_complex : Function.Injective (a.liftMap b) := by
  intro f g h
  apply ExpTheory.pt_ext (u.pt p)
  intro x
  obtain ⟨y,rfl⟩ := (a.pt (s := p) rfl).surjective x
  rw [← (a.comm_liftMap b f).pt, h, (a.comm_liftMap b g).pt]

lemma liftMap_bijective (hA : A.AbVar) (hB : B.AbVar) :
    Function.Bijective (a.liftMap b) := by
  refine ⟨a.liftMap_injective_of_complex b p, fun f => ?_⟩
  let q := u.pt p
  have e : u.pt p = q := rfl
  let l := (b.d e).toLinearMap ∘ₗ f.d p ∘ₗ (a.d e).symm.toLinearMap
  have hl (v : A.Lie q) (hv : v ∈ A.lattice q) : l v ∈ B.lattice q :=
    (b.d_mem_lattice e _).mpr <|
      d_lattice f _ ((a.symm_d_mem_lattice e _).mpr hv)
  obtain ⟨g,hg⟩ := HomTheory.full hA hB l hl
  have : ConnectedSpace (U.pt p) :=
    have := hA.connected q
    (a.homeo e).symm.surjective.connectedSpace (a.homeo e).symm.continuous
  refine ⟨g,d_injective_of_connected p ?_⟩
  apply LinearMap.ext; intro v
  apply (b.d e).injective
  rw [d_liftMap, hg]
  change b.d e (f.d p ((a.d e).symm _)) = _
  rw [LinearEquiv.symm_apply_apply]

lemma liftEnd_bijective (hA : A.AbVar) : Function.Bijective a.liftEnd :=
  a.liftMap_bijective a p hA hA

end Cart

end OAI.NumberTheory.Transcendence.AGp
