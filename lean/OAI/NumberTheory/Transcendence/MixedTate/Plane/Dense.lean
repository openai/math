module

import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
public import OAI.NumberTheory.Transcendence.MixedTate.Plane.Eigen
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Analysis.Matrix.Normed

/-!
# Separating transvections on a product of planes

A closed group containing the conjugates of the common Hodge torus
contains SL2 independently on the factors.

Work in the common eigenframes, where there is a common diagonal torus.
Write V for the subspace of upper transvections. For v in V, start with
a conjugate projector H(σ) and take the projective-action coefficient
bσ+(dσ−aσ)v−cσv² from its translate by v. This vector belongs to V
by a diagonal limit at identity. Polarizing gives multipliers of V
which separate the indices. Hence V is the whole space.
-/

@[expose] public noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.Plane

open Groups

variable {ι : Type}

open Filter Topology

def U (z : ℂ) : GL2 where
  val := !![1,z; 0,1]
  inv := !![1,-z; 0,1]
  val_inv := by simp [one_fin_two]
  inv_val := by simp [one_fin_two]

lemma U_zero : U 0 = 1 := Units.ext (by simp [U, one_fin_two])

lemma U_add (x y : ℂ) : U (x + y) = U x * U y :=
  Units.ext (by simp [U, add_comm])

def D (t : ℂˣ) := diag (t,1)

lemma D_U (t : ℂˣ) (v : ℂ) : D t * U v * (D t)⁻¹ = U (t*v) :=
  Units.ext (by simp [D, diag, U])

section
variable {G : Subgroup (ι → GL2)}
variable (hd : ∀ t, (fun _ => D t) ∈ G)

def upper (hd : ∀ t, (fun _ => D t) ∈ G) : Submodule ℂ (ι → ℂ) where
  carrier := {v | (fun i => U (v i)) ∈ G}
  zero_mem' := by simp [U_zero]; exact G.one_mem
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, U_add]
    exact G.mul_mem hx hy
  smul_mem' c x hx := by
    rcases eq_or_ne c 0 with rfl|hc
    · simp [U_zero]; exact G.one_mem
    let t := Units.mk0 c hc
    change (fun i => U (t * x i)) ∈ G
    simp_rw [← D_U]
    exact G.mul_mem (G.mul_mem (hd t) hx) (G.inv_mem (hd t))

def HasSlope (G : Subgroup (ι → GL2)) (H : ι → M) : Prop :=
  ∀ z : ℂ, z ≠ -1 → ∃ g ∈ G, ∀ i, (g i).val = 1 + z • H i

theorem HasSlope.conj {H : ι → M} (h : HasSlope G H) {g : ι → GL2} (hg : g ∈ G) :
    HasSlope G (fun i => (g i).val * H i * ((g i)⁻¹).val) := by
  intro z hz
  obtain ⟨a,ha,e⟩ := h z hz
  refine ⟨_, G.mul_mem (G.mul_mem hg ha) (G.inv_mem hg), fun i => ?_⟩
  simp [e,mul_add,add_mul]

open scoped Matrix.Norms.Operator in
private lemma embed : IsInducing (fun g : ι → GL2 => fun i => (g i).val) :=
  IsInducing.piMap (f := fun _ => Units.val) fun _ => Units.isOpenEmbedding_val.isInducing

theorem HasSlope.mem_upper {H : ι → M} (h : HasSlope G H)
    (hg : IsClosed (SetLike.coe G)) :
    (fun i => H i 0 1) ∈ upper hd := by
  obtain ⟨s,hs,e⟩ := embed.isClosed_iff.mp hg
  have eq (g : ι → GL2) : (fun i => (g i).val) ∈ s ↔ g ∈ G :=
    Set.ext_iff.mp e g
  let f (z : ℂ) (i : ι) : M := !![1+z*H i 0 0, H i 0 1; z^2*H i 1 0, 1+z*H i 1 1]
  have cf : Continuous f := by
    refine continuous_pi fun i => continuous_matrix fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [f] <;> fun_prop
  refine (eq (fun i => U (H i 0 1))).mp ?_
  rw [show (fun i => (U (H i 0 1)).val) = f 0 by simp [U, f]]
  refine hs.mem_of_tendsto ((cf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (eventually_ne_nhds (show (0:ℂ) ≠ -1 by simp))] with z hz hz'
  obtain ⟨a,ha,ea⟩ := h z hz'
  change z ≠ 0 at hz
  let t := Units.mk0 z hz
  let g := (fun _ => D t)⁻¹ * a * (fun _ => D t)
  have hm : g ∈ G := G.mul_mem (G.mul_mem (G.inv_mem (hd t)) ha) (hd t)
  rw [show f z = (fun i => (g i).val) from ?_]
  · exact (eq g).mpr hm
  funext i
  unfold g
  rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_mul, ea]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp only [Matrix.mul_apply] <;>
    simp [D,diag,t,f] <;> field_simp

end

private lemma fill [Finite ι] (V : Submodule ℂ (ι → ℂ))
    (hb : ∀ i, ∃ v ∈ V, v i ≠ 0)
    (sep : ∀ i j, (∀ m : ι → ℂ, (∀ v ∈ V, m * v ∈ V) → m i = m j) → i = j) :
    V = ⊤ := by
  classical
  let := Fintype.ofFinite ι
  have aux (i : ι) (s : Finset ι) : i ∉ s →
      ∃ v ∈ V, v i ≠ 0 ∧ ∀ j ∈ s, v j = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using hb i
    | @insert j s _ ih =>
      rw [Finset.mem_insert, not_or]
      rintro ⟨hne,hnot⟩
      obtain ⟨v,hv,ne,z⟩ := ih hnot
      have hh := mt (sep i j) hne
      push Not at hh
      obtain ⟨m,p,q⟩ := hh
      refine ⟨_, V.sub_mem (p v hv) (V.smul_mem (m j) hv), ?_, ?_⟩
      · simpa [← sub_mul] using mul_ne_zero (sub_ne_zero.mpr q) ne
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · simp
        · simp [z k hk]
  refine top_unique fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem V (fun i _ => ?_)
  obtain ⟨v,hv,ne,z⟩ := aux i (Finset.univ.erase i) (by simp)
  convert V.smul_mem (x i / v i) hv using 1
  ext j
  by_cases e : j = i
  · simp [e, ne]
  · simp [e, z j (by simp [e])]

namespace Frame
variable {X : ι → HSys (Fin 2)} (F : Frame X)
variable {G : Subgroup (ι → GL2)}

theorem fill_upper [Finite ι] (h : Independent X)
    (hd : ∀ t, (fun _ => D t) ∈ G)
    (hs : ∀ σ, HasSlope G (F.H σ))
    (hg : IsClosed (SetLike.coe G)) : upper hd = ⊤ := by
  let V := upper hd
  have hb σ : F.b σ ∈ V := (hs σ).mem_upper hd hg
  apply fill V
  · intro i
    obtain ⟨σ,hσ⟩ := F.exists_b h i
    exact ⟨_, hb σ, hσ⟩
  have hp σ x (hx : x ∈ V) : F.w σ * x - F.c σ * x * x ∈ V := by
    change (fun i => U (x i)) ∈ G at hx
    convert V.sub_mem ((hs σ).conj hx |>.mem_upper hd hg) (hb σ) using 1
    ext i
    simp only [Pi.sub_apply, Matrix.mul_apply]
    simp [U,b,w,c]
    ring
  intro i j he
  apply F.separates h
  · refine fun σ => he _ (fun v hv => ?_)
    convert V.smul_mem ((2:ℂ)⁻¹) (V.sub_mem (hp σ v hv) (hp σ _ (V.neg_mem hv))) using 1
    ext
    simp
    ring
  · intro σ τ
    refine he (F.c σ * F.b τ) (fun v hv => ?_)
    convert V.smul_mem ((2:ℂ)⁻¹) (V.sub_mem (V.add_mem (hp σ v hv) (hp σ _ (hb τ)))
      (hp σ _ (V.add_mem hv (hb τ)))) using 1
    ext
    simp
    ring

def adapted (F : Frame X) (G : Subgroup (ι → GL2)) :=
  G.comap (MulAut.conj F.C).toMonoidHom

lemma spec_mem (hT : ∀ σ t, (fun i => twist σ ((X i).T t)) ∈ G)
    (t : HT) : (fun _ => diag t) ∈ F.adapted G := by
  change F.C * (fun _ => diag t) * F.C⁻¹ ∈ G
  convert hT (.refl _) (F.u t) using 1
  exact funext (fun i => (F.spec i t).symm)

lemma slope (hT : ∀ σ t, (fun i => twist σ ((X i).T t)) ∈ G)
    (σ : GalC) : HasSlope (F.adapted G) (F.H σ) := by
  intro z hz
  let t := Units.mk0 (σ.symm (z + 1)) ((map_ne_zero _).mpr (mt eq_neg_of_add_eq_zero_left hz))
  let g i := twist σ ((X i).T (F.u (t,1)))
  refine ⟨F.C⁻¹ * g * F.C, ?_, fun i => ?_⟩
  · change F.C * _ * F.C⁻¹ ∈ G
    rw [← mul_assoc F.C, mul_inv_cancel_left, mul_inv_cancel_right]
    exact hT ..
  have e : (g i).val = 1 + z • twist σ (F.pr i) := by
    change twist σ ((X i).T (F.u (t,1))).val = _
    rw [action, twist_add, twist_smul, twist_smul, twist_one]
    simp [t]
  simp [e, H, mul_add, add_mul]

lemma has_U [Finite ι] (h : Independent X)
    (hg : IsClosed (SetLike.coe G)) (hT : ∀ σ t, (fun i => twist σ ((X i).T t)) ∈ G)
    (v : ι → ℂ) : (fun i => U (v i)) ∈ F.adapted G := by
  have hc : IsClosed (SetLike.coe (F.adapted G)) :=
    hg.preimage (show Continuous (fun g => F.C * g * F.C⁻¹) by fun_prop)
  have hd t : (fun _ => D t) ∈ F.adapted G := F.spec_mem hT _
  change v ∈ upper hd
  rw [F.fill_upper h hd (F.slope hT) hc]
  trivial

lemma has_swap_U [Finite ι] (h : Independent X)
    (hg : IsClosed (SetLike.coe G)) (hT : ∀ σ t, (fun i => twist σ ((X i).T t)) ∈ G)
    (v : ι → ℂ) : (fun i => swap * U (v i) * swap⁻¹) ∈ F.adapted G := by
  let s : ι → GL2 := fun _ => swap
  have mem : F.C * s * (U ∘ v) * (F.C * s)⁻¹ ∈ G := F.opposite.has_U h hg hT v
  change F.C * (s * (U ∘ v) * s⁻¹) * F.C⁻¹ ∈ G
  simpa only [mul_assoc, _root_.mul_inv_rev] using mem

end Frame

def special (ι : Type) : Subgroup (ι → GL2) :=
  Subgroup.pi Set.univ fun _ => SpecialLinearGroup.toGL.range

lemma mem_special {g : ι → GL2} :
    g ∈ special ι ↔ ∀ i, (g i).val.det = 1 := by
  simp only [special, Subgroup.mem_pi, Set.mem_univ, true_implies]
  refine forall_congr' fun i => ⟨?_, fun h => ⟨⟨(g i).val, h⟩, Units.ext rfl⟩⟩
  rintro ⟨a,e⟩
  rw [← e]
  exact a.prop

private lemma special_le [Finite ι] {G : Subgroup (ι → GL2)}
    (hu : ∀ v : ι → ℂ, (fun i => U (v i)) ∈ G)
    (hl : ∀ v : ι → ℂ, (fun i => swap * U (v i) * swap⁻¹) ∈ G) :
    special ι ≤ G := by
  classical
  apply Subgroup.pi_le_iff.mpr
  rintro i _ ⟨_, ⟨a,rfl⟩, rfl⟩
  induction a using SL2.transvection_induction
  case hmul A B h k => rw [map_mul, map_mul]; exact G.mul_mem h k
  case htransvec r s h c =>
    change Pi.mulSingle i (SpecialLinearGroup.toGL _) ∈ G
    fin_cases r <;> fin_cases s <;> try exact (h rfl).elim
    · convert hu (Pi.single i c) using 1
      funext j
      by_cases e : j = i
      · rw [e, Pi.mulSingle_eq_same, Pi.single_eq_same]
        apply Units.ext
        change (SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 from h) c).val = _
        ext a b
        fin_cases a <;> fin_cases b <;> simp [SpecialLinearGroup.transvection_coe,U]
      · simp [e,U_zero]
    · convert hl (Pi.single i c) using 1
      funext j
      by_cases e : j = i
      · rw [e, Pi.mulSingle_eq_same, Pi.single_eq_same]
        apply Units.ext
        change (SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 from h) c).val = _
        rw [show swap⁻¹ = swap from Units.ext rfl]
        simp [SpecialLinearGroup.transvection_coe,U,swap]
        ext a b
        fin_cases a <;> fin_cases b <;> simp
      · simp [e,U_zero]

theorem Independent.special_le [Finite ι] {X : ι → HSys (Fin 2)} (h : Independent X)
    {G : Subgroup (ι → GL2)}
    (hg : IsClosed (SetLike.coe G))
    (hT : ∀ σ t, (fun i => twist σ ((X i).T t)) ∈ G) :
    special ι ≤ G := by
  obtain ⟨F⟩ := h.frame
  have incl := Plane.special_le (F.has_U h hg hT) (F.has_swap_U h hg hT)
  intro g hm
  have hv : F.C⁻¹ * g * F.C ∈ special ι := by
    refine mem_special.mpr (fun i => ?_)
    rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_mul,
      det_mul, det_mul, mem_special.mp hm i, mul_one, ← det_mul, Units.inv_mul, det_one]
  have he : F.C * (F.C⁻¹ * g * F.C) * F.C⁻¹ ∈ G := incl hv
  simpa [mul_assoc] using he

end OAI.NumberTheory.Transcendence.MixedTate.Plane
