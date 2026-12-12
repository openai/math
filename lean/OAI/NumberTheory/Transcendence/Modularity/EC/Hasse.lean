module

public import OAI.NumberTheory.Transcendence.Modularity.EC.WeilTheory
public import OAI.NumberTheory.Transcendence.Modularity.EC.KernelTheory
public import Mathlib.LinearAlgebra.Trace
import Mathlib.FieldTheory.Finite.Basic

/-!
Trace and norm; application to Frobenius on elliptic curves over
prime fields.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open AlgebraicGeometry

namespace Hom

noncomputable def tr {R : Type} [CommRing R] {E : EC R} (f : E.End) : ℤ :=
  f.degree + 1 - (1 - f).degree

variable {k : Type} [Field k] [IsAlgClosed k] {E : EC k}
variable {ℓ : ℕ} [Fact ℓ.Prime] [WeilTheory]

omit [WeilTheory] in
private lemma mat {K : Type*} [CommRing K] (a b : K) (M : Matrix (Fin 2) (Fin 2) K) :
    (a • (1 : Matrix (Fin 2) (Fin 2) K) - b • M).det = a^2 - a*b*M.trace + b^2*M.det := by
  simp [Matrix.det_fin_two,Matrix.trace_fin_two]
  ring

private lemma deg_aux (f : E.End) (h : (ℓ : k) ≠ 0) (a b : ℤ) :
    ((a • (1 : E.End) - b • f).degree : ℤ_[ℓ]) =
      (a : ℤ_[ℓ])^2 - a*b*LinearMap.trace ℤ_[ℓ] _ (f.tate ℓ) + (b : ℤ_[ℓ])^2 * f.degree := by
  obtain ⟨c⟩ := E.tate_basis h
  rw [← det_tate _ h,tate_sub,tate_zsmul,tate_one,tate_zsmul,← LinearMap.det_toMatrix c,
    _root_.map_sub, _root_.map_zsmul, _root_.map_zsmul, LinearMap.toMatrix_one,
    ← Int.cast_smul_eq_zsmul (R := ℤ_[ℓ]), ← Int.cast_smul_eq_zsmul (R := ℤ_[ℓ]) b,
    mat,LinearMap.det_toMatrix,det_tate _ h, LinearMap.trace_eq_matrix_trace _ c]

lemma trace_tate (f : E.End) (h : (ℓ : k) ≠ 0) :
    LinearMap.trace ℤ_[ℓ] _ (f.tate ℓ) = f.tr := by
  have hh := deg_aux f h 1 1
  unfold tr
  push_cast
  rw [one_smul,one_smul,Int.cast_one] at hh
  rw [hh]; ring

lemma degree_formula (f : E.End) (a b : ℤ) :
    ((a • (1 : E.End) - b • f).degree : ℤ) =
      a^2 - a*b*f.tr + b^2 * f.degree := by
  have hp : ∃ p : ℕ, p.Prime ∧ (p : k) ≠ 0 := by
    by_cases h : (2 : k) = 0
    · exact ⟨3, Nat.prime_three, by norm_num; rw [show (3 : k) = 2 + 1 by ring,h]; simp⟩
    · exact ⟨2,Nat.prime_two, by simpa⟩
  obtain ⟨p,hp,h⟩ := hp
  have : Fact p.Prime := ⟨hp⟩
  apply Int.cast_injective (α := ℤ_[p])
  push_cast
  rw [deg_aux f h, trace_tate f h]

lemma tr_bound (f : E.End) : f.tr^2 ≤ 4 * f.degree := by
  have h := degree_formula f f.tr 2
  linarith [Int.natCast_nonneg (f.tr • (1 : E.End) - (2 : ℤ) • f).degree]

end Hom

variable {k K : Type} [Field k] [Field K]

lemma Pt.from_fixed (E : EC k) (i : k →+* K)
    (g : K →+* K) (hg : ∀ z, g z = z → z ∈ Set.range i)
    (P : (E.map i).Pt) (h : P.val.map g = P.val) :
    ∃ P' : E.Pt, P'.map i = P := by
  obtain rfl|hp := eq_or_ne P 0
  · exact ⟨0,by simp⟩
  have ha := isAff_iff.mpr hp
  obtain ⟨x,hx⟩ := hg _ (by rw [← ha.x_map]; unfold Pt.x; rw [val_map,h])
  obtain ⟨y,hy⟩ := hg _ (by rw [← ha.y_map]; unfold Pt.y; rw [val_map,h])
  have he := (E.toAffine.map_equation i.injective x y).mp (by rw [hx,hy]; exact ha.eqn)
  refine ⟨E.aff x y he, ?_⟩
  have he' := E.isAff_aff x y he
  exact (rep_aff.mpr
    ⟨he'.map i, by rw [he'.x_map,x_aff,hx], by rw [he'.y_map,y_aff,hy]⟩).unique ha.rep

variable (q : ℕ) [Fact q.Prime]

private lemma chr (h : Nat.card k = q) : CharP k q :=
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← h, ← nsmul_one]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _))

variable [KernelTheory] [IsAlgClosed K]

lemma exists_frob (E : EC k) (hc : Nat.card k = q)
    (i : k →+* K) (g : K →+* K) (hg : ∀ x, g x = x ^ q) :
    ∃ f : (E.map i).End, f.degree = q ∧
      (1 - f).degree = Nat.card E.Pt ∧
      ∀ P, (f.pt P).val = P.val.map g := by
  have := chr q hc
  have := charP_of_injective_ringHom i.injective q
  have hgi : g.comp i = i := by
    have := Nat.finite_of_card_ne_zero (hc.symm ▸ NeZero.ne q)
    let := Fintype.ofFinite k
    ext x
    rw [RingHom.comp_apply,hg, ← map_pow, ← hc,Nat.card_eq_fintype_card,FiniteField.pow_card]
  obtain ⟨f,hd,hf⟩ : ∃ f : (E.map i).End, f.degree = q ∧ ∀ P, (f.pt P).val = P.val.map g := by
    have hF : (E.map i).map g = E.map i := by rw [map_map,hgi]
    suffices ∀ F, (E.map i).map g = F → ∃ f : (E.map i).Hom F,
        f.degree = q ∧ ∀ P, (f.pt P).val = P.val.map g from this _ hF
    rintro _ rfl
    rw [show g = frobenius K q from RingHom.ext hg]
    obtain ⟨f,hd,hf⟩ := (KernelTheory.charLaw K q).frob (E.map i)
    exact ⟨f,hd,fun P => by rw [hf]; rfl⟩
  refine ⟨f,hd,?_,hf⟩
  have ht : f.tangent = 0 := by
    by_contra ht'
    have := f.etale_iff.mpr (isUnit_iff_ne_zero.mpr ht')
    have inj : Function.Injective f.pt :=
      fun P Q he => Pt.map_injective g.injective (Pt.ext (by rw [Pt.val_map,Pt.val_map,← hf,← hf,he]))
    have : Subsingleton f.pt.ker :=
      ⟨fun P Q => Subtype.ext (inj (Eq.trans P.2 (Eq.symm Q.2)))⟩
    exact (Fact.out : q.Prime).ne_one (by rw [← hd,f.degree_eq_card_ker,Nat.card_unique])
  have := (1-f).etale_iff.mpr (by simp [ht])
  rw [Hom.degree_eq_card_ker]
  have mem (P : (E.map i).Pt) :
      P ∈ (1-f).pt.ker ↔ P.val.map g = P.val := by
    rw [AddMonoidHom.mem_ker,Hom.sub_pt,Hom.one_pt,sub_eq_zero,← hf]
    exact (eq_comm.trans (Pt.ext_iff))
  let j (P : E.Pt) : (1-f).pt.ker :=
    ⟨P.map i,(mem _).mpr (by rw [Pt.val_map,Scheme.pt.map_map,hgi])⟩
  refine (Nat.card_congr (Equiv.ofBijective j ⟨fun _ _ e =>
    Pt.map_injective i.injective (congrArg Subtype.val e),?_⟩)).symm
  intro x
  obtain ⟨P,hP⟩ := Pt.from_fixed E i g (fun z hz =>
    (bot_le (a := i.fieldRange)) ((Subfield.mem_bot_iff_pow_eq_self _ q).mpr
      ((hg z).symm.trans hz))) x ((mem _).mp x.2)
  exact ⟨P,Subtype.ext hP⟩

variable [WeilTheory]

lemma hasse_bound (E : EC k) (hc : Nat.card k = q) :
    ((q : ℤ) + 1 - Nat.card E.Pt)^2 ≤ 4 * q := by
  let j := algebraMap k (AlgebraicClosure k)
  have := chr q hc
  obtain ⟨f,hd,hc,-⟩ := exists_frob q E hc j (frobenius _ q) (fun _ => rfl)
  have hh := f.tr_bound
  rwa [Hom.tr,hd,hc] at hh

lemma trace_det_frob (E : EC k) (hc : Nat.card k = q) (i : k →+* K)
    (ℓ : ℕ) [Fact ℓ.Prime] (hn : q ≠ ℓ)
    (g : K →+* K) (hg : ∀ x, g x = x ^ q) (h : (E.map i).map g = E.map i) :
    let A := (E.map i).mapToTate ℓ g h
    LinearMap.trace ℤ_[ℓ] _ A = (q : ℤ_[ℓ]) + 1 - Nat.card E.Pt ∧
      LinearMap.det A = q := by
  have := chr q hc
  have := charP_of_injective_ringHom i.injective q
  obtain ⟨f,hd,hc,hf⟩ := exists_frob q E hc i g hg
  have hl : (ℓ : K) ≠ 0 :=
    (CharP.cast_eq_zero_iff K q _).not.mpr
      (((Fact.out : ℓ.Prime).dvd_iff_eq (Fact.out : q.Prime).ne_one).not.mpr hn.symm)
  have he : f.tate ℓ = (E.map i).mapToTate ℓ g h :=
    LinearMap.ext fun _ => TateModule.ext fun _ => Pt.ext (hf _)
  dsimp only
  rw [← he,f.trace_tate hl,f.det_tate hl,Hom.tr,hd,hc]
  simp

end OAI.NumberTheory.Transcendence.Modularity.EC
