module

public import OAI.NumberTheory.Transcendence.Arith.Scale.Light
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import OAI.NumberTheory.Transcendence.Deep.PBC.AIC
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# The sequence field quotient

Existence of scales. Both the full sequence field and
the variant of the small parameter field allowing varying number fields
are algebraically closed, by analogous arguments bounding roots.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open Deep Polynomial

private lemma aic_of_spec {ι R K : Type*} [CommRing R] [Field K] [IsAlgClosed K]
    (f : ι → R →+* K) (hext : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (hlift : ∀ (p : Polynomial R), p.Monic → ∀ x : ι → K,
      (∀ i, (p.map (f i)).IsRoot (x i)) → ∃ a, ∀ i, f i a = x i) :
    IsAIC R := by
  intro p hp hd
  choose x hx using fun i ↦ (IsAIC.iff_isAlgClosed K).mpr inferInstance _
    (hp.map (f i)) ((hp.natDegree_map _).trans_ne hd)
  obtain ⟨a, ha⟩ := hlift p hp x hx
  exact ⟨a, hext _ _ (fun i ↦ by rw [map_zero, ← eval_map_apply, ha]; exact hx i)⟩

namespace ExpScale

variable {ι : Type*} (s : ExpScale ι)

private lemma portableAIC : IsAIC s.portableAlg :=
  aic_of_spec (fun i ↦ (s.portableSpec i).toRingHom)
    (fun _ _ h ↦ s.portableSpec_ext h)
    (fun _ hp x hx ↦ ⟨⟨x, s.portable_root hp hx⟩, fun _ ↦ rfl⟩)

end ExpScale

public instance (σ : Arith.Scale) : IsAlgClosed σ.S' :=
  (IsAIC.iff_isAlgClosed _).mp
    (σ.s.portableAIC.of_surjective σ.portableResidue.toRingHom σ.portable_surjective)

namespace ExpScale

variable {ι : Type*} (s : ExpScale ι)

public lemma mild_root {p : Polynomial s.mildRing} (hp : p.Monic) {x : ι → ℂ}
    (h : ∀ i, (p.map (s.mildSpec i).toRingHom).IsRoot (x i)) :
    s.Mild x := by
  have := p.finite_range_coeff.to_subtype
  let := Fintype.ofFinite (Set.range p.coeff)
  let c (i) (a : Set.range p.coeff) := s.mildSpec i a
  have hc : s.Mild c := mild_pi.mpr fun _ ↦ s.mildSpec_mild _
  refine hc.mono (.of_bound 2 (.of_forall fun i ↦ ?_))
  refine Arith.norm_root_le (hp.map _ |>.ne_zero) (h i) (fun j ↦ ?_)
  rw [coeff_map, (hp.map _).leadingCoeff, norm_one, mul_one]
  exact norm_le_pi_norm (c i) ⟨_, Set.mem_range_self j⟩

private lemma mildAIC : IsAIC s.mildRing :=
  aic_of_spec (fun i ↦ (s.mildSpec i).toRingHom) (fun _ _ h ↦ s.mildSpec_ext h)
    (fun _ hp x hx ↦ ⟨⟨x, s.mild_root hp hx⟩, fun _ ↦ rfl⟩)

private def tinyIdeal : Ideal s.mildRing where
  carrier := {x | s.Tiny x.val}
  zero_mem' := s.tiny_zero
  add_mem' := Tiny.add
  smul_mem' x _ hy := (s.mildSpec_mild x).mul_tiny hy

private lemma tinyIdeal_maximal : s.tinyIdeal.IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨mt (s.tiny_const (1 : ℂ)).mp one_ne_zero, ?_⟩
  intro J x h hx hx'
  obtain ⟨hne, hmi⟩ := s.not_tiny_iff_inv.mp (show ¬s.Tiny x.val from hx)
  let y : s.mildRing := ⟨_, hmi⟩
  have hxy : 1 - y * x ∈ s.tinyIdeal :=
    s.tiny_zero.congr' (hne.mono fun i hi ↦ by
      change 0 = 1 - (x.val i)⁻¹ * x.val i
      simp [hi])
  exact (J.sub_mem_iff_left (J.mul_mem_left _ hx')).mp (h hxy)

open Cardinal

private lemma trdeg {K : Type} [Field K] [IsAlgClosed K] [Algebra qbar K]
    (hc : #K = 𝔠) : Algebra.trdeg qbar K = 𝔠 := by
  have hq : #↥qbar ≤ ℵ₀ := by
    simpa only [Cardinal.mkRat, max_self] using Algebra.IsAlgebraic.cardinalMk_le_max ℚ qbar
  obtain ⟨_, h⟩ := exists_isTranscendenceBasis qbar K
  rw [← h.cardinalMk_eq_trdeg,
    ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ h hq
      (hc.symm ▸ aleph0_lt_continuum), hc]

private lemma exists_residue (s : ExpScale ℕ) :
    ∃ f : s.mildRing →ₐ[qbar] ℂ, Function.Surjective f ∧
      ∀ x, f x = 0 ↔ s.Tiny x.val := by
  have := s.tinyIdeal_maximal
  let K := ↥s.mildRing ⧸ s.tinyIdeal
  let : Field K := Ideal.Quotient.field _
  let q : s.mildRing →ₐ[qbar] K := Ideal.Quotient.mkₐ _ _
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective _ _
  have : IsAlgClosed K :=
    (IsAIC.iff_isAlgClosed _).mp (s.mildAIC.of_surjective q.toRingHom hq)
  have hc : #K = 𝔠 := by
    apply le_antisymm
    · calc
        _ ≤ #↥s.mildRing := mk_le_of_surjective hq
        _ ≤ #(ℕ → ℂ) := mk_le_of_injective Subtype.val_injective
        _ = 𝔠 := by rw [mk_arrow, lift_id, lift_id, mk_complex, mk_nat, continuum_power_aleph0]
    · rw [← mk_complex]
      exact mk_le_of_injective (q.comp s.mildConst).injective
  obtain ⟨e⟩ : Nonempty (K ≃ₐ[qbar] ℂ) :=
    Fields.equiv_trdeg (by rw [trdeg hc, trdeg mk_complex])
  exact ⟨e.toAlgHom.comp q, e.surjective.comp hq,
    fun x ↦ (show e (q x) = 0 ↔ _ from map_eq_zero e).trans Ideal.Quotient.eq_zero_iff_mem⟩

private def conjMild : s.mildRing →+* s.mildRing where
  toFun x := ⟨_, (s.mildSpec_mild x).star⟩
  map_zero' := s.mildSpec_ext (fun _ ↦ star_zero _)
  map_one' := s.mildSpec_ext (fun _ ↦ star_one _)
  map_add' x y := s.mildSpec_ext (fun i ↦ star_add (s.mildSpec i x) (s.mildSpec i y))
  map_mul' x y := s.mildSpec_ext (fun i ↦ star_mul' (s.mildSpec i x) (s.mildSpec i y))

private lemma conjResidue (f : s.mildRing →+* ℂ) (hf : Function.Surjective f)
    (h : ∀ x, f x = 0 ↔ s.Tiny x.val) :
    ∃ g : ℂ ≃+* ℂ, ∀ x, g (f x) = f (s.conjMild x) := by
  have hk : RingHom.ker f ≤ RingHom.ker (f.comp s.conjMild) := by
    intro x hx
    exact RingHom.mem_ker.mpr ((h (s.conjMild x)).mpr ((h x).mp hx).star)
  let g := f.liftOfSurjective hf ⟨_, hk⟩
  have hg (x) : g (f x) = f (s.conjMild x) :=
    f.liftOfSurjective_comp_apply hf ⟨_, hk⟩ _
  have hb : Function.Involutive g := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    rw [hg, hg]
    exact congrArg f (s.mildSpec_ext (fun i ↦ star_star (s.mildSpec i x)))
  exact ⟨RingEquiv.ofBijective g hb.bijective, hg⟩

private lemma imageField (f : s.mildRing →ₐ[qbar] ℂ) (p : (ι → ℂ) → Prop)
    (c : ∀ a : qbar, p (fun _ ↦ a))
    (add : ∀ {x y}, p x → p y → p (fun i ↦ x i + y i))
    (mul : ∀ {x y}, p x → p y → p (fun i ↦ x i * y i))
    (inv : ∀ {x}, p x → p (fun i ↦ (x i)⁻¹))
    (mild : ∀ {x}, p x → s.Mild x) :
    ∃ K : IntermediateField qbar ℂ, ∀ a, a ∈ K ↔ ∃ x : s.mildRing, p x ∧ f x = a := by
  exact ⟨{
    carrier := {a | ∃ x : s.mildRing, p x ∧ f x = a}
    algebraMap_mem' a := ⟨algebraMap _ _ a, c a, f.commutes a⟩
    add_mem' := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x+y, add hx hy, map_add f x y⟩
    mul_mem' := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x*y, mul hx hy, map_mul f x y⟩
    inv_mem' := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨_, mild (inv hx)⟩, inv hx, mild_map_inv (fun _ ↦ rfl) f.toRingHom⟩
    }, fun _ ↦ Iff.rfl⟩

end ExpScale

namespace Arith
open Filter ExpScale

public theorem scaleExistence : ScaleExistence := by
  classical
  intro h hpos ht u hu
  let t := ht.mono_left hu
  let s := natScale u t
  obtain ⟨f, hf, hf0⟩ := s.exists_residue
  obtain ⟨g, hg⟩ := s.conjResidue f.toRingHom hf hf0
  obtain ⟨S, hS⟩ := s.imageField f s.Moored s.moored_const
    Moored.add Moored.mul Moored.inv (fun hx ↦ hx.floating.mild)
  obtain ⟨S', hS'⟩ := s.imageField f s.Floating (fun a ↦ (s.moored_const a).floating)
    Floating.add Floating.mul Floating.inv Floating.mild

  let val (x : ℕ → ℂ) := if hx : s.Mild x then f ⟨x, hx⟩ else 0
  have e (x : s.mildRing) : val x.val = f x := dite_eq_left x.2
  have hm (x : s.mildRing) : ScaleModerate h u x := (mild_natScale u t).mp x.2
  have lift {x} (hx : ScaleModerate h u x) : ∃ y : s.mildRing, y.val = x :=
    ⟨⟨x, (mild_natScale u t).mpr hx⟩, rfl⟩

  have transfer (p q : (ℕ → ℂ) → Prop) (hp : ∀ x, p x ↔ q x) (a) :
      (∃ x : s.mildRing, p x ∧ f x = a) ↔
        ∃ x, q x ∧ ScaleModerate h u x ∧ val x = a := by
    refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨_, (hp _).mp hx, hm x, (e x).trans h⟩, ?_⟩
    rintro ⟨x, hx, hm, h⟩
    obtain ⟨x, rfl⟩ := lift hm
    exact ⟨x, (hp _).mpr hx, (e x).symm.trans h⟩
  exact ⟨{
    h := h, pos := hpos, tends := ht, ultra := u, ultra_free := hu
    valSeq := val
    valSeq_add hx hy := by
      obtain ⟨x, rfl⟩ := lift hx
      obtain ⟨y, rfl⟩ := lift hy
      rw [e, e]
      exact (e (x + y)).trans (map_add f x y)
    valSeq_mul hx hy := by
      obtain ⟨x, rfl⟩ := lift hx
      obtain ⟨y, rfl⟩ := lift hy
      rw [e, e]
      exact (e (x * y)).trans (map_mul f x y)
    valSeq_surj a := by
      obtain ⟨x, rfl⟩ := hf a
      exact ⟨_, hm x, e x⟩
    valSeq_eq_zero hx := by
      obtain ⟨x, rfl⟩ := lift hx
      rw [e, hf0]
      exact tiny_natScale u t
    ι := f.comp s.mildConst
    valSeq_const a := e (s.mildConst a)
    conj := g
    conj_spec hx := by
      obtain ⟨x, rfl⟩ := lift hx
      rw [e]
      exact (hg x).trans (e (s.conjMild x)).symm
    S := S
    S' := S'
    S_spec a := (hS a).trans (transfer s.Moored (ScaleLight h u)
      (fun _ ↦ moored_natScale u t) a)
    S'_spec a := (hS' a).trans (transfer s.Floating (ScaleLight' h u)
      (fun _ ↦ floating_natScale u t) a)
    }, rfl, rfl⟩

public theorem assemblyStepScaleExistence : ScaleExistence := scaleExistence

public instance : Nonempty Scale :=
  (scaleExistence Nat.succ Nat.succ_pos (tendsto_atTop_mono Nat.le_succ tendsto_id)
    _ (Ultrafilter.of_le _)).nonempty

end Arith
end OAI.NumberTheory.Transcendence
