module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Inputs
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Lyndon
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import OAI.NumberTheory.Transcendence.Shared.Exchange

/-!
# From generation and independence to completeness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS

open Curves

open MvPolynomial Hoffman

/-! ## Moving kernels to variables -/

variable {K : Type} [Field K] [Algebra K ℂ]

lemma presentation_of_kernel {z : H0 K →ₐ[K] ℂ} (hz : Evaluates z) (S : Set (H0 K))
    (hk : RingHom.ker z = Ideal.span S) :
    RingHom.ker (aeval (R := K) value) = Ideal.span (polyRels S) := by
  let v := aeval (R := K) value
  let P := MvPolynomial Index K
  let J := Ideal.span (polyRels S)
  let ψ := aeval (R := K) (Z K)
  let e : H0 K →ₗ[K] P := extend X
  have ev : z.comp ψ = v := by ext i; simp [ψ, hz i, v]
  have ei (i) : e (Z K i) = X i := extend_Z ..
  have ea (x) : ψ (e x) = x :=
    DFunLike.congr_fun (show ψ.toLinearMap.comp e = LinearMap.id from
      Z_ext (by intro i; simp [ei, ψ])) x
  let q := Ideal.Quotient.mkₐ K J
  let f := q.toLinearMap.comp e
  have q_zero {a} (ha : a ∈ polyRels S) : q a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ha)
  have fi (i) : f (Z K i) = q (X i) := congrArg q (ei i)
  let g := AlgHom.ofLinearMap f
    (by rw [← Z_unitIndex, fi, ← map_one q, ← sub_eq_zero, ← map_sub]
        exact q_zero (.inl (.inl rfl))) (by
      intro x y
      refine DFunLike.congr_fun (show f.comp (LinearMap.mulRight K y)
        = (LinearMap.mulRight K (f y)).comp f from Z_ext ?_) x
      intro i
      refine DFunLike.congr_fun (show f.comp (LinearMap.mulLeft K (Z K i))
        = (LinearMap.mulLeft K (f (Z K i))).comp f from Z_ext ?_) y
      intro j
      change q (e (Z K i * Z K j)) = f (Z K i) * f (Z K j)
      symm
      rw [fi, fi, ← map_mul, ← sub_eq_zero, ← map_sub]
      exact q_zero (.inl (.inr ⟨i,j,rfl⟩)))
  have gps : g.comp ψ = q := by
    ext i
    simp only [ψ, AlgHom.comp_apply, aeval_X]
    exact fi i
  rw [show aeval (R := K) value = _ from ev.symm]
  apply le_antisymm
  · have hk' : RingHom.ker z ≤ RingHom.ker g := by
      rw [hk, Ideal.span_le]
      exact fun a h => RingHom.mem_ker.mpr (q_zero (.inr ⟨_, h, rfl⟩))
    intro a h
    suffices q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mp this
    rw [← gps, AlgHom.comp_apply]
    exact RingHom.mem_ker.mp (hk' (RingHom.mem_ker.mpr (RingHom.mem_ker.mp h)))
  · rw [Ideal.span_le]
    intro a h
    apply RingHom.mem_ker.mpr
    rw [AlgHom.comp_apply]
    rcases h with ((h|⟨u,v,rfl⟩)|⟨x,hx,rfl⟩)
    · obtain rfl := Set.mem_singleton_iff.mp h
      simp [ψ]
    · rw [map_sub, map_mul, ea]
      simp [ψ]
    · rw [ea]
      exact RingHom.mem_ker.mp ((hk ▸ Ideal.subset_span hx) : x ∈ RingHom.ker z)

/-! ## From generation to completeness -/

lemma value_two (h : MZVSeries) : value twoIndex = (Real.pi : ℂ)^2 / 6 := by
  change (mzv [2] : ℂ) = _
  rw [h.2.2 _ le_rfl, Nat.cast_ofNat, riemannZeta_two]

abbrev G (s : Option K) := {g : Option (ℕ ⊕ Multi) // g = none → s = none}

variable {s : Option K}

def test (g : G s) : H0 K := Z K (coded (generatorLy g.val).val)

omit [Algebra K ℂ] in
lemma generate_step (gen : Generation) [CharZero K]
    {reg : H1 K →ₐ[K] H0 K} (hr : IsReg reg)
    (n) (B : Subalgebra K (H0 K))
    (hb : rels reg s ⊆ B)
    (ht : ∀ g : G s, generatorsWeight g.val ≤ n → test g ∈ B) :
    ∀ i : Index, (spell i.val).length ≤ n → Z K i ∈ B := by
  apply gen _ reg hr n B (fun u v => hb (.inl ⟨u,v,rfl⟩))
  intro w hw hn
  obtain ⟨g, hg⟩ := generatorLy_bijective.2 ⟨w,hw⟩
  obtain rfl : (generatorLy g).val = w := congrArg Subtype.val hg
  rw [weight_generatorLy] at hn
  by_cases h : g = none → s = none
  · exact ht ⟨g,h⟩ hn
  push Not at h
  obtain ⟨rfl, hs⟩ := h
  obtain ⟨c,rfl⟩ := Option.ne_none_iff_exists'.mp hs
  change Z K twoIndex ∈ B
  rw [← sub_add_cancel (Z K twoIndex) (c • (1 : H0 K))]
  exact B.add_mem (hb (.inr ⟨_,rfl,rfl⟩)) (B.smul_mem B.one_mem c)

private lemma old_in (h : MZVSeries) (F : IntermediateField K ℂ)
    (g : Option (ℕ ⊕ Multi)) (hv : ∀ i : Index, (spell i.val).length = generatorsWeight g →
      value i ∈ F) : generators g ∈ F := by
  have hsup {w : List ℕ} (hw : Hoffman.Admissible w) (hlen : w.sum = generatorsWeight g) :
      (mzv w : ℂ) ∈ F := by
    obtain ⟨i,rfl⟩ := exists_Index hw
    rw [sum_index] at hlen
    exact hv i hlen
  rcases g with _ | (k | w)
  · have ht := hv twoIndex rfl
    rw [value_two h] at ht
    simpa [generators] using F.mul_mem ht (show (6 : ℂ) ∈ F from ofNat_mem _ _)
  · have hn : 2 ≤ 2*k+3 := by omega
    have hd : Hoffman.Admissible [2*k+3] := by simp [Hoffman.Admissible]
    have hz := hsup hd (by simp [generatorsWeight])
    rw [h.2.2 _ hn] at hz
    simpa [generators, genS] using hz
  · exact hsup (admissible_digits w.val) rfl

lemma test_indep [CharZero K] (gen : Generation) (mz : MZVSeries)
    (hai : AlgebraicIndependent K (fun g : G s => generators g.val))
    {r : H1 K →ₐ[K] H0 K} (hr : IsReg r)
    {z : H0 K →ₐ[K] ℂ} (hz : Evaluates z)
    (zero : rels r s ⊆ RingHom.ker z) :
    AlgebraicIndependent K (fun g : G s => z (test g)) := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  obtain ⟨n,hn⟩ := (ht.image fun g => generatorsWeight g.val).bddAbove
  let T := {g : G s // generatorsWeight g.val ≤ n}
  suffices h : AlgebraicIndependent K (fun g : T => z (test g.val)) from
    h.comp (fun i : t => ⟨i.val, hn ⟨_,i.prop,rfl⟩⟩)
      (fun _ _ e => Subtype.ext (congrArg (fun g : T => g.val) e))
  let W := {w | weight w ≤ n}
  have : Finite W := Set.finite_coe_iff.mpr (weight_le_finite n)
  have : Finite T := Finite.of_injective
    (fun g => (⟨(generatorLy g.val.val).val, (weight_generatorLy _).trans_le g.prop⟩ : W))
    (fun _ _ e => Subtype.ext (Subtype.ext
      (generatorLy_bijective.1 (Subtype.ext (congrArg (fun w : W => w.val) e)))))
  apply exchange_ai (hai.comp (fun g : T => g.val) Subtype.val_injective)
  let F := IntermediateField.adjoin K (Set.range fun g : T => z (test g.val))
  intro g
  suffices hm : generators g.val.val ∈ F from
    isAlgebraic_algebraMap (A := ℂ) (⟨_,hm⟩ : F)
  refine old_in mz F _ (fun i hi => ?_)
  rw [← hz]
  refine generate_step (s := s) gen hr n (F.toSubalgebra.comap z) ?_ ?_
    i (hi.trans_le g.prop)
  · intro x hx
    change z x ∈ F
    rw [RingHom.mem_ker.mp (zero hx)]
    exact F.zero_mem
  · exact fun p hp => IntermediateField.subset_adjoin _ _ ⟨⟨p,hp⟩, rfl⟩

theorem completeness [CharZero K] (sound : Sound) (gen : Generation) (mz : MZVSeries)
    (hai : AlgebraicIndependent K (fun g : G s => generators g.val))
    (hs : ∀ c, s = some c → algebraMap K ℂ c = (Real.pi : ℂ)^2 / 6) :
    Complete s := by
  have h := sound K
  suffices ker : ∀ reg : H1 K →ₐ[K] H0 K, IsReg reg →
      ∀ z : H0 K →ₐ[K] ℂ, Evaluates z →
        RingHom.ker z = Ideal.span (rels reg s) by
    refine ⟨h.polynomiality, h.regularization, h.evaluation, ker, fun r hr => ?_⟩
    obtain ⟨z, hz⟩ := h.evaluation.exists
    exact presentation_of_kernel hz _ (ker _ hr _ hz)
  intro r hr z hz
  have zero : rels r s ⊆ RingHom.ker z := by
    rintro x hx
    apply RingHom.mem_ker.mpr
    rcases hx with (⟨u,v,rfl⟩|⟨c,hc,rfl⟩)
    · exact h.eds _ hr _ hz _ _
    · rw [map_sub, hz, map_smul, map_one, value_two mz, Algebra.smul_def, hs _ hc, mul_one, sub_self]
  let I := Ideal.span (rels r s)
  have hk : I ≤ RingHom.ker z := Ideal.span_le.mpr zero
  refine le_antisymm ?_ hk
  let q := Ideal.Quotient.mkₐ K I
  let p := aeval (R := K) (test (s := s))
  let B := (q.comp p).range.comap q
  have hB : rels r s ⊆ B := by
    intro x hx
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hx)).symm
  intro x hx
  obtain ⟨f,hf⟩ : x ∈ B :=
    Z_span B.toSubmodule (fun i => generate_step gen hr _ B hB
      (fun g _ => ⟨X g, by simp [p]⟩) i le_rfl) x
  have dx : p f - x ∈ I := by
    suffices q (p f - x) = 0 from Ideal.Quotient.eq_zero_iff_mem.mp this
    rw [map_sub, sub_eq_zero]
    exact hf
  have hf0 : f = 0 := by
    apply algebraicIndependent_iff.mp (test_indep gen mz hai hr hz zero)
    rw [show aeval (R := K) (fun g : G s => z (test g)) = z.comp p by ext; simp [p],
      AlgHom.comp_apply]
    simpa [RingHom.mem_ker.mp hx] using RingHom.mem_ker.mp (hk dx)
  simpa [hf0] using dx

theorem OverNumbers.assemblyStep
    (sound : Sound) (gen : Generation) (mz : MZVSeries) (free : FreeGenerators) :
    OverNumbers :=
  ⟨completeness sound gen mz (free.1.1.comp _ Subtype.val_injective) (by simp),
   completeness sound gen mz (free.2.1.comp _ Subtype.val_injective) (by simp)⟩

theorem specialized_of_ai [CharZero K]
    (sound : Sound) (gen : Generation) (mz : MZVSeries)
    (hai : AlgebraicIndependent K genS)
    (hp : (Real.pi : ℂ)^2 ∈ (algebraMap K ℂ).fieldRange) :
    Specialized K := by
  obtain ⟨c,hc⟩ := (algebraMap K ℂ).fieldRange.div_mem hp (ofNat_mem _ 6)
  refine ⟨c, hc, completeness sound gen mz ?_ (by rintro _ _; simp_all)⟩
  have hs (g : G (some c)) : ∃ i, g.val = some i := by
    rcases g with ⟨(_|i),h⟩
    · cases h rfl
    exact ⟨_,rfl⟩
  choose i hi using hs
  rw [show (fun g : G (some c) => generators g.val) = genS ∘ i by
    funext g; rw [hi]; rfl]
  exact hai.comp _ (fun _ _ e => Subtype.ext ((hi _).trans ((congrArg some e).trans (hi _).symm)))

end OAI.NumberTheory.Transcendence.MixedTate.EDS
