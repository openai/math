module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QuasiSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Classification
import OAI.NumberTheory.Transcendence.MixedTate.AV.HomDesc
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Lattice-marked curves and descent

For a field embedded in ℂ and an elliptic curve with a full pair of periods
(normalization by algebraic tangent), the Weierstrass coefficients value
in that field and there's an isomorphism over the field from a cubic
with that uniformization.

First compare with a cubic over ℂ. For each automorphism, exponential
lattices expressed via the tangent of the cubic are invariant. This gives
invariance of coefficients. Then work over the ground field: complex
uniformization and Lie descent.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Module UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open AGp

local notation "Pair" => _root_.PeriodPair

variable {k : Type} [Field k] {s : (Sp k).pt ℂ} {A B : AGp (Sp k)}
variable {v : A.ratLie} {w : B.ratLie} {L : Pair}

namespace FullPeriods

lemma extended (hv : v ≠ 0) (s : (Sp k).pt ℂ) : A.extend s v ≠ 0 :=
  (map_ne_zero_iff _ (A.extend_injective s)).mpr hv


lemma coordinates (hd : A.dim = 1) (hv : v ≠ 0) (s : (Sp k).pt ℂ) :
    ∃ e : ℂ ≃ₗ[ℂ] A.Lie s, ∀ z, e z = z • A.extend s v := by
  let f := LinearMap.toSpanSingleton ℂ _ (A.extend s v)
  have hi : Function.Injective f := smul_left_injective ℂ (extended hv s)
  exact ⟨LinearEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [A.finrank_lie_eq s,hd,finrank_self])).mp hi⟩,fun _ => rfl⟩

lemma same (p : FullPeriods s v L) {M : Pair} (q : FullPeriods s v M) :
    L.lattice = M.lattice :=
  SetLike.ext (fun z => (p.periods z).symm.trans (q.periods z))

lemma lattice_eq (p : FullPeriods s v L) {M : Pair} (e : M.lattice = L.lattice) :
    FullPeriods s v M :=
  ⟨p.ne, fun z => e ▸ p.periods z⟩

variable [ExpTheory]

lemma push (p : FullPeriods s v L) (i : A ≅ B) (e : i.hom.d _ v = w) :
    FullPeriods s w L := by
  subst w
  refine ⟨(dEquiv i _).map_ne_zero_iff.mpr p.ne,fun z => ?_⟩
  rw [← d_extend,← map_smul,d_mem_lattice_iff i.hom (ptEquiv i s).injective]
  exact p.periods z

private lemma base (p : FullPeriods s v L) {K : Type} [Field K] {u : Sp K ⟶ Sp k}
    {B : AGp (Sp K)} (a : Cart u B A) {t : (Sp K).pt ℂ} (e : u.pt t = s) :
    FullPeriods t (a.liftLie v) L := by
  refine ⟨(map_ne_zero_iff _ a.liftLie_injective).mpr p.ne,fun z => ?_⟩
  rw [← a.d_mem_lattice e,map_smul,a.d_extend_liftLie,p.periods]

lemma exists_pair (s : (Sp k).pt ℂ) (ha : A.AbVar) (hd : A.dim = 1)
    (hv : v ≠ 0) : ∃ L, FullPeriods s v L := by
  obtain ⟨τ,⟨p⟩⟩ := Std.exists_std ha ((A.finrank_lie_eq s).trans hd)
  obtain ⟨a,ea⟩ := p.e.surjective (A.extend s v)
  have hn : a ≠ 0 := p.e.map_ne_zero_iff.mp (ea.symm ▸ extended hv s)
  refine ⟨scalePair (stdPair τ) a⁻¹ (inv_ne_zero hn),hv,fun z => ?_⟩
  rw [← ea, ← map_smul, p.mem,smul_eq_mul,mul_comm]
  simpa using ((scalePair_scale (stdPair τ) a⁻¹ (inv_ne_zero hn)).inv.mem z)

variable [HomTheory]

lemma hom
    (ha : A.AbVar) (ad : A.dim = 1) (p : FullPeriods s v L)
    (hb : B.AbVar) (bd : B.dim = 1) (q : FullPeriods s w L) :
    ∃ f : A ⟶ B, f.d _ v = w := by
  obtain ⟨a,ea⟩ := coordinates ad p.ne s
  obtain ⟨b,eb⟩ := coordinates bd q.ne s
  let l := (a.symm.trans b).toLinearMap
  have e (z : ℂ) : l (z • A.extend s v) = z • B.extend s w := by
    rw [← ea, ← eb]
    simp [l]
  obtain ⟨f,hf⟩ := hom_of_ratLie ha hb l (by
    intro x hx
    obtain ⟨z,rfl⟩ := a.surjective x
    rw [ea,p.periods] at hx
    rwa [ea,e,q.periods]) (by
    intro x
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (show x ∈ k ∙ v by
      rw [(finrank_eq_one_iff_of_nonzero _ p.ne).mp ad]; trivial)
    exact ⟨c • w,by rw [LinearMap.map_smulₛₗ,LinearMap.map_smulₛₗ (B.extend s),e]⟩)
  exact ⟨f,B.extend_injective s (by rw [← d_extend,hf]; simpa using e 1)⟩

omit [HomTheory] in
lemma ext (ha : A.AbVar) (ad : A.dim = 1) (p : FullPeriods s v L)
    {f g : A ⟶ B} (h : f.d _ v = g.d _ v) : f = g := by
  apply ha.d_injective' s (Sp.pt (.id k))
  apply LinearMap.ext_on ((finrank_eq_one_iff_of_nonzero _ p.ne).mp ad)
  rintro _ rfl
  exact h

lemma iso
    (ha : A.AbVar) (ad : A.dim = 1) (p : FullPeriods s v L)
    (hb : B.AbVar) (bd : B.dim = 1) (q : FullPeriods s w L) :
    ∃ i : A ≅ B, i.hom.d _ v = w := by
  obtain ⟨f,hf⟩ := hom ha ad p hb bd q
  obtain ⟨g,hg⟩ := hom hb bd q ha ad p
  exact ⟨⟨f,g, ext ha ad p (by simp [hf,hg]), ext hb bd q (by simp [hf,hg])⟩,hf⟩

end FullPeriods

namespace Cubic

variable [ExpTheory] [CharZero k] (C : Cubic (Sp k))

lemma full (d : C.Law) (s : (Sp k).pt ℂ) :
    FullPeriods s (d.v _) (C.pair s) where
  ne := d.v_ne _
  periods z := by
    rw [C.extend_v,mem_lattice,d.exp_v,d.unif_ker]

lemma coeffs (d : C.Law) (h : FullPeriods s (d.v _) L) :
    L.g₂ = s.toRingHom C.p₀ ∧ L.g₃ = s.toRingHom C.q₀ := by
  have eq := LatticeScale.of_eq ((C.full d s).same h)
  rw [eq.g₂,eq.g₃,C.pair₂,C.pair₃,eval_as_map s C.p,eval_as_map s C.q]
  simp [p₀,q₀]

variable [Analytic.ExtendContinuous]

lemma of_coefficients (h₂ : L.g₂ ∈ Set.range s.toRingHom)
    (h₃ : L.g₃ ∈ Set.range s.toRingHom) :
    ∃ (C : Cubic (Sp k)) (d : C.Law), FullPeriods s (d.v _) L := by
  obtain ⟨p,ep⟩ := h₂
  obtain ⟨q,eq⟩ := h₃
  have ne : Elliptic.disc p q ≠ 0 := by
    apply (map_ne_zero_iff _ s.toRingHom.injective).mp
    simp only [Elliptic.disc,map_sub,map_pow,map_mul,map_ofNat,ep,eq]
    exact disc_ne L
  let C := ofCoeffs p q ne
  obtain ⟨d⟩ := C.hasLaw_sp s
  obtain ⟨cp,cq⟩ := C.coeffs d (C.full d s)
  obtain ⟨p₀,q₀⟩ := ofCoeffs_spec p q ne
  rw [p₀,ep] at cp
  rw [q₀,eq] at cq
  exact ⟨C,d,(C.full d s).lattice_eq (lattice_ext cp.symm cq.symm)⟩

end Cubic

namespace FullPeriods

variable [ExpTheory] [Analytic.ExtendContinuous] [Cubic.GeoConn] [HomTheory]

lemma rational (ha : A.AbVar) (hd : A.dim = 1) (p : FullPeriods s v L) :
    L.g₂ ∈ Set.range s.toRingHom ∧ L.g₃ ∈ Set.range s.toRingHom := by
  have : CharZero k := s.toRingHom.charZero
  let := s.toRingHom.toAlgebra
  let b := Sp.pt (.id ℂ)
  have all (z : ℂ) : z ∈ Set.range b.toRingHom := ⟨z,by simp [b]⟩
  obtain ⟨C,d,q⟩ := Cubic.of_coefficients (all L.g₂) (all L.g₃)
  obtain ⟨i,e⟩ := iso (ha.baseChange s.hom)
    (by rw [dim_baseChange,hd]) (p.base (A.cart s.hom) s.pt_hom_id)
    (C.av d b) (C.dim d) q
  obtain ⟨e₂,e₃⟩ := C.coeffs d q
  simp [b] at e₂ e₃
  have fix (σ : ℂ ≃ₐ[k] ℂ) : σ L.g₂ = L.g₂ ∧ σ L.g₃ = L.g₃ := by
    have hb : s.hom.pt (Sp.pt σ.toRingHom) = s := by
      rw [← congrArg Scheme.pt.hom (Sp.pt_toRingHom s),Sp.hom_pt,Sp.map_pt,Sp.toRingHom_pt]
      exact (congrArg Sp.pt (RingHom.ext fun a => σ.commutes a)).trans (Sp.pt_toRingHom s)

    have := C.coeffs d ((p.base (A.cart _) hb).push i e)
    rw [Sp.toRingHom_pt, ← e₂, ← e₃] at this
    exact ⟨this.1.symm,this.2.symm⟩
  constructor
  · exact IntermediateField.mem_bot.mp ((Fields.fixed_iff k _).mp (fun σ => (fix σ).1))
  · exact IntermediateField.mem_bot.mp ((Fields.fixed_iff k _).mp (fun σ => (fix σ).2))

lemma model (ha : A.AbVar) (hd : A.dim = 1) (p : FullPeriods s v L) :
    ∃ (C : Cubic (Sp k)) (d : C.Law) (i : d.group ≅ A),
      i.hom.d _ (d.v _) = v ∧ FullPeriods s (d.v _) L := by
  have : CharZero k := s.toRingHom.charZero
  obtain ⟨h₂,h₃⟩ := rational ha hd p
  obtain ⟨C,d,q⟩ := Cubic.of_coefficients h₂ h₃
  obtain ⟨i,e⟩ := iso (C.av d s) (C.dim d) q ha hd p
  exact ⟨C,d,i,e,q⟩

end FullPeriods

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
