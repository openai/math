module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.FormalArc
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.ScalarRestriction
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFibers
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Orbit
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Data.Finsupp.Encodable
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Twist


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open VolumeComparison Puiseux MarkedSystems PuiseuxBounds HahnSeries

public lemma coreDomain (J K : Type) [Field K] : IsDomain (Puiseux J K) := by
  rcases exists_wellFoundedLT J
  let f (x : Puiseux J K) : HahnSeries (Lex (J → ℤ)) K := ⟨fun i => x.coeff (ofLex i), by
    apply (x.isPWO_support.image_of_monotoneOn (Pi.toLex_monotone.monotoneOn _)).mono
    intro i hi; exact ⟨ofLex i, hi, rfl⟩⟩
  have hf : Function.Injective f := by
    intro x y h; ext i; exact congrArg (fun z => z.coeff (toLex i)) h
  have : NoZeroDivisors (Puiseux J K) := Function.Injective.noZeroDivisors f hf rfl (fun x y => by
    ext i
    change (x * y).coeff (ofLex i) = _
    rw [coeff_mul, coeff_mul]
    rfl)
  exact NoZeroDivisors.to_isDomain _

open Arith

public lemma nf_of_finite {R : Type} [CommRing R] (χ : R →+* Puiseux Bool qbar)
    (h : (Set.range fun σ : Gal(qbar/ℚ) =>
      (up σ.toRingEquiv.toRingHom).comp χ).Finite) : NF χ := by
  let tup (π : R →+* Puiseux Bool qbar) (p : R × (Bool → ℤ)) := (π p.1).coeff p.2
  refine ⟨jointField (tup χ), ?_, fun x i => mem_jointField (tup χ) (x, i)⟩
  apply FiniteDimensional.of_finrank_pos
  rw [← jointDegree_eq, ← ncard_conjugateTuples]
  have hf : (conjugateTuples (tup χ)).Finite :=
    (h.image tup).subset (by rintro _ ⟨σ, rfl⟩; exact ⟨_, ⟨σ, rfl⟩, rfl⟩)
  exact (Set.ncard_pos hf).mpr (Set.range_nonempty _)

variable {A : Type} [CommRing A] {G : Type} [Group G] {m : Option (Sheet A)}
  {C : PuncturedLineData A} {c : A} {b : A →+* qbar} {F : Torsor C.B G} {u : Polynomial qbar} {e : ℕ+}

variable [Algebra ℚ A] [Algebra.Smooth ℚ A]

public lemma countable_cage (C : PuncturedLineData A) : Countable C.B := by
  -- adapt PeriodRelations.Adelic.Relative.EtaleTransport.Curve after MixedTate.Jets.GlobalRegular
  obtain ⟨ι, _, _, surj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp
    (inferInstance : Algebra.FiniteType ℚ C.B)
  have : Countable (MvPolynomial ι ℚ) := AddMonoidAlgebra.coeffEquiv.injective.countable
  exact surj.countable

attribute [local instance] coreDomain countable_cage

namespace Reed

public lemma unique_push (r r' : Reed m C c b F u e) : ∃! g, r.push g = r' := by
  refine (existsUnique_congr (fun g => Reed.ext_iff)).mpr ?_
  exact F.unique_push _ _ (C.hom_ext (by simp [base]) (by simp [line]))

public lemma finite_reed [Finite G] : Finite (Reed m C c b F u e) := by
  cases isEmpty_or_nonempty (Reed m C c b F u e) with
  | inl h => infer_instance
  | inr h =>
    obtain ⟨r⟩ := h
    exact Finite.of_surjective r.push fun r' => (r.unique_push r').exists

variable [Finite G] (r : Reed m C c b F u e)

private lemma lock {I K : Type} [Finite K] (τ : I → Puiseux Bool qbar →+* Puiseux Bool qbar) (key : I → K)
    (h : ∀ i j, key i = key j →
      (∀ x, τ i (gx m b x) = τ j (gx m b x)) ∧ τ i (curve e u) = τ j (curve e u)) :
    (Set.range fun i => (τ i).comp r.π).Finite := by
  let y i := (τ i).comp r.π
  choose lift hlift using (Set.rangeFactorization_surjective (f := key))
  refine (Set.finite_range (fun p : Set.range key × G =>
    F.push p.2 (y (lift p.1)))).subset ?_
  rintro _ ⟨j, rfl⟩
  let k := Set.rangeFactorization key j
  obtain ⟨hb, hw⟩ := h (lift k) j (congrArg Subtype.val (hlift k))
  have : ∃! g, F.push g (y (lift k)) = y j :=
    F.unique_push _ _ (C.hom_ext (by simp [y, base, hb]) (by simp [y, line, hb, hw]))
  obtain ⟨g, hg⟩ := this.exists
  exact ⟨⟨k, g⟩, hg⟩

public lemma nf (h0 : NF (gx m b)) : NF r.π := by
  obtain ⟨K, hK, h⟩ := h0
  let t (i : ↥u.support) := u.coeff i
  have : Finite (conjugateTuples t) := (finite_conjugateTuples (Set.finite_range t)).to_subtype
  apply nf_of_finite
  let key (σ : Gal(qbar/ℚ)) : (K →ₐ[ℚ] qbar) × (conjugateTuples t) :=
    ⟨σ.toAlgHom.comp K.val, ⟨fun i => σ (t i), ⟨σ, rfl⟩⟩⟩
  apply r.lock _ key
  intro i j hij
  constructor
  · intro x; apply HahnSeries.ext; funext n
    exact DFunLike.congr_fun (congrArg Prod.fst hij) ⟨_, h x n⟩
  · rw [curve_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [up_single, up_single]
    exact congrArg (single (pin e n)) (congrArg (fun k => k.2.val ⟨n, hn⟩) hij)

private lemma mute (a : Bool) (hb : ∀ x, Silent a (gx m b x))
    (hu : Silent a (curve e u)) (f : F) : Silent a (r.π f) := by
  let reply (n : ℕ+) : Bool → (↥qbar)ˣ :=
    Pi.mulSingle a (Units.mk0 (n.val : qbar) (by exact_mod_cast n.ne_zero))
  let t n := twist (reply n)
  have ht n (y : Puiseux Bool qbar) i :
      (t n y).coeff i = (n.val : qbar) ^ i a * y.coeff i := by
    rw [coeff_twist]; cases a <;> simp [mon, reply]
  have keep n y (hy : Silent a y) : t n y = y := by
    apply HahnSeries.ext; funext i; rw [ht]
    by_cases hi : y.coeff i = 0
    · rw [hi, mul_zero]
    rw [hy i hi, zpow_zero, one_mul]
  let w n := (t n).comp r.π
  have hf : (Set.range w).Finite := by
    apply r.lock _ (fun _ => ())
    exact fun i j _ => ⟨fun x => (keep i _ (hb x)).trans (keep j _ (hb x)).symm,
      (keep i _ hu).trans (keep j _ hu).symm⟩
  intro i hi
  by_contra hn
  suffices Function.Injective w from (Set.infinite_range_of_injective this) hf
  intro n k h
  have h' := congrArg (fun χ => (χ f).coeff i) h
  dsimp only [w, RingHom.comp_apply] at h'
  rw [ht, ht] at h'
  have hz := congrArg norm (mul_right_cancel₀ hi h')
  rw [norm_zpow, norm_zpow] at hz
  have := (zpow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn).mp hz
  simpa using this

public lemma mute_edge (hu : u = 0) (f : F) : Silent false (r.π f) :=
  r.mute _ (fun x => (gx_start x).2) (by simp [hu, Silent]) f

public lemma mute_plane (h : ∀ x, gx m b x = HahnSeries.C (b x)) (f : F) :
    Silent true (r.π f) :=
  r.mute _ (fun x i hi => by
    rw [h, C_apply] at hi
    by_cases hi' : i = 0
    · simp [hi']
    simp [hi'] at hi)
    (fun i hi => by
      by_contra hz
      rw [curve_sum, HahnSeries.mem_support, coeff_sum] at hi
      apply hi; apply Finset.sum_eq_zero; intro n _
      have : i ≠ pin e n := fun H => hz (H ▸ pin_s _ _)
      simp [this]) f

variable {r}

public lemma Safe.hear_edge (hu : u = 0)
    {σ : qbar →+* ℂ} {s z z' : ℂ} (h : r.Safe σ s z) (h' : r.Safe σ s z') :
    h.hear = h'.hear := by
  apply RingHom.ext; intro f
  rw [hear_apply, hear_apply, eval, eval]
  refine tsum_congr fun i => ?_
  by_cases hi : (r.π f).coeff i = 0
  · simp [term, hi]
  simp [term, mon, r.mute_edge hu f i hi]

/-- At a fixed vertex (`u=0`), compatibility at zero across all
embeddings. Only need one particular safety witness for existence. -/
public lemma Safe.at_origin (hu : u = 0)
    {σ : qbar →+* ℂ} {z : ℂ} (h : r.Safe σ 0 z) :
    ∃ p : F →+* qbar,
      (∀ x, p (algebraMap C.B F (algebraMap A C.B x)) = b x) ∧
      p (algebraMap C.B F C.w) = b c ∧
      ∀ τ z' (h' : r.Safe τ 0 z'), h'.hear = τ.comp p := by
  let p (f : F) := (r.π f).coeff 0
  have hear τ z' (h' : r.Safe τ 0 z') f : h'.hear f = τ (p f) :=
    (r.mute_edge hu f).eval_zero
  let P : F →+* qbar := {
    toFun := p
    map_zero' := σ.injective (by simp [← hear σ z h])
    map_add' _ _ := σ.injective (by simp [← hear σ z h])
    map_one' := σ.injective (by simp [← hear σ z h])
    map_mul' _ _ := σ.injective (by simp [← hear σ z h]) }
  exact ⟨P, (fun x => σ.injective ((hear σ z h _).symm.trans (h.hear_base tune_zero x))),
    σ.injective ((hear σ z h _).symm.trans (by simpa [hu] using h.hear_line tune_zero)),
    fun τ z' h' => RingHom.ext (hear τ z' h')⟩

end Reed

private def ofVoice {χ} (h : IsVoice m C c b F e χ) :
    Reed m C c b F Polynomial.X e where
  π := χ
  base := h.base
  line := by rw [h.line, curve_X]; rfl

variable [Finite G] {χ : F →+* Puiseux Bool qbar}

public lemma nfVoice (h : IsVoice m C c b F e χ) (h0 : NF (gx m b)) : NF χ :=
  (ofVoice h).nf h0

public lemma muteVoice (h : IsVoice m C c b F e χ)
    (h0 : ∀ x, gx m b x = HahnSeries.C (b x)) (f : F) :
    Silent true (χ f) :=
  (ofVoice h).mute_plane h0 f

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
