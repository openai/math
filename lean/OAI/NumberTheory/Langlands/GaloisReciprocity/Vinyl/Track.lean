module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Short tracks via integral spans and their reduction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
open Function
open Module hiding Finite

variable {X Y O K R : Type} [CommRing O] [Field K] [CommRing R]
variable {n : ℕ}

/-- A short track: span of words is a finite free lattice of rank ≤ n. -/
def Fits (n : ℕ) (b : X → Y → O) : Prop :=
  let L := Submodule.span O (Set.range b)
  Module.Finite O L ∧ Module.Free O L ∧ finrank O L ≤ n

private theorem samples [Nonempty Y] (n : ℕ) (H : Submodule K (Y → K))
    [Module.Finite K H] (h : finrank K H ≤ n) :
    ∃ s : Fin n → Y, ∀ z ∈ H, (∀ i, z (s i) = 0) → z = 0 := by
  induction n generalizing H with
  | zero =>
    refine ⟨Fin.elim0, fun z hz _ => ?_⟩
    rwa [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h), Submodule.mem_bot] at hz
  | succ n ih =>
    by_cases b : ∀ z ∈ H, z = 0
    · exact ⟨Classical.ofNonempty, fun z hz _ => b z hz⟩
    push Not at b
    obtain ⟨z, hz, ne⟩ := b
    obtain ⟨y, hy⟩ : ∃ y, z y ≠ 0 := by
      by_contra! e
      exact ne (funext e)
    let J := H ⊓ LinearMap.ker (LinearMap.proj y)
    have lt : J < H := lt_of_le_not_ge inf_le_left fun e => hy (e hz).2
    have := Submodule.finrank_lt_finrank_of_lt lt
    have : Module.Finite K J :=
      Module.Finite.of_injective (Submodule.inclusion lt.le) (Submodule.inclusion_injective lt.le)
    obtain ⟨s, hs⟩ := ih J (by omega)
    refine ⟨Fin.cons y s, fun x hx g => hs x ⟨hx, g 0⟩ ?_⟩
    exact fun i => by simpa using g i.succ

theorem fits [IsDomain O] [IsPrincipalIdealRing O] [Nonempty Y]
    (j : O →+* K) (ji : Injective j) (b : X → Y → O)
    {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (w : V →ₗ[K] (Y → K)) (d : finrank K V ≤ n) (h : ∀ x, j ∘ b x ∈ w.range) :
    Fits n b := by
  obtain ⟨s, hs⟩ := samples n w.range (w.finrank_range_le.trans d)
  let L := Submodule.span O (Set.range b)
  have hu {x} (hx : x ∈ L) : j ∘ x ∈ w.range := by
    induction hx using Submodule.span_induction with
    | mem _ h' => obtain ⟨z, rfl⟩ := h'; exact h z
    | zero => simpa only [comp_def, Pi.zero_apply, map_zero] using! w.range.zero_mem
    | add => simpa [comp_def] using! w.range.add_mem ‹_› ‹_›
    | smul a x _ ih => simpa [comp_def, smul_eq_mul] using! w.range.smul_mem (j a) ih
  let f := (LinearMap.funLeft O O s).comp L.subtype
  have hi : Injective f := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext (funext fun y => ji ?_)
    have hx' (i) : j (x.val (s i)) = 0 := by simpa using! congrArg j (congrFun hx i)
    simpa using congrFun (hs _ (hu x.property) hx') y
  have := Module.Finite.of_injective f hi
  refine ⟨this, inferInstanceAs (Module.Free O L), ?_⟩
  simpa using! LinearMap.finrank_le_finrank_of_injective hi

variable {M : Type} [AddCommGroup M] [Module O M]

private lemma apply_sum (q : O →+* R) (a : Basis (Fin n) O M) (e : M →ₗ[O] O) (x : M) :
    q (e x) = ∑ i, q (a.repr x i) * q (e (a i)) := by
  simpa only [map_sum, map_smul, smul_eq_mul, map_mul] using
    congrArg (fun z => q (e z)) (a.sum_repr x).symm

section
variable [StrongRankCondition O]

theorem Fits.card [Finite R] (q : O →+* R) {b : X → Y → O} (h : Fits n b) :
    Nat.card (Submodule.span R (Set.range (fun x y => q (b x y)))) ≤ Nat.card R ^ n := by
  let L := Submodule.span O (Set.range b)
  let m := finrank O L
  change Module.Finite O L ∧ Module.Free O L ∧ m ≤ n at h
  obtain ⟨_, _, d⟩ := h
  let a : Basis (Fin m) O L := finBasis O L
  let z i := q ∘ (a i).val
  let f : (Fin m → R) →ₗ[R] (Y → R) :=
    { toFun := fun c => ∑ i, c i • z i
      map_add' := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by simp [Finset.smul_sum, mul_smul] }
  have : Submodule.span R (Set.range (fun x y => q (b x y))) ≤ f.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    let u : L := ⟨b x, Submodule.subset_span ⟨_, rfl⟩⟩
    refine ⟨fun i => q (a.repr u i), funext fun y => ?_⟩
    change (∑ i, q (a.repr u i) • z i) y = _
    rw [Finset.sum_apply]
    exact (apply_sum q a ((LinearMap.proj y).comp L.subtype) u).symm
  have hs := f.range_rangeRestrict
  have surj := LinearMap.range_eq_top.mp hs
  have ff := Finite.of_surjective _ surj
  refine (Nat.card_le_card_of_injective _ (Submodule.inclusion_injective this)).trans ?_
  refine (Nat.card_le_card_of_surjective _ surj).trans ?_
  rw [Nat.card_fun, Nat.card_fin]
  exact Nat.pow_le_pow_right Nat.card_pos d

open scoped Matrix

omit [StrongRankCondition O] in
private theorem repeats (q : O →+* R) (a : Basis (Fin n) O M) (u : End O M)
    (hu : Bijective u) (e : M →ₗ[O] O) (x : M) :
    q (e ((u ^ Nat.card (GL (Fin n) R)) x)) = q (e x) := by
  let f := u ^ Nat.card (GL (Fin n) R)
  have hit (i j) : q (a.repr (f (a j)) i) = if i = j then 1 else 0 := by
    obtain ⟨g, hg⟩ := ((End.isUnit_iff u).mpr hu).map (LinearMap.toMatrixAlgEquiv a)
    unfold f
    rw [← LinearMap.toMatrixAlgEquiv_apply, map_pow, ← hg,
      ← Units.val_pow_eq_pow_val, ← Matrix.GeneralLinearGroup.map_apply, map_pow,
      pow_card_eq_one']
    exact Matrix.one_apply
  have base (j) : q (e (f (a j))) = q (e (a j)) := by
    rw [apply_sum q a]
    simp [hit]
  change q ((e.comp f) x) = _
  rw [apply_sum q a _ x, apply_sum q a e x]
  simp only [LinearMap.comp_apply, base]

private theorem repeats_pad [Module.Free O M] [Module.Finite O M]
    (q : O →+* R) (d : finrank O M ≤ n) (u : End O M) (hu : Bijective u)
    (e : M →ₗ[O] O) (x : M) :
    q (e ((u ^ Nat.card (GL (Fin n) R)) x)) = q (e x) := by
  let P := Fin (n - finrank O M) → O
  let v : End O (M × P) := LinearMap.prodMap u LinearMap.id
  have hv : Bijective v := hu.prodMap bijective_id
  have shift (m : ℕ) : (v ^ m) (x, 0) = ((u ^ m) x, 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', End.mul_apply, ih, pow_succ']
      rfl
  have size : finrank O (M × P) = n := by
    rw [Module.finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  let a := finBasisOfFinrankEq _ _ size
  have h := repeats q a v hv (e.comp (LinearMap.fst ..)) (x, 0)
  rw [shift] at h
  exact h

theorem Fits.period (q : O →+* R) {b : ℤ → Y → O} (h : Fits n b)
    (s : Y → Y) (hs : Surjective s) (hstep : ∀ i y, b i (s y) = b (i+1) y)
    (y : Y) :
    q (b (Nat.card (GL (Fin n) R)) y) = q (b 0 y) := by
  let L := Submodule.span O (Set.range b)
  change Module.Finite O L ∧ Module.Free O L ∧ finrank O L ≤ n at h
  obtain ⟨_, _, d⟩ := h
  let step := LinearMap.funLeft O O s
  have eq (i) : step (b i) = b (i+1) := funext (hstep i)
  have image : L.map step = L := by
    have key : step ∘ b = b ∘ (·+1) := funext eq
    have : Surjective (fun i : ℤ => i+1) := fun i => ⟨i-1, sub_add_cancel _ _⟩
    unfold L
    rw [Submodule.map_span, ← Set.range_comp, key, this.range_comp]
  let u : End O L := step.restrict (fun x hx =>
    (show step x ∈ L by rw [← image]; exact ⟨_, hx, rfl⟩))
  have hu : Bijective u := by
    constructor
    · intro x z h
      refine Subtype.ext (funext fun y => ?_)
      obtain ⟨w, rfl⟩ := hs y
      exact congrFun (congrArg Subtype.val h) w
    · rintro ⟨x, hx⟩
      have hx' : x ∈ L.map step := image.symm ▸ hx
      obtain ⟨z, hz, e⟩ := hx'
      exact ⟨⟨z,hz⟩, Subtype.ext e⟩
  let z i : L := ⟨b i, Submodule.subset_span ⟨_, rfl⟩⟩
  have shift (m : ℕ) : (u ^ m) (z 0) = z m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', End.mul_apply, ih, Nat.cast_succ]
      exact Subtype.ext (eq m)
  have h := repeats_pad q d u hu ((LinearMap.proj y).comp L.subtype) (z 0)
  rw [shift] at h
  exact h

end

variable {G V : Type} [Group G] [AddCommGroup V] [Module K V] [Module.Finite K V]
variable (ρ : G →* End K V)

open Polynomial in
private lemma zpower (g : G) (i : ℤ) :
    ∃ p : Polynomial K, p ∈ degreeLT K (finrank K V) ∧
      aeval (ρ g) p = ρ (g ^ i) := by
  let H := (aeval (R := K) (ρ g)).range
  have mem : ρ g ∈ H := ⟨_, aeval_X _⟩
  have back (x) : ρ g⁻¹ * (ρ g * x) = x := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have imem : ρ g⁻¹ ∈ H := by
    let f := LinearMap.mulLeft K (⟨ρ g, mem⟩ : H)
    have hi : Injective f := by
      intro x y e
      have eq : ρ g * x.val = ρ g * y.val := congrArg Subtype.val e
      apply Subtype.ext
      rw [← back x.val, eq, back]
    obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hi 1
    have hx' : ρ g * x.val = 1 := congrArg Subtype.val hx
    rw [← mul_one (ρ g⁻¹), ← hx', back]
    exact x.property
  have ip : ρ (g ^ i) ∈ H := by
    rcases i with m | m
    · change ρ (g ^ (m : ℤ)) ∈ H
      rw [zpow_natCast, map_pow]
      exact H.pow_mem mem m
    · rw [zpow_negSucc, ← inv_pow, map_pow]
      exact H.pow_mem imem _
  obtain ⟨p, hp⟩ := ip
  let c := (ρ g).charpoly
  have m : c.Monic := (ρ g).charpoly_monic
  have deg : c.degree = finrank K V :=
    (degree_eq_natDegree m.ne_zero).trans (congrArg _ (ρ g).charpoly_natDegree)
  exact ⟨p %ₘ c, mem_degreeLT.mpr ((degree_modByMonic_lt p m).trans_eq deg),
    (aeval_modByMonic_eq_self_of_root (ρ g).aeval_self_charpoly).trans hp⟩

open scoped Matrix
open Polynomial in
/-- Length ingredient and exponent bound for a table of reduced matrix functionals.
No rationality assumption on the representation. Stability under translation
by powers of g is analyzed separately, allowing dimension n not n²
in the exponent. -/
theorem track [IsDomain O] [IsPrincipalIdealRing O] [Finite R]
    (q : O →+* R) (j : O →+* K) (ji : Injective j)
    (u : End K V →ₗ[K] K) (tr : G → O) (htr : ∀ x, u (ρ x) = j (tr x)) :
    Nat.card (Submodule.span R (Set.range (fun x y => q (tr (y*x))))) ≤
      Nat.card R ^ ((finrank K V)^2) ∧
    ∀ g y, q (tr (y * g ^ Nat.card (GL (Fin (finrank K V)) R))) = q (tr y) := by
  let w : End K V →ₗ[K] (G → K) :=
    LinearMap.pi fun y => u.comp (LinearMap.mulLeft K (ρ y))
  let b x y := tr (y*x)
  have eq x : w (ρ x) = j ∘ b x := funext fun y =>
    show u (ρ y * ρ x) = j (tr (y * x)) by rw [← map_mul, htr]
  constructor
  · have s : Fits ((finrank K V)^2) b := by
      refine fits j ji b w ?_ (fun x => ⟨_,eq x⟩)
      change finrank K (V →ₗ[K] V) ≤ _
      rw [finrank_linearMap, pow_two]
    exact s.card q
  · intro g y
    let D := degreeLT K (finrank K V)
    let a := w.comp ((aeval (ρ g)).toLinearMap.comp D.subtype)
    let e : D ≃ₗ[K] _ := degreeLTEquiv K _
    have := Module.Finite.of_injective e.toLinearMap e.injective
    have s : Fits (finrank K V) (fun i : ℤ => b (g^i)) := by
      refine fits j ji _ a ?_ fun i => ?_
      · rw [e.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_fin]
      · obtain ⟨p,hp,pow⟩ := zpower ρ g i
        refine ⟨⟨p,hp⟩, ?_⟩
        change w (aeval (ρ g) p) = _
        rw [pow, eq]
    have step (i : ℤ) y : b (g ^ i) (y*g) = b (g ^ (i+1)) y := by
      unfold b
      rw [mul_assoc, add_comm i, zpow_add, zpow_one]
    have := s.period q _ (fun z => ⟨z * g⁻¹, inv_mul_cancel_right ..⟩) step y
    simpa [b] using this

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
