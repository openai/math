module

public import OAI.NumberTheory.Transcendence.Deep.Et.Record
public import OAI.NumberTheory.Transcendence.Deep.ATower.Sums
public import OAI.NumberTheory.Transcendence.Deep.ATower.Finite
public import OAI.NumberTheory.Transcendence.Geo.Topos.Continuity
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Colimit
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Extending scalars on adic étale cohomology

Cohomological continuity for direct sums, then extension of scalars
under the evident flatness, strictness and finiteness hypotheses.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry Function
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence

universe u v w

open Deep

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

/-! ## Direct sums under RG -/

lemma Deep.ShSum.rg_H {S : Site.{u}} {ι : Type v} {F : CxSh S} {G : CxSh.{u,w} S}
    {f : ι → F.Hom G} (h : ShSum f) (hs : CohCompactSite.{u,v,w} S)
    (bd : G.BoundedBelow) (k : ℤ) : IsSum (fun i => (f i).rg.H k) := by
  classical
  obtain ⟨d, hd⟩ := bd
  have hc := hs (A := fun _ => G) (fun _ _ => h.step) h.part h.step_refl
    (fun a b => h.step_trans a b) (fun a => h.comm a) d (fun _ => hd) hd
    (fun p => (h.isEColim p).isHColim)
  refine IsSum.of_part (fun i => (h.proj i).rg.H k) ?_ ?_
    (fun r => (h.part r).rg.H k) (hc k).surj ?_
  · intro i
    rw [← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp, h.proj_self, CxSh.Hom.rg_id, Cx.Hom.id_H]
  · intro i j e
    rw [← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp, h.proj_other e, CxSh.Hom.rg_zero, Cx.Hom.zero_H]
  · intro r
    let φ : G.Hom G →+ (G.Rsections ⟶ₖ G.Rsections) :=
      { toFun := CxSh.Hom.rg
        map_zero' := CxSh.Hom.rg_zero
        map_add' := CxSh.Hom.rg_add }
    change (φ (∑ i ∈ r.1, (f i).comp (h.proj i))).H k = _
    rw [map_sum, Cx.Hom.sum_H]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp]; rfl

lemma Deep.IsSum.single {ι A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {f : ι → A →+ B} (h : IsSum f) (n i : ℤ) :
    IsSum (fun j => (Cx.single.map n (f j)).f i) := by
  by_cases e : i = n
  · subst i
    exact h.transport (Cx.single.mk n) (Cx.single.mk n) (fun _ _ => rfl)
      ⟨fun _ _ g => congrArg (Cx.single.val) g, fun y => ⟨Cx.single.val y, rfl⟩⟩
      (fun y => ⟨Cx.single.val y, rfl⟩)
  · have := Cx.single.subsingleton (A := A) e
    have := Cx.single.subsingleton (A := B) e
    exact IsSum.subsingleton _

/-! ## Colimits of constant coefficients -/

lemma Cx.single.isEColim
    {I : Type*} [Preorder I]
    {A : I → Type*} [∀ i, AddCommGroup (A i)] {B : Type*} [AddCommGroup B]
    {f : ∀ ⦃i j⦄, i ≤ j → (A i →+ A j)} {g : ∀ i, A i →+ B}
    (h : IsDirectLimit.Add f g) (n : ℤ) :
    IsEColim (fun _ _ e => map n (f e)) (fun i => map n (g i)) := by
  intro k
  constructor
  · exact fun i x => ext (h.step_refl i (val x))
  · exact fun a b x => ext (h.step_trans a b (val x))
  · exact fun e x => ext (h.comm e (val x))
  · intro z
    obtain ⟨i, x, hx⟩ := h.surj (val z)
    by_cases e : k = n
    · subst k
      exact ⟨i, mk n x, ext hx⟩
    · exact ⟨i, 0, (subsingleton e).elim _ _⟩
  · intro i x y e
    have he : g i (val x) = g i (val y) := congrArg val e
    obtain ⟨j, a, hj⟩ := h.eq he
    exact ⟨j, a, ext hj⟩

variable {J : Type*} [Category* J] (W : Cell J) (F : J ⥤ Scheme.{0}) (k : ℤ)

section
variable {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
variable {A : I → Type v} [∀ i, AddCommGroup (A i)] {B : Type v} [AddCommGroup B]
variable {f : ∀ ⦃i j⦄, i ≤ j → (A i →+ A j)} {g : ∀ i, A i →+ B}

lemma Et.isHColim_post {X : Scheme.{0}} (hc : CohCompactSite.{1,u,v} (EtSite X))
    (h : IsDirectLimit.Add f g) :
    Cx.IsHColim (fun _ _ e => post X (f e)) (fun i => post X (g i)) := by
  have E := Cx.single.isEColim h 0
  refine hc (fun _ _ e => coeffPost X (f e)) (fun i => coeffPost X (g i)) ?_ ?_ ?_
    0 (fun _ => coeff_isGE _ X) (coeff_isGE _ X) (fun _ => E.isHColim)
  · exact fun i => CxSh.Hom.ext fun _ => E.step_refl i
  · exact fun a b => CxSh.Hom.ext fun _ => E.step_trans a b
  · exact fun a => CxSh.Hom.ext fun _ => E.comm a

lemma Cell.isDirectLimit_postEX
    (hc : ∀ x, CohCompactSite.{1,u,v} (EtSite (F.obj (W.X x))))
    (h : IsDirectLimit.Add f g) :
    IsDirectLimit.Add (fun _ _ e => W.postEX F k (f e)) (fun i => W.postEX F k (g i)) := by
  refine W.isHColim_cohNat (fun _ _ e => Et.viaPost F (f e)) (fun i => Et.viaPost F (g i))
    ?_ ?_ ?_ (fun x => Et.isHColim_post (hc x) h) k
  · intro i
    rw [← Et.viaPost_id]
    exact congrArg _ (AddMonoidHom.ext (h.step_refl i))
  · intro _ _ _ a b
    rw [← Et.viaPost_comp]
    exact congrArg _ (AddMonoidHom.ext (h.step_trans a b))
  · intro _ _ a
    rw [← Et.viaPost_comp]
    exact congrArg _ (AddMonoidHom.ext (h.comm a))

end

namespace Cell

lemma isSum_postEX
    {ι : Type u} {A : Type*} [AddCommGroup A] {B : Type v} [AddCommGroup B]
    (hc : ∀ x, CohCompactSite.{1,u,v} (EtSite (F.obj (W.X x))))
    {f : ι → A →+ B} (h : IsSum f) : IsSum (fun i => W.postEX F k (f i)) := by
  classical
  refine IsSum.of_part (fun i => W.postEX F k (h.proj i)) ?_ ?_
    (fun r => W.postEX F k (h.part r)) (W.isDirectLimit_postEX F k hc h.isLimit).surj ?_
  · intro i
    rw [← postEX_comp, ← postEX_id]
    exact congrArg _ (AddMonoidHom.ext (h.proj_self i))
  · intro i j e
    rw [← postEX_comp, ← postEX_zero]
    exact congrArg _ (AddMonoidHom.ext (h.proj_other e))
  · intro r
    rw [← postEXAdd_apply, IsSum.part, map_sum]
    simp only [postEXAdd_apply, postEX_comp]

/-! ## Scalar extension at finite level -/

variable {p : ℕ} [Fact p.Prime]
variable {M : Type u} [CommRing M] [Algebra ℤ_[p] M]

lemma recordLevel_bijective [Module.Flat ℤ_[p] M]
    {n : ℕ} {D : Type v} [CommRing D] [Algebra ℤ_[p] D]
    (σ : ZMod (p^n) →+* D) (q : M →+* D)
    (hc : ∀ x, CohCompactSite.{1,u,v} (EtSite (F.obj (W.X x))))
    (hq : Surjective q) (hk : ∀ a, q a = 0 → ∃ b, p^n • b = a) :
    Bijective (W.recordLevel F k σ q) := by
  obtain ⟨ι, v, hv⟩ := exists_modBasis p M
  have hp : Injective (fun x : M => p • x) := by
    simpa only [Nat.cast_smul_eq_nsmul] using
      smul_right_injective M (show (p : ℤ_[p]) ≠ 0 by exact_mod_cast NeZero.ne p)
  replace hv := hv.pow hp n
  have hd (x : D) : p^n • x = 0 := by
    rw [nsmul_eq_mul, ← map_natCast σ, ZMod.natCast_self, map_zero, zero_mul]
  have hd' := hv.toSum q.toAddMonoidHom hq hk hd
  refine hv.tensor_bijective (E := W.HEX F (ZMod (p^n)) k) ((W.etTowerX F p k).kill n)
    (W.recordLevel F k σ q).toAddMonoidHom _ (W.isSum_postEX F k hc hd') ?_
  intro i x
  rw [LinearMap.toAddMonoidHom_coe, recordLevel_tmul, coeffEX_apply, ← postEX_smulMap,
    ← postEX_comp_apply]
  congr 2
  apply cyclic_ext
  simp

/-! ## Passage to the limit -/

variable {D : ℕ → Type v} [∀ n, CommRing (D n)] [∀ n, Algebra ℤ_[p] (D n)]
variable (σ : ∀ n, ZMod (p^n) →+* D n) (q : ∀ n, M →+* D n)
variable (u : ∀ {m n}, m ≤ n → (D n →+* D m))

/-- Recording solves compatible systems uniquely, with kernels
at each level exactly multiples of the corresponding prime power. -/
structure IsRecordLimit : Prop where
  kernel (n : ℕ) (x : M ⊗[ℤ_[p]] W.ETZX F p k) :
    W.record F k (σ n) (q n) x = 0 ↔ ∃ y, p^n • y = x
  unique {x y}
    (h : ∀ n, W.record F k (σ n) (q n) x = W.record F k (σ n) (q n) y) : x = y
  surj (y : ∀ n, W.HEX F (D n) k)
    (h : ∀ {m n} (e : m ≤ n), W.postEX F k (u e).toAddMonoidHom (y n) = y m) :
    ∃ x, ∀ n, W.record F k (σ n) (q n) x = y n
  compat {m n} (e : m ≤ n) (x : M ⊗[ℤ_[p]] W.ETZX F p k) :
    W.postEX F k (u e).toAddMonoidHom (W.record F k (σ n) (q n) x) =
      W.record F k (σ m) (q m) x

theorem isRecordLimit
    [Module.Flat ℤ_[p] M] [IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[p]) M]
    [∀ n, Finite (W.etTowerX F p k n)]
    (hc : ∀ x, CohCompactSite.{1,u,v} (EtSite (F.obj (W.X x))))
    (ht : (W.etTowerX F p k).Strict)
    (hq : ∀ n, Surjective (q n))
    (hk : ∀ n a, q n a = 0 → ∃ b, p^n • b = a)
    (hu : ∀ {m n} (e : m ≤ n) a, u e (q n a) = q m a) :
    W.IsRecordLimit F k σ q u := by
  let B : ATower p :=
    { X n := W.HEX F (D n) k
      kill n := W.pow_smul_hex F k (σ n)
      map e := W.postEX F k (u e).toAddMonoidHom
      map_self {n} x := by
        rw [show (u (le_refl n)).toAddMonoidHom = .id _ from
          AddMonoidHom.ext ((hq n).forall.mpr (hu _)), postEX_id]
        rfl
      map_map {_ _ n} e e' x := by
        have E : (u e).toAddMonoidHom.comp (u e').toAddMonoidHom =
            (u (e.trans e')).toAddMonoidHom := by
          ext a
          obtain ⟨b, rfl⟩ := hq n a
          simp [hu]
        rw [← postEX_comp_apply, E] }
  let f : M ⊗[ℤ_[p]] W.ETZX F p k →ₗ[ℤ_[p]] B.Lim :=
    adicLinear p (ATower.liftAdd (fun n => (W.record F k (σ n) (q n)).toAddMonoidHom)
      (fun {m n} e x => by
        have E := W.postEX_record F k (σ n) (q n) (σ m) (q m) e (u e) (.id _ _) (hu e) x
        rw [tensorCoeff_id] at E
        exact E))
  obtain ⟨⟨inj, surj⟩, hb⟩ := ht.bijective_tensor f
    (fun n => W.recordLevel F k (σ n) (q n)) (fun _ _ _ => rfl)
    (fun {m n} e a x =>
      W.postEX_recordLevel_tmul F k (σ n) (q n) (σ m) (q m) e (u e) a a (hu e a) x)
    (fun n => W.recordLevel_bijective F k (σ n) (q n) hc (hq n) (hk n))
  constructor
  · intro n x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hb n (f x) hx
      obtain ⟨z, rfl⟩ := surj y
      exact ⟨z, inj (by rw [map_nsmul, hy])⟩
    · rintro ⟨y, rfl⟩
      rw [map_nsmul]
      exact W.pow_smul_hex F k (σ n) _
  · exact fun h => inj (ATower.Lim.ext h)
  · intro y h
    obtain ⟨x, hx⟩ := surj ⟨y, h⟩
    exact ⟨x, fun n => congrArg (fun z : B.Lim => z n) hx⟩
  · exact fun e x => (f x).compat e

end Cell
end OAI.NumberTheory.Transcendence
