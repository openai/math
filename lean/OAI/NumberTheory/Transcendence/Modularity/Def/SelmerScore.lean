module

public import OAI.NumberTheory.Transcendence.Modularity.Def.SieveInterpolate
public import OAI.NumberTheory.Transcendence.Modularity.Galois
public import Mathlib.RepresentationTheory.Invariants
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmAveraging


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def.Selmer

open Arith Local Function
open Representation hiding Equiv
open Module (finrank)

variable {p : Nat.Primes} {G : Type} [Group G]

variable {L U V : Type} [AddCommGroup L] [AddCommGroup U] [AddCommGroup V]
  [Module (ZMod p) L] [Module (ZMod p) U] [Module (ZMod p) V]

lemma range_add_range [Finite U] (f : L →ₗ[ZMod p] U) (g : U →ₗ[ZMod p] V) (he : Exact f g) :
    finrank (ZMod p) U = finrank (ZMod p) f.range + finrank (ZMod p) g.range := by
  rw [add_comm, ← he.linearMap_ker_eq, g.finrank_range_add_finrank_ker]

lemma dim_exact [Finite U] (f : L →ₗ[ZMod p] U) (g : U →ₗ[ZMod p] V)
    (hf : Injective f) (he : Exact f g) (hg : Surjective g) :
    finrank (ZMod p) U = finrank (ZMod p) L + finrank (ZMod p) V := by
  rw [range_add_range f g he, LinearMap.finrank_range_of_inj hf,
    LinearMap.range_eq_top.mpr hg, finrank_top]

variable {ℓ : Representation (ZMod p) G L} {μ : Representation (ZMod p) G U} {ν : Representation (ZMod p) G V}

section Invariants

variable {H : Type} [Group H]

abbrev fixed (i : H →* G) (μ : Representation (ZMod p) G U) : Submodule (ZMod p) U :=
  invariants (μ.comp i)

def h0 (i : H →* G) (μ : Representation (ZMod p) G U) :=
  finrank (ZMod p) (fixed i μ)

variable (i : H →* G)

def fixedMap (f : μ.IntertwiningMap ν) : fixed i μ →ₗ[ZMod p] fixed i ν :=
  f.toLinearMap.restrict (fun x hx h => (f.isIntertwining _ _ (i h) x).symm.trans (congrArg f (hx h)))

lemma h0_iso (e : μ.Equiv ν) : h0 i μ = h0 i ν :=
  LinearEquiv.finrank_eq {
    __ := fixedMap i e.toIntertwiningMap
    invFun := fixedMap i e.symm.toIntertwiningMap
    left_inv := fun x => Subtype.ext (e.toLinearEquiv.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (e.toLinearEquiv.apply_symm_apply x.val)
  }

lemma h0_prod [Finite U] [Finite V] :
    h0 i (μ.prod ν) = h0 i μ + h0 i ν := by
  unfold h0
  rw [← Module.finrank_prod]
  exact LinearEquiv.finrank_eq {
    toFun x := (⟨x.val.1, fun g => congrArg Prod.fst (x.prop g)⟩,
      ⟨x.val.2, fun g => congrArg Prod.snd (x.prop g)⟩)
    invFun x := ⟨(x.1.val, x.2.val), fun g => Prod.ext (x.1.prop g) (x.2.prop g)⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

lemma h0_exact [Finite H] [Finite U] (hd : ¬ p.val ∣ Nat.card H)
    (f : ℓ.IntertwiningMap μ) (g : μ.IntertwiningMap ν)
    (hf : Injective f) (he : Exact f g) (hg : Surjective g) :
    h0 i μ = h0 i ℓ + h0 i ν := by
  apply dim_exact (fixedMap i f) (fixedMap i g)
  · exact fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
  · rintro ⟨x, hx⟩
    constructor
    · intro h
      obtain ⟨y, rfl⟩ := (he x).mp (congrArg Subtype.val h)
      exact ⟨⟨y, fun s => hf ((f.isIntertwining _ _ _ y).trans (hx s))⟩, rfl⟩
    · rintro ⟨y, hy⟩
      rw [← hy]
      exact Subtype.ext (he.apply_apply_eq_zero _)
  · have hu : IsUnit (Nat.card H : ZMod p) := isUnit_iff_ne_zero.mpr
      ((CharP.cast_eq_zero_iff _ p.val _).not.mpr hd)
    have hμ := hasAvg_finite_group (μ.comp i) hu
    have hν := hasAvg_finite_group (ν.comp i) hu
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hg y
    exact ⟨⟨_, fun s => hμ.self_avgEnd s x⟩, Subtype.ext
      ((hμ.map hν g.toLinearMap (fun s => g.isIntertwining _ _ (i s)) x).trans
        (hν.avgEnd_of_mem _ hy))⟩

end Invariants

abbrev cycIncl (g : G) := (Subgroup.zpowers g).subtype

lemma fixed_cyc (g : G) (x : U) : x ∈ fixed (cycIncl g) μ ↔ μ g x = x := by
  refine mem_invariants_iff_of_forall_mem_zpowers (μ.comp (cycIncl g))
    ⟨g, Subgroup.mem_zpowers g⟩ ?_ x
  rintro ⟨_, n, rfl⟩
  exact ⟨n, rfl⟩

variable (S Q : Finset Nat.Primes) (α : GQ →* G)

structure IsFramed (μ : Representation (ZMod p) G U) (z : (GQ → U) × (S → U)) : Prop where
  lc : IsLocallyConstant z.1
  coc (g h) : z.1 (g * h) = z.1 g + μ (α g) (z.1 h)
  away (q) : q ∉ S → q ∉ Q → ∀ g ∈ inertia q, z.1 (loc q g) = 0
  frame (s : S) (g) : z.1 (loc s.val g) = μ (α (loc s.val g)) (z.2 s) - z.2 s

def F (μ : Representation (ZMod p) G U) : Submodule (ZMod p) ((GQ → U) × (S → U)) where
  carrier := Set.ofPred (IsFramed S Q α μ)
  zero_mem' := ⟨IsLocallyConstant.const _, by simp, by simp, by simp⟩
  add_mem' ha hb := ⟨ha.lc.add hb.lc,
    fun g h => by simp [ha.coc, hb.coc, add_add_add_comm],
    fun q hs hq g hg => by simp [ha.away q hs hq g hg, hb.away q hs hq g hg],
    fun s g => by simp [ha.frame s g, hb.frame s g]; abel⟩
  smul_mem' c _ ha := ⟨ha.lc.comp (c • ·),
    fun g h => by simp [ha.coc, smul_add],
    fun q hs hq g hg => by simp [ha.away q hs hq g hg],
    fun s g => by simp [ha.frame s g, smul_sub]⟩

variable {S Q α}

lemma mem_F {z} : z ∈ F S Q α μ ↔ IsFramed S Q α μ z := Iff.rfl

lemma IsFramed.map (f : μ.IntertwiningMap ν) {z} (hz : IsFramed S Q α μ z) :
    IsFramed S Q α ν (f ∘ z.1, f ∘ z.2) where
  lc := hz.lc.comp f
  coc _ _ := by simp only [comp_apply, hz.coc, map_add, f.isIntertwining]
  away q hs hq g hg := by simp [hz.away q hs hq g hg]
  frame s g := by simp only [comp_apply, hz.frame s g, map_sub, f.isIntertwining]

lemma isFramed_of_map (f : μ.IntertwiningMap ν) (hf : Injective f)
    {z : (GQ → U) × (S → U)} (hz : IsFramed S Q α ν (f ∘ z.1, f ∘ z.2)) :
    IsFramed S Q α μ z where
  lc := by simpa [← comp_assoc, (leftInverse_invFun hf).id] using hz.lc.comp (invFun f)
  coc g h := hf (by rw [map_add, f.isIntertwining]; exact hz.coc g h)
  away q hs hq g hg := hf (by rw [map_zero]; exact hz.away q hs hq g hg)
  frame s g := hf (by rw [map_sub, f.isIntertwining]; exact hz.frame s g)

variable (S Q α)

def Fmap (f : μ.IntertwiningMap ν) : F S Q α μ →ₗ[ZMod p] F S Q α ν where
  toFun z := ⟨_, mem_F.mpr ((mem_F.mp z.prop).map f)⟩
  map_add' _ _ := Subtype.ext (Prod.ext (funext fun _ => map_add f ..)
    (funext fun _ => map_add f ..))
  map_smul' _ _ := Subtype.ext (Prod.ext (funext fun _ => map_smul f ..)
    (funext fun _ => map_smul f ..))

lemma Fmap_injective (f : μ.IntertwiningMap ν) (hf : Injective f) :
    Injective (Fmap S Q α f) :=
  fun _ _ h => Subtype.ext <| Prod.ext
    (funext fun g => hf (congrArg (fun z => z.val.1 g) h))
    (funext fun s => hf (congrArg (fun z => z.val.2 s) h))

lemma Fmap_exact (f : ℓ.IntertwiningMap μ) (g : μ.IntertwiningMap ν)
    (hf : Injective f) (he : Exact f g) :
    Exact (Fmap S Q α f) (Fmap S Q α g) := by
  rintro ⟨⟨x, y⟩, hz⟩
  constructor
  · intro h
    choose x' hx' using fun a => (he (x a)).mp (congrArg (fun z => z.val.1 a) h)
    choose y' hy' using fun s => (he (y s)).mp (congrArg (fun z => z.val.2 s) h)
    obtain rfl : f ∘ x' = x := funext hx'
    obtain rfl : f ∘ y' = y := funext hy'
    exact ⟨⟨(x', y'), mem_F.mpr (isFramed_of_map f hf (mem_F.mp hz))⟩, rfl⟩
  · rintro ⟨z, h⟩
    rw [← h]
    exact Subtype.ext (Prod.ext (funext fun _ => he.apply_apply_eq_zero _)
      (funext fun _ => he.apply_apply_eq_zero _))

def cofree (μ : Representation (ZMod p) G U) (d : Module.Dual (ZMod p) U) :
    μ.IntertwiningMap (perm (ZMod p) G G) where
  toLinearMap := LinearMap.pi fun g => d.comp (μ g⁻¹)
  isIntertwining' g := LinearMap.ext fun x => funext fun h => by
    change d (μ h⁻¹ (μ g x)) = d (μ (g⁻¹ * h)⁻¹ x)
    rw [mul_inv_rev, inv_inv, map_mul]; rfl

lemma eq_of_cofree (μ : Representation (ZMod p) G U) {x y : U}
    (h : ∀ d, cofree μ d x = cofree μ d y) : x = y := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff (ZMod p)]
  intro d
  rw [map_sub, sub_eq_zero]
  have h' : d (μ (1 : G)⁻¹ x) = d (μ (1 : G)⁻¹ y) := congrFun (h d) 1
  simpa using h'

variable [Finite (F S Q α (perm (ZMod p) G G))] [Finite U] [Finite V]

lemma finite_F (μ : Representation (ZMod p) G U) : Finite (F S Q α μ) :=
  have : Finite (Module.Dual (ZMod p) U) := Finite.of_injective _ DFunLike.coe_injective
  Finite.of_injective (fun z d => Fmap S Q α (cofree μ d) z) (fun _ _ h =>
    Subtype.ext <| Prod.ext
      (funext fun g => eq_of_cofree μ (fun d => congrArg (fun t => (t d).val.1 g) h))
      (funext fun s => eq_of_cofree μ (fun d => congrArg (fun t => (t d).val.2 s) h)))

attribute [local instance] finite_F

def dimF (μ : Representation (ZMod p) G U) :=
  finrank (ZMod p) (F S Q α μ)

omit [Finite U] in
lemma dimF_le (f : μ.IntertwiningMap ν) (hf : Injective f) :
    dimF S Q α μ ≤ dimF S Q α ν :=
  LinearMap.finrank_le_finrank_of_injective (Fmap_injective S Q α f hf)

lemma dimF_iso (e : μ.Equiv ν) : dimF S Q α μ = dimF S Q α ν :=
  le_antisymm (dimF_le _ _ _ e.toIntertwiningMap e.toLinearEquiv.injective)
    (dimF_le _ _ _ e.symm.toIntertwiningMap e.symm.toLinearEquiv.injective)

lemma dimF_exact (f : ℓ.IntertwiningMap μ) (g : μ.IntertwiningMap ν)
    (hf : Injective f) (he : Exact f g) :
    dimF S Q α μ ≤ dimF S Q α ℓ + dimF S Q α ν := by
  unfold dimF
  rw [range_add_range _ _ (Fmap_exact S Q α f g hf he),
    LinearMap.finrank_range_of_inj (Fmap_injective _ _ _ _ hf)]
  exact Nat.add_le_add_left (Submodule.finrank_le _) _

open IntertwiningMap in
lemma dimF_prod :
    dimF S Q α (μ.prod ν) = dimF S Q α μ + dimF S Q α ν := by
  have hi : Injective (inl _ μ ν) := fun _ _ h => congrArg Prod.fst h
  refine dim_exact _ _ (Fmap_injective _ _ _ _ hi) (Fmap_exact _ _ _ _ (snd _ μ ν) hi ?_) ?_
  · rintro ⟨x, y⟩
    change y = 0 ↔ ∃ z, (z, 0) = (x, y)
    simp [eq_comm]
  · exact fun y => ⟨Fmap _ _ _ (inr _ μ ν) y, rfl⟩

variable (p)

/-- Discrepancy in (*). -/
def score : ValuationOnReps p G := fun {U} _ _ _ μ =>
  (dimF S Q α μ : ℤ) - finrank (ZMod p) U +
  h0 (cycIncl (α conjQ)) μ -
  (∑ q ∈ Q, (h0 (cycIncl (α (FrobQ q))) μ : ℤ)) -
  (if p.val = 2 then (h0 (MonoidHom.id _) μ : ℤ) else 0)

lemma score_valuation : IsValuationOnReps p G (score p S Q α) where
  iso e := by
    simp_rw [score, dimF_iso _ _ _ e, h0_iso _ e]
    rw [e.toLinearEquiv.finrank_eq]
  prod _ _ := by
    simp_rw [score, dimF_prod, h0_prod, Module.finrank_prod, Int.natCast_add, Finset.sum_add_distrib]
    split <;> abel

lemma score_subadditive [Finite G] (hp : p.val ≠ 2)
    (hd : ∀ q ∈ Q, ¬ p.val ∣ orderOf (α (FrobQ q))) :
    SESLaw p G (score p S Q α) (· ≤ ·) := by
  intro L U V _ _ _ _ _ _ _ _ _ ℓ μ ν f g hf he hg
  have step (a : G) (ha : ¬ p.val ∣ orderOf a) :=
    h0_exact (cycIncl a) (by rwa [Nat.card_zpowers]) f g hf he hg
  have sum : ∑ q ∈ Q, (h0 (cycIncl (α (FrobQ q))) μ : ℤ) =
      ∑ q ∈ Q, (h0 (cycIncl (α (FrobQ q))) ℓ : ℤ) + ∑ q ∈ Q, (h0 (cycIncl (α (FrobQ q))) ν : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [step _ (hd q hq), Int.natCast_add]
  have hd' : ¬ p.val ∣ orderOf (α conjQ) :=
    fun h => hp ((Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).mp
      (h.trans (orderOf_dvd_of_pow_eq_one (by rw [sq, ← map_mul, conjQ_mul_self, map_one]))))
  have h := dimF_exact S Q α f g hf he
  simp only [score]
  rw [dim_exact f.toLinearMap g.toLinearMap hf he hg, step _ hd', sum]
  simp only [ite_eq_right hp]
  omega

end OAI.NumberTheory.Transcendence.Modularity.Def.Selmer
