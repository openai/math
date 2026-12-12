module

public import OAI.NumberTheory.Transcendence.Deep.Et.Finite
public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
public import OAI.NumberTheory.Transcendence.Deep.ATower.Finite
public import OAI.NumberTheory.Transcendence.Geo.Cx.Exact
import OAI.NumberTheory.Transcendence.Geo.Topos.AbSingle
import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Vanish

/-!
# Finiteness, strictness and adic finite generation for cells

Applications of finite coefficient étale finiteness, for cell total
cohomology on separated finite type schemes over an algebraically
closed field of characteristic zero.

Also short exactness for constant étale coefficients; and for
`p`-adic cohomology, finite generation and strictness
(kernel of reduction mod \(p^n\) is the multiples of \(p^n\)),
given finite level cohomology groups.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence
open Deep

attribute [local irreducible] CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx CxSh.god

variable {J : Type*} [Category* J] (W : Cell J) (F : J ⥤ Scheme.{0})
variable (X : Scheme.{0})
variable (p : ℕ) [Fact p.Prime] (i : ℤ)

/-! ## Coefficient exactness -/

section
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {f : A →+ B} {g : B →+ C}

lemma Et.shortExact_post (hf : Injective f) (h : Exact f g) (hg : Surjective g) :
    Cx.ShortExact (post X f) (post X g) :=
  CxSh.ShortExact.rg (f := coeffPost X f) (g := coeffPost X g) fun _ =>
    Cx.single.shortExact_map 0 f g hf h hg

lemma Cell.shortExact_viaPost (hf : Injective f) (h : Exact f g) (hg : Surjective g) :
    Cx.ShortExact (W.cohNat (Et.viaPost F f)) (W.cohNat (Et.viaPost F g)) :=
  W.shortExact_cohNat fun x => Et.shortExact_post (F.obj (W.X x)) hf h hg

lemma Cell.exact_postEX (hf : Injective f) (h : Exact f g) (hg : Surjective g) :
    Exact (W.postEX F i f) (W.postEX F i g) :=
  (W.shortExact_viaPost F hf h hg).exact_mid i

end

/-! ## Inclusions of ZMod -/

namespace Deep.ATower

variable (m n : ℕ)

/-- ZMod inclusion multiplying by `p^n`. -/
def inc : ZMod (p^m) →+ ZMod (p^(m+n)) :=
  ZMod.lift _ ⟨p^n • Int.castAddHom _, by
    change p^n • (((p^m : ℕ) : ℤ) : ZMod (p^(m+n))) = 0
    rw [Int.cast_natCast, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← pow_add,
      ZMod.natCast_self]⟩

omit [Fact p.Prime] in
lemma inc_intCast (x : ℤ) : inc p m n x = ((p^n * x : ℤ) : ZMod (p^(m+n))) := by
  rw [inc, ZMod.lift_coe]
  simp [nsmul_eq_mul]

lemma inc_injective : Injective (inc p m n) := by
  rw [injective_iff_map_eq_zero]
  rintro x
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  rw [inc_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_pow, pow_add, mul_comm ((p:ℤ)^m), Nat.cast_pow]
  exact (mul_dvd_mul_iff_left (pow_ne_zero n (by exact_mod_cast NeZero.ne p))).mp

lemma base_map_intCast {a b : ℕ} (h : a ≤ b) (x : ℤ) :
    (base p).map h (x : ZMod (p^b)) = (x : ZMod (p^a)) :=
  map_intCast (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^a))) x

lemma base_surjective {a b : ℕ} (h : a ≤ b) : Surjective ((base p).map h) := by
  intro x
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨_, base_map_intCast p h x⟩

lemma inc_exact : Exact (inc p m n) ((base p).map (Nat.le_add_left n m)) := by
  intro x
  constructor
  · obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
    rw [base_map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
    rintro ⟨y, rfl⟩
    exact ⟨_, inc_intCast p m n y⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
    rw [inc_intCast, base_map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
    exact dvd_mul_right _ _

lemma base_inc :
    ((base p).map (Nat.le_add_right m n)).comp (inc p m n) =
    DistribSMul.toAddMonoidHom (ZMod (p^m)) (p^n : ZMod (p^m)) := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  rw [AddMonoidHom.comp_apply, inc_intCast, base_map_intCast, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast]
  rfl

end Deep.ATower

/-! ## Adic strictness -/

open Deep.ATower

lemma Cell.strict_etTowerX [∀ n, Finite (W.etTowerX F p i n)] : (W.etTowerX F p i).Strict := by
  apply strict_of_exact
  intro m n
  refine ⟨W.postEX F i (inc p m n), W.exact_postEX F i
    (inc_injective p m n) (inc_exact p m n) (base_surjective p _), fun x => ?_⟩
  rw [etTowerX_map, ← postEX_comp_apply, base_inc, postEX_smulMap, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul]

lemma Et.strict_tower [∀ n, Finite (tower X p i n)] : (tower X p i).Strict := by
  apply strict_of_exact
  intro m n
  refine ⟨(post X (inc p m n)).H i, (shortExact_post X
    (inc_injective p m n) (inc_exact p m n) (base_surjective p _)).exact_mid i, fun x => ?_⟩
  change (post X ((base p).map (Nat.le_add_right m n))).H i
    ((post X (inc p m n)).H i x) = _
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← post_comp, base_inc,
    post_smul, Cx.smulMap_H_apply, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

lemma Deep.ATower.Strict.finite_rat {p : ℕ} [Fact p.Prime] {A : ATower p}
    (h : A.Strict) [Finite (A 1)] : Module.Finite ℚ_[p] A.Rat := by
  have := h.finite
  unfold ATower.Rat
  infer_instance

/-! ## Finiteness in characteristic zero -/

variable [EtFinite] {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

namespace Cell

variable (h : ∀ x : W.ι, ∃ f : F.obj (W.X x) ⟶ Sp K, IsSFT f)
include h

theorem finite_HEX (n : ℕ) [NeZero n] : Finite (W.HEX F (ZMod n) i) := by
  suffices Module.Finite (ZMod n) (W.HEX F (ZMod n) i) from Module.finite_of_finite (ZMod n)
  refine W.finite_H (P := Et.via F _) (ZMod n) fun x => ?_
  obtain ⟨f, hf⟩ := h x
  exact @Module.Finite.of_finite _ _ _ _ _ (EtFinite.finite f _)

theorem finite_etTowerX (n : ℕ) : Finite (W.etTowerX F p i n) :=
  W.finite_HEX F i h (p^n)

theorem finite_ETZX : Module.Finite ℤ_[p] (W.ETZX F p i) := by
  have := W.finite_etTowerX F p i h
  exact (W.strict_etTowerX F p i).finite

theorem finite_ETX : Module.Finite ℚ_[p] (W.ETX F p i) := by
  have := W.finite_etTowerX F p i h
  exact (W.strict_etTowerX F p i).finite_rat

end Cell

namespace Cell

variable (A : Cell (SFT (Sp K))) (p : ℕ) [Fact p.Prime] (i : ℤ)

theorem finite_Het (n : ℕ) [NeZero n] : Finite (A.Het (ZMod n) i) :=
  A.finite_HEX (SFT.forget _) i (K := K) (fun x => ⟨(A.X x).π, (A.X x).sft⟩) n

theorem finite_etTower (n : ℕ) : Finite (A.etTower p i n) :=
  A.finite_Het i (p^n)

theorem finite_ETZ : Module.Finite ℤ_[p] (A.ETZ p i) :=
  A.finite_ETZX (SFT.forget _) p i (K := K) (fun x => ⟨(A.X x).π, (A.X x).sft⟩)

theorem finite_ET : Module.Finite ℚ_[p] (A.ET p i) :=
  A.finite_ETX (SFT.forget _) p i (K := K) (fun x => ⟨(A.X x).π, (A.X x).sft⟩)

end Cell

namespace Et

variable {X} (f : X ⟶ Sp K) [IsSFT f]
include f

theorem finite_tower (n : ℕ) : Finite (tower X p i n) :=
  EtFinite.finite f (n := p^n) i

theorem finite_cohomZ : Module.Finite ℤ_[p] (cohomZ X p i) := by
  have := finite_tower p i f
  exact (strict_tower X p i).finite

theorem finite_cohomQ : Module.Finite ℚ_[p] (cohomQ X p i) := by
  have := finite_tower p i f
  exact (strict_tower X p i).finite_rat

end Et

end OAI.NumberTheory.Transcendence
