module

public import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps

/-!
# Integral comparison

We descend the Betti Bockstein computation with integral coefficients
through the finite-constant-coefficient comparison isomorphisms.
Hence integral adic comparison with its base-change property, and
then rational by further base change.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence

open Deep

attribute [local irreducible] CxSh.Arrow.rg CxSh.Hom.rg CxSh.god CxSh.sectionCx

namespace Betti.SS

lemma shortExact_post {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (K : SSet.{0}) {f : A →+ B} {g : B →+ C}
    (hf : Injective f) (h : Exact f g) (hg : Surjective g) :
    Cx.ShortExact (post K f) (post K g) where
  inj _ _ _ e := funext fun s => hf (congrFun e s)
  exact i x := by
    constructor
    · intro e
      choose y hy using fun s : Gen K i => (h (x s)).mp (congrFun e s)
      exact ⟨y, funext hy⟩
    · rintro ⟨y, rfl⟩
      exact funext fun s => (h _).mpr ⟨y s, rfl⟩
  surj i x := by
    choose y hy using fun s : Gen K i => hg (x s)
    exact ⟨y, funext hy⟩

end Betti.SS

namespace Cell

variable {J : Type*} [Category* J] (X : Cell J) (F : J ⥤ TopCat.{0})

open Betti

abbrev postCS {A B : Type} [AddCommGroup A] [AddCommGroup B] (a : A →+ B) :
    X.CS F A ⟶ₖ X.CS F B :=
  X.cohNat (viaPost F a)

lemma shortExact_postCS {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A →+ B} {g : B →+ C}
    (hf : Injective f) (h : Exact f g) (hg : Surjective g) :
    Cx.ShortExact (X.postCS F f) (X.postCS F g) :=
  X.shortExact_cohNat fun _ => SS.shortExact_post _ hf h hg

end Cell

namespace BettiBockstein

variable (p : ℕ) [Fact p.Prime]

abbrev incl (n : ℕ) := DistribSMul.toAddMonoidHom ℤ ((p ^ n : ℕ) : ℤ)
abbrev red (n : ℕ) := (algebraMap ℤ (ZMod (p^n))).toAddMonoidHom

lemma incl_inj (n) : Injective (incl p n) := by
  intro x y e
  exact mul_left_cancel₀ (show ((p^n:ℕ):ℤ) ≠ 0 from NeZero.ne _) e

omit [Fact p.Prime] in
lemma red_exact (n) : Exact (incl p n) (red p n) := fun x => by
  change (x : ZMod (p^n)) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact exists_congr fun _ => eq_comm

omit [Fact p.Prime] in
lemma red_surj (n) : Surjective (red p n) :=
  ZMod.intCast_surjective

lemma red_map {m n} (e : m ≤ n) :
    ((ATower.base p).map e).comp (red p n) = red p m :=
  congrArg RingHom.toAddMonoidHom
    (Subsingleton.elim ((ZMod.castHom (pow_dvd_pow p e) _).comp (algebraMap ℤ _))
      (algebraMap ℤ (ZMod (p^m))))

variable {S : Scheme.{0}} (X : Cell (SFT S)) (s : S.pt ℂ) (i : ℤ)

lemma short (n : ℕ) :
    Cx.ShortExact (X.postCS (SFT.anFunctor s) (incl p n))
      (X.postCS (SFT.anFunctor s) (red p n)) :=
  X.shortExact_postCS (SFT.anFunctor s) (incl_inj p n) (red_exact p n) (red_surj p n)

omit [Fact p.Prime] in
lemma incl_apply (n : ℕ) (x) :
    (X.postCS (SFT.anFunctor s) (incl p n)).H i x = p ^ n • x := by
  exact (X.postS_smulMap (SFT.anFunctor s) i ((p^n : ℕ):ℤ) x).trans (natCast_zsmul x _)

def δ (n : ℕ) : X.HB s (ZMod (p^n)) i →+ X.HB s ℤ (i+1) :=
  (short p X s n).δ rfl

lemma exact_l (n) :
    Exact (fun x => p ^ n • x) (X.castB s i ℤ (ZMod (p^n))) := by
  rw [← funext (incl_apply p X s i n)]
  exact (short p X s n).les.mid i

lemma exact_r (n) :
    Exact (X.castB s i ℤ (ZMod (p^n))) (δ p X s i n) :=
  (short p X s n).exact_right rfl

lemma δ_map (n k : ℕ) (x) :
    δ p X s i n (X.postS (SFT.anFunctor s) i
      ((ATower.base p).map (Nat.le_add_right n k)) x) =
      p ^ k • δ p X s i (n+k) x := by
  rw [← incl_apply]
  apply (short p X s (n+k)).naturality (short p X s n) _
    (.id _) (X.postCS _ _) _ _ rfl
  · have h : (incl p n).comp (incl p k) = incl p (n+k) := by
      refine AddMonoidHom.ext fun x => ?_
      change ((p^n : ℕ) : ℤ) • (((p^k : ℕ) : ℤ) • x) = ((p^(n+k) : ℕ) : ℤ) • x
      rw [pow_add, Nat.cast_mul, mul_smul]
    rw [Cx.Hom.id_comp, Cell.postCS, Cell.postCS, ← X.cohNat_comp, ← Betti.viaPost_comp, h]
  · rw [Cx.Hom.comp_id, Cell.postCS, Cell.postCS, Cell.postCS, ← X.cohNat_comp,
      ← Betti.viaPost_comp, red_map]

end BettiBockstein

namespace ArtinKit

variable [ArtinComparison] [ZigComparison]
    {k : Type} [Field k] [IsAlgClosed k] (X : Cell (SchFT k)) (s : (Sp k).pt ℂ)
    (p : ℕ) [Fact p.Prime] (i : ℤ)

def red (n : ℕ) : X.HB s ℤ i →+ X.Het (ZMod (p^n)) i :=
  bridgeOver (X.castB s i ℤ (ZMod (p^n))).toAddMonoidHom (X.EB s (ZMod (p^n)) i)

lemma EB_red (n : ℕ) (x) :
    X.EB s (ZMod (p^n)) i (red X s p i n x) =
      X.castB s i ℤ (ZMod (p^n)) x :=
  ((bridgeOver_eq (l := (X.castB s i ℤ (ZMod (p^n))).toAddMonoidHom)
    (X.bijective_EB s (p^n) i) x _).mp rfl).symm

lemma compat {m n} (e : m ≤ n) (x) :
    (X.etTower p i).map e (red X s p i n x) = red X s p i m x := by
  apply (X.bijective_EB s (p^m) i).1
  rw [Cell.etTowerX_map, Cell.EB_post, EB_red, EB_red, Cell.castB_apply,
    Cell.castB_apply, ← Cell.postS_comp_apply, BettiBockstein.red_map]

lemma rel (x) : X.BETZRel s p i x (X.BETZ s p i x) :=
  X.BETZRel_of_exists s p i
    ⟨(ATower.liftAdd (A := X.etTower p i) (red X s p i)
      (compat X s p i)).toIntLinearMap, fun y n => EB_red X s p i n y⟩ x

lemma BETZ_iff (x y) : X.BETZ s p i x = y ↔ X.BETZRel s p i x y :=
  ⟨by rintro rfl; exact rel X s p i x,
    fun h => ATower.Lim.ext fun n => (X.bijective_EB s (p^n) i).1
      ((rel X s p i x n).trans (h n).symm)⟩

variable [Cell.HBFinite]

lemma integral_and_strict :
    IsBaseChange ℤ_[p] (X.BETZ s p i) ∧ (X.etTower p i).Strict := by
  let : Module.Finite ℤ (X.HB s ℤ i) := Cell.HBFinite.finite X s i ℤ
  let : Module.Finite ℤ (X.HB s ℤ (i + 1)) := Cell.HBFinite.finite X s (i + 1) ℤ
  let d (n : ℕ) := (BettiBockstein.δ p X s i n).comp (X.EB s (ZMod (p^n)) i)
  refine ATower.bijective_integral ((X.BETZ s p i).liftBaseChange ℤ_[p])
    (fun n => red X s p i n) ?_
    d
    ?_ ?_ ?_
  · intro n x
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    apply (X.bijective_EB s (p^n) i).1
    rw [EB_red]
    exact rel X s p i x n
  · intro n x
    rw [← (X.bijective_EB s (p^n) i).1.eq_iff, EB_red, map_zero]
    exact BettiBockstein.exact_l p X s i n x
  · intro n x
    change BettiBockstein.δ p X s i n (X.EB s (ZMod (p^n)) i x) = 0 ↔ _
    rw [BettiBockstein.exact_r p X s i n _]
    exact exists_congr fun y => by rw [← EB_red, (X.bijective_EB s (p^n) i).1.eq_iff]
  · intro n l x
    change BettiBockstein.δ p X s i n (X.EB s (ZMod (p^n)) i _) = _
    rw [Cell.etTowerX_map, Cell.EB_post, BettiBockstein.δ_map]
    rfl

lemma rational_of_integral : IsBaseChange ℚ_[p] (X.BET s p i) := by
  apply (X.isBaseChange_castB s i ℤ ℚ).of_comp
  have e : ((X.BET s p i).restrictScalars ℤ).comp (X.castB s i ℤ ℚ) =
      ((X.etTower p i).toRat.restrictScalars ℤ).comp (X.BETZ s p i) :=
    LinearMap.ext (X.BET_castB s p i)
  exact e.symm ▸ (integral_and_strict X s p i).1.comp (TensorProduct.isBaseChange _ _ _)

end ArtinKit

theorem ArtinKit.assemblyStep [ArtinComparison] [ZigComparison] [EtaleAnFacts]
    [Cell.HBFinite] : ArtinKit where
  EB X s n _ i := X.bijective_EB s n i
  BETZ := ArtinKit.BETZ_iff
  integral X s p _ i := (ArtinKit.integral_and_strict X s p i).1
  rational X s p _ i := ArtinKit.rational_of_integral X s p i

end OAI.NumberTheory.Transcendence
