module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage

/-!
# Soft sequences
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage

open scoped Ultra
open Filter

variable {I : Type} {U : UFrame I} {G : Ground} {F : FieldOver G} (Z : TwoStage F U)

def creamClass (F : FieldOver G) (U : UFrame I) : (I → F.K) →ₐ[G.k] U.H F.K where
  __ := U.clsHom
  commutes' _ := rfl

/-- Sequences of scalars over the coarse stage. -/
def cream : Subalgebra G.k (I → F.K) :=
  Z.generic.range.comap (creamClass F U)

lemma mem_cream (x : I → F.K) :
    x ∈ Z.cream ↔ ∀ c : ℝ, 1 < c → ∀ᶠ i in U.f, ‖x i‖ ≤ c :=
  Z.gen_mem (U.cls x)

def stir (i : I) : Z.cream →ₐ[G.k] F.K :=
  (Pi.evalAlgHom G.k (fun _ : I => F.K) i).comp Z.cream.val

def meld : Z.cream →ₐ[G.k] Z.W :=
  (AlgEquiv.ofInjective _ Z.gen_inj).symm.toAlgHom.comp
    (((creamClass F U).comp Z.cream.val).codRestrict _ (fun x => x.2))

lemma meld_generic (x) : Z.generic (Z.meld x) = U.cls fun i => Z.stir i x :=
  congrArg Subtype.val ((AlgEquiv.ofInjective _ Z.gen_inj).apply_symm_apply _)

instance : PerfectRing Z.cream G.p := by
  have h := PerfectRing.bijective_frobenius (R := F.K) (p := G.p)
  refine ⟨⟨fun x y e => Subtype.ext (funext fun i => h.1 (congrArg (Z.stir i) e)),?_⟩⟩
  intro x
  choose y hy using fun i => h.2 (x.val i)
  dsimp only at hy
  have hm : y ∈ Z.cream := by
    refine (Z.mem_cream _).mpr fun c hc => ?_
    have hp : G.p ≠ 0 := (Nat.Prime.pos Fact.out).ne'
    exact ((Z.mem_cream _).mp x.2 (c ^ G.p) (one_lt_pow₀ hc hp)).mono fun i hi =>
      le_of_pow_le_pow_left₀ hp (by positivity) (by rw [← norm_pow, hy]; exact hi)
  exact ⟨⟨y,hm⟩,Subtype.ext (funext hy)⟩

def constantCream : unitBall F.K →ₐ[G.k] Z.cream :=
  (AlgHom.pi (fun _ : I => IsScalarTower.toAlgHom G.k (unitBall F.K) F.K)).codRestrict _
    (fun x => (Z.mem_cream _).mpr fun _ hc => Eventually.of_forall fun _ => x.2.trans hc.le)

lemma meld_constantCream (x) :
    Z.meld (Z.constantCream x) = Z.coarsen (U.std x) :=
  Z.gen_inj (by rw [meld_generic, coarsen_eq]; rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage
