module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Flavor
public import OAI.NumberTheory.Langlands.Junction

/-! Sweetness specializes (with arbitrary slack). -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Filter Topology
open scoped Ac

variable {N : Ac.{0}} [Tensor N]
  {I : Type} {U : UFrame I} {S : WireSys N} {T : I → WireSys N}
  {j : S.Junction T} {a b : N}

lemma tight_lim {g : I → ℝ} {m n : ℝ} (h : ∀ᶠ i in U.f, g i ∈ Set.Icc m n) :
    Tendsto g U.f (𝓝 (U.f.limUnder g)) := by
  obtain ⟨x,_,k⟩ := (isCompact_Icc (a := m) (b := n)).ultrafilter_le_nhds
    (U.ultra.map g) (le_principal_iff.mpr h)
  change Tendsto g U.f (𝓝 x) at k
  rwa [k.limUnder_eq]

namespace Flavor

variable (hj : j.Valid U) (f : ∀ i, Flavor (T i) a)
include hj

lemma limit {p : S.pred (a ⊗ₒ b)} {q} (h : j.rel p q) :
    Tendsto (fun i => (f i).loss (q i)) U.f
      (𝓝 (U.f.limUnder fun i => (f i).loss (j.lift p i))) := by
  have k := (hj.tendsto_mass (a ⊗ₒ b)).eventually (ge_mem_nhds (lt_add_one _))
  have l := tight_lim (k.mono fun i hk =>
    Set.Icc_subset_Icc_right hk ((f i).bound (j.lift p i)))
  have l₁ := (l.sub (hj.tendsto_gap h (hj.lift_rel p)))
  have l₂ := (l.add (hj.tendsto_gap (hj.lift_rel p) h))
  rw [gap_self,sub_zero] at l₁
  rw [gap_self,add_zero] at l₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l₁ l₂
    (fun i => sub_le_iff_le_add.mpr ((f i).mono ..)) (fun i => (f i).mono ..)

def distill : Flavor S a where
  loss p := U.f.limUnder fun i => (f i).loss (j.lift p i)
  bound x :=
    have l := limit hj f (hj.lift_rel x)
    ⟨ge_of_tendsto l (.of_forall fun i => ((f i).bound _).1),
      le_of_tendsto_of_tendsto' l (hj.tendsto_mass _) (fun i => ((f i).bound _).2)⟩
  mono x y :=
    have i := hj.lift_rel x
    have k := hj.lift_rel y
    le_of_tendsto_of_tendsto' (limit hj f k) ((limit hj f i).add (hj.tendsto_gap i k))
      (fun i => (f i).mono ..)
  subm x y :=
    have i := hj.lift_rel x
    have k := hj.lift_rel y
    le_of_tendsto_of_tendsto' ((limit hj f (hj.sup i k)).add (limit hj f (hj.inf i k)))
      ((limit hj f i).add (limit hj f k)) (fun i => (f i).subm ..)
  left x d :=
    have h := hj.lift_rel x
    tendsto_nhds_unique (limit hj f (hj.map _ (hj.cyl _ h)))
      (((limit hj f h).mul (hj.tendsto_mass d)).congr (fun i => ((f i).left ..).symm))
  right x d :=
    have h := hj.lift_rel x
    tendsto_nhds_unique (limit hj f (hj.map _ (hj.map _ (hj.cyl _ h))))
      (((limit hj f h).mul (hj.tendsto_mass d)).congr (fun i => ((f i).right ..).symm))

end Flavor

lemma Sweet.cross {p : S.pred (a ⊗ₒ b)} {x c ε} (h : Sweet S p x c ε) (hj : j.Valid U)
    {q y} (hp : j.rel p q) (hx : j.rel x y) {δ} (slack : ε < δ) :
    ∀ᶠ i in U.f, Sweet (T i) (q i) (y i) c δ := by
  have w := ((hj.rank hx).const_mul (1-c)).eventually_lt ((hj.rank hp).add_const δ)
    (h.small.trans_lt (by gcongr))
  have test : ∀ᶠ i in U.f, ∀ f : Flavor (T i) a, c/2 * f.plain (y i) < f.loss (q i) + δ := by
    rw [U.eventually_forall]
    intro f
    exact ((Flavor.limit hj f (hj.cyl _ hx)).const_mul _).eventually_lt
      ((Flavor.limit hj f hp).add_const _) ((h.test (Flavor.distill hj f)).trans_lt
        (add_lt_add_of_le_of_lt le_rfl slack))
  filter_upwards [w,test] with i w test using ⟨w.le,fun f => (test f).le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Point
