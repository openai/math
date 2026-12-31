module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Reference
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.Tensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.Stack

/-!
# A scan reads tensors and valuations

The row-wise extraction inequality transfers to presentations.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open Analysis.Langlands

open CategoryTheory FundamentalCurve Forms Sites Filter Topology

variable {k : Type} [Field k] [Points k] {D : Display k}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V : Type} [AddCommGroup V] [Module ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (U : Setup D V) (h : H →ₗ[ℝ] Γₘ U.family.O)
  (wT : PSquare ℝ H →L[ℝ] W) (wP : V →ₗ[ℝ] W)

open Measured Measured.TilePrices

variable [Uncountable k] [Points.HeightAPI k] [RatPSD.StepAction] [HaveOmega k]


/-- Measured evaluation with row test inequality, at tariff γ. -/
structure Scan (γ : PSquare ℝ H → ℝ) (X : D.Test) where
  R : CommAlgCat.{0} k
  P : Patch R
  A : Atlas R P
  T : TilePrices A
  f : X.base.unop ⟶ A.F ⊤
  wide : Wide (U.dec X) f
  definite : T.Definite wide (U.family.atO h X)
  continuous : Continuous γ
  detects (t) : ‖wT t‖ ≤ γ t
  bound {s p d x y} : U.Row X s p d x y → ∀ (t : Square ℝ H) (u : P.Tile),
    P.mass u * γ (PSquare.algebraic t) ≤
      T.val u (A.resT le_top |Trop.map wide.mer.hom y|) +
      T.volume (wide.res (t := u) le_top)
        ((U.dec X).stillQ x - Square.map (U.family.atO h X) t)

namespace Scan
variable {U h wT} {γ : PSquare ℝ H → ℝ} {X Y : D.Test} (S : U.Scan h wT γ X)
include S

lemma forms (a : X ⟶ Y) : Function.Injective (U.family.atO h Y) := by
  intro x y e
  apply S.definite.inj
  simpa only [U.family.atO_nat] using congrArg (U.family.hom a).omap e


section
variable (hp : U.family.HasPatterns h)
include hp

lemma patterns : Function.Injective (U.family.pattern h) := by
  refine (injective_iff_map_eq_zero _).mpr fun t ht => ?_
  obtain ⟨a,ha⟩ := PSquare.exists_via t
  refine tendsto_nhds_unique ha (S.definite.zero_sq (x := a) ?_)
  exact (hp.via ha X).symm.trans (by rw [ht];rfl)

variable [Lattice V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] [U.Good]

lemma estimate {p t} {x : VAt U.ds X} (hx : U.ext.Presented (U.ticket h X t) p x) :
    ∃ y, S.T.stamp ⊤ atTop y = S.T.dread S.wide x ∧
      ∃ e, Tendsto e atTop (𝓝 (γ t)) ∧ ∀ i, e i ≤ S.T.val ⊤ |y i| := by
  obtain ⟨a,ha⟩ := PSquare.exists_via t
  obtain ⟨_,b,c,hc,rfl,v,hv,ht⟩ := packet_approx hx (S.T.volume S.wide)
  let y i := Trop.map S.wide.mer.hom (c i)
  refine ⟨y,(S.T.dread_dsym S.wide hc.ok).symm,?_⟩
  let m i := Square.map (U.family.atO h X) (a i)
  have eqn : (U.dec X).tsq (v-m) = 0 := by
    rw [map_sub,sub_eq_zero,hv]
    exact hp.via ha X
  let g i := (U.dec X).stillQ (b i) - m i
  let w i := γ (PSquare.algebraic (a i))
  let q i u := S.P.mass u * w i - S.T.val u (S.A.resT le_top |y i|)
  have qs i {u l r} (d : Split u l r) : q i u ≤ q i l + q i r := by
    unfold q
    rw [S.T.split d,S.A.resT_resT,S.A.resT_resT,sub_add_sub_comm,
      ← congrArg S.P.mass d.sup,S.P.mass_sup d.disjoint,add_mul]
  have qg i u : q i u ≤ S.T.volume (S.wide.res (t := u) le_top) (g i) := by
    obtain ⟨_,_,_,_,_,_,h⟩ := hc.rows
    exact sub_le_iff_le_add'.mpr (S.bound (h i) _ _)
  obtain ⟨e,he,hq⟩ := S.T.payoff_error S.wide (x := g) eqn
    (by simpa [g] using ht) q qs qg
  have hw : Tendsto w atTop (𝓝 (γ t)) := (S.continuous.tendsto t).comp ha
  refine ⟨fun i => w i - e i, by simpa using hw.sub he, fun i => ?_⟩
  rw [sub_le_comm]
  simpa only [q,S.P.mass_top,one_mul,S.A.resT_id] using hq i


lemma fades {x : ℕ → VAt U.ds X} {t : ℕ → PSquare ℝ H}
    (hx : ∀ n, ∃ p, U.ext.Presented (U.ticket h X (t n)) p (x n))
    (hs : S.T.stack ⊤ (fun n => S.T.dread S.wide (x n)) = 0) :
    Tendsto (fun n => γ (t n)) atTop (𝓝 0) := by
  choose p hx using hx
  choose y hy e he hd using fun n => S.estimate hp (hx n)
  rw [← funext hy,S.T.stack_stamp,S.T.stamp_zero] at hs
  refine tendsto_order.mpr ⟨fun _ hb =>
    .of_forall fun _ => hb.trans_le ((norm_nonneg _).trans (S.detects _)), ?_⟩
  intro b hb
  obtain ⟨_,hc,hb⟩ := exists_between hb
  filter_upwards [eventually_curry_iff.mp (hs.eventually (gt_mem_nhds hc))] with n hn
  refine lt_of_le_of_lt (le_of_tendsto (he n) ?_) hb
  filter_upwards [hn] with i hi
  exact (hd n i).trans (le_of_lt hi)

lemma test {x : ℕ → VAt U.ds X} {t : ℕ → PSquare ℝ H}
    (hx : ∀ n, ∃ p, U.ext.Presented (U.ticket h X (t n)) p (x n))
    {w} (hw : Tendsto (fun n => wT (t n)) atTop (𝓝 w))
    (hs : S.T.stack ⊤ (fun n => S.T.dread S.wide (x n)) = 0) : w = 0 :=
  norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' hw.norm (S.fades hp hx hs)
    (fun _ => S.detects _))


end

variable [Lattice V] (r : V →ₗ[ℝ] (ℕ → Γₘ U.ds))

/-- Printed valuation residual. -/
def ink : VAt (U.Lo h) X →+ S.T.Space ⊤ double :=
  (S.T.stack ⊤).comp
    (AddMonoidHom.pi (fun i => (S.T.dread S.wide).comp (residue h r X i).toAddMonoidHom))

lemma ink_smul (x) {c : ℝ} {n : ℕ} (hc : |c| < n) :
    |S.ink r (c • x)| ≤ n • |S.ink r x| := by
  change |S.T.stack ⊤ (fun i => S.T.dread S.wide (residue h r X i (c • x)))| ≤ _
  simp_rw [map_smul]
  exact S.T.stack_smul S.wide hc (fun i => residue h r X i x)

variable [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] [U.Good]
  {wP} {r} (hr : ∀ p, U.Reference h wT wP p (r p))
include hr

lemma ink_test (hp : U.family.HasPatterns h)
    {x} (hz : S.ink r x = 0) (hx : Raw x) : wT x.val.1.1 = wP x.val.1.2 := by
  obtain ⟨_,ht,h⟩ := residue_raw r hr hx
  exact sub_eq_zero.mp (S.test hp h ht hz)


lemma ink_shield [IsSite D] {Z} (ha : ∀ q, ∃ t, ∃ x : VAt U.ds Z, U.red.Presented t q x)
    {i : Y ⟶ Z} {a} (hi : IsPrincipal (baseMap i) a) (hc : FppfClosed Z.base.unop)
    (j : X ⟶ Y) (x : VAt (U.Lo h) Y) :
    S.T.Shield ((baseMap (j ≫ i)).unop ≫ S.f) (S.ink r (resm _ j x)) := by
  obtain ⟨_,hρ,_,hp,hx⟩ := residue_lift r hr x
  have hw := S.wide.pre (U.family.hom j) (hi.fppfClosed hc)
  rw [baseMap_comp,unop_comp,Category.assoc]
  have t := S.T.stack_reduced hρ slip_nonneg slip_zero hp ha hi hc hx hw
  change S.T.Shield _ (S.T.stack ⊤ (fun n => S.T.dread S.wide (residue h r X n (resm _ j x))))
  simp_rw [S.T.map_dread hw (U.family.hom j) S.wide rfl] at t
  have e : (fun n => S.T.dread S.wide (residue h r X n (resm _ j x))) =
      fun n => S.T.dread S.wide (resm _ j (residue h r Y n x)) :=
    funext (fun _ => congrArg _ (residue_res ..))
  rw [e]
  exact t

end Scan
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
