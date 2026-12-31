module

public import OAI.NumberTheory.Langlands.AG.HeightBasic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import OAI.NumberTheory.Langlands.AG.Ops
import OAI.NumberTheory.Langlands.AG.QC.Sec.Functions

/-!
# Height of a weighted list

Clear denominators to get a listed height from a finite list of functions
(including the parameter), each with a positive rational weight.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark
open AG

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {ι : Type} {t : Parameter G}

structure Glint (t : Parameter G) (ι : Type) where
  s : ι → (QC.unit X).Sec
  w : ι → ℝ
  pos (i) : 0 < w i
  rat (i) : ∃ q : ℚ, w i = q
  param : ∃ i, ∀ (A) (x : X A), (s i).eval x = t.val x

namespace Glint
variable (g : Glint t ι)

def Ok (V : ValEnv k) (x : X V.R) (i : ι) : Prop :=
  ((g.s i).eval x : V.R) ≠ 0

def val (V : ValEnv k) (x : X V.R) (i : ι) : ℝ :=
  g.w i * V.val (V.ι ((g.s i).eval x))

def height : VHeight t := fun V x =>
  sInf (g.val V x.1 '' { i | g.Ok V x.1 i })

variable [Finite ι] {V : ValEnv k} {x : X V.R} {hx : t.val x ≠ 0}

lemma upper {i} (h : g.Ok V x i) : g.height V ⟨x,hx⟩ ≤ g.val V x i :=
  csInf_le ((Set.toFinite _).image _).bddBelow ⟨_,h,rfl⟩

lemma hits : ∃ i, g.Ok V x i ∧ g.val V x i = g.height V ⟨x,hx⟩ := by
  obtain ⟨i,hi⟩ := g.param
  have ok : g.Ok V x i := by unfold Ok; rw [hi]; exact hx
  exact Set.Nonempty.csInf_mem (s := g.val V x '' {i | g.Ok V x i}) ⟨_, i,ok,rfl⟩
     ((Set.toFinite { i | g.Ok V x i }).image (g.val V x))

lemma le_iff {r : ℝ} :
    r ≤ g.height V ⟨x,hx⟩ ↔ ∀ i, g.Ok V x i → r ≤ g.val V x i := by
  obtain ⟨i,h,e⟩ := g.hits (hx := hx)
  exact ⟨fun b _ k => b.trans (g.upper k), fun b => (b i h).trans_eq e⟩

lemma nonneg : 0 ≤ g.height :=
  fun _ _ => g.le_iff.mpr fun _ h =>
    mul_nonneg (g.pos _).le (ValEnv.val_nonneg _ (ValEnv.ι_eq_zero _ |>.not.mpr h))

lemma regular : g.height.Regular where
  unit {A} x hx h := by
    obtain ⟨i,hi⟩ := g.param
    have ok : g.Ok A x i := by unfold Ok; rw [hi]; exact hx
    refine le_antisymm ((g.upper ok).trans_eq ?_) (g.nonneg _ _)
    rw [val,hi,A.val_isUnit h,mul_zero]
  ext {A B} e x hx hx' := by
    let y := X.map e.r x
    have im i : B.ι ((g.s i).eval y) = e.j (A.ι ((g.s i).eval x)) := by
      rw [← e.comm]
      exact congrArg B.ι ((g.s i).naturality_unit e.r rfl).symm
    have ok i : g.Ok B y i ↔ g.Ok A x i := by
      rw [Ok, Ne, ← B.ι_eq_zero.not, im, ← map_zero e.j.hom]
      exact e.j.hom.injective.ne_iff.trans A.ι_eq_zero.not
    have l (r) : r ≤ g.height B ⟨y,hx'⟩ ↔ r ≤ g.height A ⟨x,hx⟩ := by
      simp only [g.le_iff,ok]
      exact forall_congr' fun i => forall_congr' fun h => by
        rw [val,im,e.val (A.ι_eq_zero.not.mpr h),val]
    exact le_antisymm ((l _).mpr le_rfl) ((l _).mp le_rfl)

lemma denom : ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ n : ℕ, d * g.w i = n := by
  classical
  let := Fintype.ofFinite ι
  choose q hq using g.rat
  refine ⟨∏ i, (q i).den, Finset.prod_pos (fun _ _ => Rat.den_pos _), fun i => ?_⟩
  obtain ⟨z,hz⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  have hp : 0 < q i := by exact_mod_cast ((hq i) ▸ g.pos i)
  refine ⟨z * (q i).num.toNat, ?_⟩
  have h : (q i).den * q i = (q i).num.toNat := by
    rw [Rat.den_mul_eq_num,← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hp.le)]
  rw [hz, Nat.cast_mul, mul_comm _ (z : ℝ), mul_assoc, hq, Nat.cast_mul]
  congr 1
  exact_mod_cast h

private lemma pow (V : ValEnv k) {z : V.R} (hz : z ≠ 0) (n : ℕ) :
    V.val (V.ι (z ^ n)) = n * V.val (V.ι z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,V.ι_mul,V.val_mul (V.ι_eq_zero.not.mpr (pow_ne_zero _ hz))
      (V.ι_eq_zero.not.mpr hz),ih,Nat.cast_succ,add_mul,one_mul]

lemma verdant : g.height.Verdant := by
  obtain ⟨d,hd,hn⟩ := g.denom
  have dp : 0 < (d : ℝ) := by positivity
  choose n hn using hn
  have np i : 0 < n i := by
    exact_mod_cast (mul_pos dp (g.pos i)).trans_eq (hn i)
  let u i := g.s i ^ n i
  apply VHeight.Listed.verdant _ g.regular
  refine ⟨d,0,hd,?_⟩
  rw [zero_smul,add_zero]
  refine ⟨ι,inferInstance,u,fun V x hx => ?_⟩
  change VHeight.MinVal V _ (d • g.height V ⟨x,hx⟩)
  rw [nsmul_eq_mul]
  have nz i : ((u i).eval x : V.R) ≠ 0 ↔ g.Ok V x i := by
    rw [show u i = g.s i ^ n i from rfl, QC.Sec.eval_pow]
    exact (pow_eq_zero_iff (np i).ne').not
  have e i (hi : g.Ok V x i) :
      V.val (V.ι ((u i).eval x)) = d * g.val V x i := by
    rw [show u i = g.s i ^ n i from rfl,QC.Sec.eval_pow,pow V hi,val,← hn,mul_assoc]
  obtain ⟨i,hi,eq⟩ := g.hits (hx := hx)
  refine ⟨fun j hj => ?_, i,(nz i).mpr hi,by rw [e i hi,eq]⟩
  rw [e j ((nz j).mp hj)]
  exact mul_le_mul_of_nonneg_left (g.upper ((nz j).mp hj)) dp.le

end Glint
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark
