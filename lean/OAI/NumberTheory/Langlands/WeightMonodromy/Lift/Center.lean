module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Family.FamilyTilt
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Twist
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Narrow
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Frob
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# Good recentering

A sufficiently narrow family of twists can be brought close to the identity
by precomposition with Galois twists. We choose these corrections from a
finite set with selectors in the given function algebra.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Filter Topology Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

namespace Family

variable {Y : Type} (S : Family p Y) {ι : Type}

/-- Partition with good selectors. -/
def Part (key : Y → ι) : Prop :=
  ∀ i, (fun y => if key y = i then 1 else 0) ∈ S.sub

variable {S}

lemma Part.combo [Finite ι] {key : Y → ι} (hk : S.Part key) (f : ι → Y → Cp p)
    (hf : ∀ i, f i ∈ S.sub) : (fun y => f (key y) y) ∈ S.sub := by
  let := Fintype.ofFinite ι
  have e : (fun y => f (key y) y) =
      ∑ i, (fun y => if key y = i then (1 : Cp p) else 0) * f i := by
    ext y
    simp
  rw [e]
  exact S.sub.sum_mem fun i _ => S.sub.mul_mem (hk i) (hf i)

private lemma part_of_close (key : Y → ι) (f : ι → Y → Cp p)
    (hf : ∀ i, f i ∈ S.sub)
    (hd : ∀ y i, dist (if key y = i then 1 else 0) (f i y) ≤ radius p 1) :
    S.Part key := by
  intro i
  refine S.closed _ fun ε he => ?_
  obtain ⟨n, hn⟩ := (radius_small p 1 he).exists
  rw [one_mul] at hn
  refine ⟨_, S.sub.pow_mem (hf i) (p^n), fun y => ?_⟩
  have h := frob_close (by split <;> simp) (hd y i) n
  have hp := pow_ne_zero n (Fact.out : p.Prime).ne_zero
  simp only [apply_ite (· ^ (p ^ n)), one_pow, zero_pow hp] at h
  exact h.trans ((radius_strictAnti p (Nat.lt_succ_self n)).trans hn).le

lemma eval_mem [S.Full] (P : (Cp p)[X]) {f : Y → Cp p} (hf : f ∈ S.sub) :
    (fun y => P.eval (f y)) ∈ S.sub := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [eval_add]
    exact S.sub.add_mem hP hQ
  | monomial n a =>
    simp only [eval_monomial]
    exact S.sub.mul_mem (Full.const_mem a) (S.sub.pow_mem hf n)

end Family

namespace Twist

local notation "K" => Tilt p (Cp p)

/-- A centering of a family of twists into a given set. -/
structure Center {Y : Type} (S : Family p Y) (g : Y → Twist p) (U : Set (Twist p)) where
  Key : Type
  [finite : Finite Key]
  key : Y → Key
  correction : Key → Gp p
  part : S.Part key
  mem y : g y * gal (correction (key y)) ∈ U

attribute [instance] Center.finite

section
variable {Y : Type} {S : Family p Y} {g : Y → Twist p} {U}
  (b : Center S g U)

def Center.σ (y : Y) : Gp p := b.correction (b.key y)
def Center.action (y : Y) := g y * gal (b.σ y)

lemma Center.good (hg : S.FlatGood (fun y => (g y).hom)) :
    S.FlatGood (fun y => (b.action y).hom) := by
  intro x
  exact b.part.combo (fun i y => ((g y).hom (b.correction i • x)).sharp) (fun _ => hg _)

end

private lemma stabilizer {U : Set (Twist p)} (hU : U ∈ 𝓝 1) :
    ∃ x : Cp p, (Set.range fun g : Gp p => g • x).Finite ∧
      ∀ g, g • x = x → gal g ∈ U := by
  have h : gal ⁻¹' U ∈ 𝓝 1 := continuous_gal.continuousAt.preimage_mem_nhds
    (by rwa [map_one])
  obtain ⟨E, hfin, hE⟩ := (krullTopology_mem_nhds_one_iff ..).mp h
  let b := Field.powerBasisOfFiniteOfSeparable ℚ_[p] E
  let x : QpBar p := b.gen
  let P := minpoly ℚ_[p] x
  let i := algebraMap (QpBar p) (Cp p)
  refine ⟨i x, ((P.rootSet_finite (QpBar p)).image i).subset ?_, fun g e => ?_⟩
  · rintro _ ⟨g, rfl⟩
    refine ⟨g x, mem_rootSet.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩,
      (Cp.smul_algebraMap ..).symm⟩
    rw [aeval_algHom_apply, show aeval x P = 0 from minpoly.aeval .., map_zero]
  · have he : g.toAlgHom.comp E.val = E.val :=
      b.algHom_ext (i.injective ((Cp.smul_algebraMap p g x).symm.trans e))
    exact hE ((E.mem_fixingSubgroup_iff g).mpr (fun y hy => DFunLike.congr_fun he ⟨y, hy⟩))

open ArithmeticGeometry.Langlands.FF

lemma center [Theory] [Theta] [TLaws] {U : Set (Twist p)} (hU : U ∈ 𝓝 1) :
    ∃ r > (0 : ℝ),
      ∀ {Y : Type} (S : Family p Y) [S.Full] (g : Y → Twist p),
        S.FlatGood (fun y => (g y).hom) →
        (∀ y, (g y).width ≤ r) → Nonempty (Center S g U) := by
  obtain ⟨V, hV, hopen, h1⟩ := mem_nhds_iff.mp hU
  obtain ⟨x, hfin, hx⟩ := stabilizer (hopen.mem_nhds h1)
  let s := hfin.toFinset
  choose τ ht using fun i : s => hfin.mem_toFinset.mp i.property
  dsimp only at ht
  choose v hv using fun i : s => exists_tilt_val i.val
  let ind (z : Cp p) : Cp p := if z = x then 1 else 0
  let P := Lagrange.interpolate s id ind
  let f (i : s) (g : Twist p) := P.eval (g.hom (v i)).sharp
  have test (σ : Gp p) :
      ∀ᶠ g in 𝓝 (gal σ), ∃ i, g * gal (τ i) ∈ U ∧
        ∀ j, dist (if i = j then 1 else 0) (f j g) ≤ radius p 1 := by
    let i : s := ⟨σ⁻¹ • x, hfin.mem_toFinset.mpr ⟨_, rfl⟩⟩
    have hm : gal σ * gal (τ i) ∈ V := by
      rw [← map_mul]
      exact hx _ (by rw [mul_smul, ht]; exact smul_inv_smul ..)
    have e (j : s) : f j (gal σ) = if i = j then 1 else 0 := by
      have hz : σ • j.val ∈ s :=
        hfin.mem_toFinset.mpr ⟨σ * τ j, by simp only [mul_smul, ht]⟩
      simp only [f, gal_hom, Tilt.sharp_smul, hv]
      have eq : P.eval (σ • j.val) = ind (σ • j.val) :=
        Lagrange.eval_interpolate_at_node (s := s) (v := id) (i := σ • j.val) ind
          (Set.injOn_id _) hz
      have ee : σ • j.val = x ↔ i = j := by
        rw [eq_comm, ← inv_smul_eq_iff]
        exact Subtype.val_inj (a := i) (b := j)
      rw [eq]
      simp only [ind, ee]
    have hd (j : s) :
        ∀ᶠ g in 𝓝 (gal σ), dist (if i = j then 1 else 0) (f j g) ≤ radius p 1 := by
      have cont : Continuous (f j) :=
        P.continuous.comp (Tilt.continuous_sharp.comp (continuous_hom _))
      rw [← e j]
      filter_upwards [Metric.tendsto_nhds.mp (cont.tendsto (gal σ)) _ (radius_pos p 1)] with _ h
      exact (dist_comm ..).trans_le h.le
    filter_upwards [(tendsto_id.mul_const _).eventually (hopen.mem_nhds hm),
      eventually_all.mpr hd] with _ hg hg'
    exact ⟨i, hV hg, hg'⟩
  obtain ⟨r, hr, ht⟩ := narrow test
  refine ⟨r, hr, ?_⟩
  intro Y S _ g hg hw
  choose key hm hd using fun y => ht (g y) (hw y)
  exact ⟨{ Key := s
           key := key
           correction := τ
           mem := hm
           part := Family.part_of_close _ _ (fun j => Family.eval_mem P (hg (v j)))
             (by
               intro y i
               by_cases e : key y = i <;> simpa [e, f] using hd y i) }⟩

end Twist
end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
