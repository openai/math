module

public import OAI.NumberTheory.Langlands.RS.EisensteinAPI
public import OAI.NumberTheory.Langlands.UnipPeriodAPI
import OAI.NumberTheory.Langlands.RS.Eis.FlagHeight
import OAI.NumberTheory.Langlands.RS.Eis.Slice
import OAI.NumberTheory.Langlands.RS.Detect
import OAI.NumberTheory.Langlands.AdelicIwasawa
import OAI.NumberTheory.Langlands.MGL.Topology
import OAI.NumberTheory.Langlands.FastGL

/-!
# Nonvanishing via local tests

The cutoffs multiply the unfolded slice, and separate points of
(open cell in) the flag space at each place. Even without compact
support in the restricted product these tests detect any nonzero
slice. We use `zero_of_tests` (Stone–Weierstrass on a cube of test
values).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RS

open _root_.MeasureTheory Filter Topology MGL

namespace Eis

open scoped FastGL

variable {a b n : ℕ} (h : a+b=n)
local notation "s" => Blocks.bin a b h
local notation "P" => Blocks.lower s
variable {F : Type} [Field F] [NumberField F]
local notation "N" => unip n (Adele F)
local notation "G" => MGL n (Adele F)

variable {A : Family n F} {φ : Realization A} {ψ : AddCharacter (Adele F)}

private structure Test (φ : Realization A) (t : G → ℝ) : Prop where
  cont : Continuous t
  left (p : P (Adele F)) (g) : t (p.val * g) = t g
  acts (x : A.Vec) : ∃ y, ∀ g, φ y g = t g * φ x g

private def tests (φ : Realization A) : Submonoid (N → ℝ) where
  carrier := {w | ∃ t, Test h φ t ∧ w = fun u => t u.val}
  one_mem' := ⟨fun _ => 1, ⟨continuous_const, fun _ _ => rfl,
    fun x => ⟨x, fun g => by simp⟩⟩, rfl⟩
  mul_mem' := by
    rintro w w' ⟨t,ht,rfl⟩ ⟨t',ht',rfl⟩
    refine ⟨t*t', ⟨ht.cont.mul ht'.cont, fun p g => ?_, fun x => ?_⟩, rfl⟩
    · simp [ht.left, ht'.left]
    · obtain ⟨y,hy⟩ := ht'.acts x
      obtain ⟨z,hz⟩ := ht.acts y
      exact ⟨z, fun g => by rw [hz, hy, Pi.mul_apply, Complex.ofReal_mul, mul_assoc]⟩

private lemma bounded (t : G → ℝ) (ht : Test h φ t) : ∃ C, ∀ g, ‖t g‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_adelK n F).exists_bound_of_continuousOn ht.cont.continuousOn
  refine ⟨C, fun g => ?_⟩
  obtain ⟨p,k,e⟩ := (s).iwasawa_lower_adel g
  rw [e, ht.left]
  exact hC _ k.prop

variable (cut : HasCutoffs h φ)
include cut

private lemma localize (v : Place F) (U : Set (MGL n v.Comp)) (hu : IsOpen U)
    (hl : ∀ (p : P v.Comp) g, g ∈ U → p.val * g ∈ U) (g : G) (hg : eval v g ∈ U) :
    ∃ t, Test h φ t ∧ t g ≠ 0 ∧ ∀ g', t g' ≠ 0 → eval v g' ∈ U := by
  obtain ⟨t,ct,lt,ht,ne,acts⟩ := cut v U hu hl _ hg
  refine ⟨_, ⟨ct.comp (continuous_eval v), fun p g => ?_, acts⟩, ne, fun g => ht _⟩
  rw [Function.comp_apply, map_mul]
  exact lt ⟨_,(s).mem_lower_iff_eval.mp p.prop v⟩ _

private lemma separate (u z : N) (eq : ∀ t ∈ tests h φ, t u = t z) :
    (u * z⁻¹).val ∈ P (Adele F) := by
  refine (s).mem_lower_iff_eval.mpr fun v => ?_
  by_contra ne
  let U := {g : MGL n v.Comp | g * eval v z.val⁻¹ ∉ P v.Comp}
  have hu : IsOpen U := ((s).isClosed_lower.preimage
    (continuous_id.mul continuous_const)).isOpen_compl
  have hl (p : P v.Comp) g (hg : g ∈ U) : p.val * g ∈ U := by
    intro hpg
    apply hg
    simpa [mul_assoc] using (P v.Comp).mul_mem ((P v.Comp).inv_mem p.prop) hpg
  have hgu : eval v u.val ∈ U := by
    simp only [U, Set.mem_ofPred_eq, ← map_mul]
    exact ne
  obtain ⟨t,ht,tu,supp⟩ := localize h cut v U hu hl _ hgu
  have e : t u.val = t z.val := eq _ ⟨t,ht,rfl⟩
  exact (supp z.val (e ▸ tu)) (by simp)

private lemma find_big (x : A.Vec) (hx : slice h ψ (φ x) 1 ≠ 0) :
    ∃ y, Big h (φ y) ∧ slice h ψ (φ y) 1 ≠ 0 := by
  let v : Place F := Classical.ofNonempty
  let U := {g : MGL n v.Comp | InCell s g}
  have hu : IsOpen U := by
    unfold U InCell plucker
    refine isOpen_ne_fun (Continuous.matrix_det ?_) continuous_const
    exact continuous_matrix fun i j => continuous_entry _ _
  obtain ⟨t,ht,t1,supp⟩ := localize h cut v U hu
    (fun p g => (inCell_lower_mul ..).mpr) 1 (by rw [map_one]; exact inCell_one _)
  obtain ⟨y,e⟩ := ht.acts x
  refine ⟨y, ⟨v, fun g hg => supp _ (fun h0 => hg (by simp [e,h0]))⟩, ?_⟩
  rw [slice_mul h _ ht.left e]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr t1) hx

variable [HaveUnipotentDHaar F]

private lemma detect (hφ : PeriodicSeed (P F) φ) (hψ : ψ.IsGlobal)
    (hz : ∀ y, whittakerCoeff ψ (hφ.sum y) 1 = 0)
    (x : A.Vec) (hx : Big h (φ x)) (L : ℂ →L[ℝ] ℝ) :
    L (slice h ψ (φ x) 1) = 0 := by
  have : (outer h F).IsOpenPosMeasure := qHaar_openPos (levi_closed h) _ _
  refine zero_of_tests (tests h φ) (L.continuous.comp (slice_continuous h hφ hψ x))
    (L.integrable_comp (open_whittaker h hφ hψ hx).1) ?_ ?_ ?_ ?_ 1
  · rintro _ ⟨t,ht,rfl⟩
    exact ht.cont.comp continuous_subtype_val
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨C,b⟩ := bounded h t ht
    exact ⟨C, fun u => b u.val⟩
  · intro u z eq
    have hv := separate h cut u z eq
    have e := slice_inv h hφ hψ x z _ hv
    rw [inv_mul_cancel_right] at e
    exact congrArg L e
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨y,e⟩ := ht.acts x
    have hy : Big h (φ y) := by
      obtain ⟨v,hv⟩ := hx
      exact ⟨v, fun g hg => hv g (fun he => hg (by rw [e, he, mul_zero]))⟩
    obtain ⟨i,eq⟩ := open_whittaker h hφ hψ hy
    have k : ∫ u, L (slice h ψ (φ y) u) ∂(outer h F) = 0 := by
      rw [L.integral_comp_comm i, ← eq, hz, map_zero]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun u => ?_)) k
    rw [slice_mul h _ ht.left e, ← Complex.real_smul, map_smul]
    rfl

omit cut

private lemma result (hφ : PeriodicSeed (P F) φ) :
    IsEisenstein h φ hφ.sum where
  sum x g := (hφ.summable x g).hasSum
  moderate := hφ.sum_moderate
  eigen := hφ.sum_eigen _ _
  restricted := hφ.sum_restricted _
  generic {ψ} hψ cut hn := by
    obtain ⟨x,hx⟩ := hn
    rw [← slice_one] at hx
    obtain ⟨y,hy,ne⟩ := find_big h cut x hx
    by_contra! hz
    have d := detect h cut hφ hψ hz y hy
    exact ne (Complex.ext (d Complex.reCLM) (d Complex.imCLM))

theorem haveEis : HaveEisenstein F where
  exists_eisenstein h _ _ := by
    filter_upwards [seeds F h] with z hz
    intro A φ hg
    exact ⟨_, result h (hz hg)⟩

end Eis

end OAI.NumberTheory.Langlands.RS
