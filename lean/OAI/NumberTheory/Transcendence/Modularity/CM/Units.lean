module

public import OAI.NumberTheory.Transcendence.Modularity.Galois.Coeff
import Mathlib.Algebra.Category.Grp.Injective

import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Units in the p-adic algebraic closure

Divisibility, injectivity and Teichmüller.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CM

open Arith Arith.Local Filter

open IsLocalRing

variable (p : Nat.Primes)

def redUnit : (OBar p)ˣ →ₜ* (kBar p)ˣ :=
  ⟨Units.map (residue _).toMonoidHom, Units.continuous_map (continuous_residue _)⟩

lemma exists_teich :
    ∃ s : (kBar p)ˣ →* (OBar p)ˣ, Function.RightInverse s (redUnit p) := by
  let T (x : (OBar p)ˣ) := ∃ n : ℕ, ¬ p.val ∣ n ∧ x ^ n = 1
  have ex (a : (kBar p)ˣ) : ∃ x, T x ∧ redUnit p x = a := by
    obtain ⟨n,x,hn,hx,he⟩ := exists_teich_res p a.ne_zero
    have hu := isUnit_of_map_unit (residue _) x (he.symm ▸ a.isUnit)
    exact ⟨hu.unit, ⟨n,hn,Units.ext hx⟩, Units.ext he⟩
  have common {x y} (hx : T x) (hy : T y) :
      ∃ n : ℕ, ¬ p.val ∣ n ∧ x ^ n = 1 ∧ y ^ n = 1 := by
    obtain ⟨n,hn,hx⟩ := hx
    obtain ⟨m,hm,hy⟩ := hy
    refine ⟨n*m,by simp [p.2.dvd_mul, hn, hm], ?_, ?_⟩
    · rw [pow_mul, hx, one_pow]
    · rw [mul_comm, pow_mul, hy, one_pow]
  have uniq {x y} (hx : T x) (hy : T y) (he : redUnit p x = redUnit p y) : x = y := by
    obtain ⟨n,hn,hx,hy⟩ := common hx hy
    exact Units.ext (root_of_unity_ext ((isUnit_natCast p _ n).mpr hn)
      (congrArg Units.val hx) (congrArg Units.val hy) (congrArg Units.val he))
  choose s hs he using ex
  refine ⟨MonoidHom.mk' s ?_, he⟩
  intro a b
  obtain ⟨n,hn,ha,hb⟩ := common (hs a) (hs b)
  exact uniq (hs _) ⟨n,hn,by rw [mul_pow,ha,hb,mul_one]⟩ (by simp [he])

def teich : (kBar p)ˣ →ₜ* (OBar p)ˣ :=
  ⟨(exists_teich p).choose, continuous_of_discreteTopology⟩

@[simp] lemma redUnit_teich (a) : redUnit p (teich p a) = a :=
  (exists_teich p).choose_spec a

lemma exists_root (a : (OBar p)ˣ) {n : ℕ} (hn : n ≠ 0) : ∃ y, y ^ n = a := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq a.val.val (Nat.pos_of_ne_zero hn)
  have : ‖y‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg y) hn).mp
    rw [← norm_pow, hy]
    exact isUnit_iff_norm.mp a.isUnit
  let z : OBar p := ⟨y,this.le⟩
  have hu : IsUnit z := isUnit_iff_norm.mpr this
  exact ⟨hu.unit, Units.ext (Subtype.ext hy)⟩

lemma exists_extend {H G : Type*} [CommGroup H] [CommGroup G] (i : H →* G)
    (hi : Function.Injective i) (f : H →* (OBar p)ˣ) :
    ∃ F : G →* (OBar p)ˣ, ∀ x, F (i x) = f x := by
  let : DivisibleBy (Additive (OBar p)ˣ) ℕ :=
    divisibleByOfSMulRightSurj _ _ (fun hn a => exists_root p a.toMul hn)
  let := AddGroup.divisibleByIntOfDivisibleByNat (Additive (OBar p)ˣ)
  obtain ⟨F,hF⟩ := (Module.Baer.of_divisible _).extension_property_addMonoidHom
    (MonoidHom.toAdditive i) hi (MonoidHom.toAdditive f)
  exact ⟨MonoidHom.toAdditive.symm F, DFunLike.congr_fun hF⟩

lemma units_tds : TotallyDisconnectedSpace (OBar p)ˣ where
  isTotallyDisconnected_univ _ _ h _ hx _ hy :=
    Units.ext ((h.image Units.val Units.continuous_val.continuousOn).subsingleton
      (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy))

lemma exists_separator (x : (OBar p)ˣ) (hx : x ≠ 1) :
    ∃ U : Subgroup (OBar p)ˣ, IsOpen (U : Set (OBar p)ˣ) ∧ x ∉ U := by
  let U : Subgroup (OBar p)ˣ :=
    { carrier := {a | ‖a.val - 1‖ < ‖x.val - 1‖}
      one_mem' := by simp [sub_eq_zero, hx]
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred, Units.val_mul] at *
        rw [show a.val * b.val - 1 = (a.val - 1) + a.val * (b.val - 1) by ring]
        apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
        exact max_lt ha ((norm_mul_le ..).trans_lt (by simpa using hb))
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred] at *
        rw [show (a⁻¹).val - 1 = -((a⁻¹).val * (a.val - 1)) by simp [mul_sub], norm_neg]
        exact (norm_mul_le ..).trans_lt (by simpa using ha) }
  exact ⟨U,isOpen_lt (Units.continuous_val.sub continuous_const).norm continuous_const,
    lt_irrefl ‖x.val - 1‖⟩

lemma exists_separator_set (s : Set (OBar p)ˣ) (hs : s.Finite) :
    ∃ U : Subgroup (OBar p)ˣ, IsOpen (U : Set (OBar p)ˣ) ∧
      ∀ x ∈ s, x ∈ U → x = 1 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨⊤,isOpen_univ,by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨U,hU,h⟩ := ih
    by_cases ha : a = 1
    · exact ⟨U,hU,Set.forall_mem_insert.mpr ⟨fun _ => ha,h⟩⟩
    obtain ⟨V,hV,hv⟩ := exists_separator p a ha
    exact ⟨U ⊓ V,hU.inter hV, Set.forall_mem_insert.mpr
      ⟨fun hx => (hv hx.2).elim, fun x hx hu => h x hx hu.1⟩⟩

end OAI.NumberTheory.Transcendence.Modularity.CM
