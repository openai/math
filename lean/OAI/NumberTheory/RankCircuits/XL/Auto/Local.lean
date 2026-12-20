module

public import OAI.NumberTheory.RankCircuits.XL.Auto.GL2Topology
public import OAI.NumberTheory.RankCircuits.XL.Auto.Residue

/-!
# Local groups of finite-adelic GL₂
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

variable (q : Primes)

/-- Standard maximal compact. -/
abbrev Kq := GL2 ℤ_[q]

/-- Full local group. -/
abbrev Gq := GL2 ℚ_[q]

def kin : Kq q →* Gq q := GL2.map (algebraMap ℤ_[q] ℚ_[q])

@[simp] lemma kin_a (k : Kq q) : (kin q k).a = ↑k.a := rfl
@[simp] lemma kin_b (k : Kq q) : (kin q k).b = ↑k.b := rfl
@[simp] lemma kin_c (k : Kq q) : (kin q k).c = ↑k.c := rfl
@[simp] lemma kin_d (k : Kq q) : (kin q k).d = ↑k.d := rfl

lemma kin_injective : Function.Injective (kin q) :=
  GL2.map_injective _ (fun _ _ h => PadicInt.ext h)

lemma continuous_kin : Continuous (kin q) :=
  GL2.continuous_map PadicInt.isOpenEmbedding_coe.continuous

/-- Embedding on units. -/
def kinUnit : ℤ_[q]ˣ →* ℚ_[q]ˣ :=
  Units.map (algebraMap ℤ_[q] ℚ_[q])

@[simp] lemma val_kinUnit (u : ℤ_[q]ˣ) :
    (kinUnit q u : ℚ_[q]) = (u : ℤ_[q]) := rfl

lemma kinUnit_injective : Function.Injective (kinUnit q) :=
  fun _ _ h => Units.ext (PadicInt.ext (congrArg Units.val h))

@[simp] lemma norm_kinUnit (u : ℤ_[q]ˣ) : ‖(kinUnit q u : ℚ_[q])‖ = 1 :=
  PadicInt.norm_units u

@[simp] lemma det_kin (k : Kq q) :
    (kin q k).det = kinUnit q k.det := GL2.det_map _ _


/-- Integrality criterion. -/
lemma mem_kin_range (g : Gq q) :
    g ∈ (kin q).range ↔
      ‖g.a‖ ≤ 1 ∧ ‖g.b‖ ≤ 1 ∧ ‖g.c‖ ≤ 1 ∧ ‖g.d‖ ≤ 1 ∧
      ‖(g.det : ℚ_[q])‖ = 1 := by
  constructor
  · rintro ⟨k,rfl⟩
    rw [det_kin, norm_kinUnit]
    exact ⟨k.a.property, k.b.property, k.c.property, k.d.property, rfl⟩
  · rintro ⟨ha,hb,hc,hd,he⟩
    exact ⟨⟨⟨_,ha⟩, ⟨_,hb⟩, ⟨_,hc⟩, ⟨_,hd⟩, PadicInt.isUnit_iff.mpr he⟩, rfl⟩

lemma isOpenEmbedding_kin : Topology.IsOpenEmbedding (kin q) := by
  refine ⟨((continuous_kin q).isClosedEmbedding (kin_injective q)).isEmbedding, ?_⟩
  have b : IsOpen {x : ℚ_[q] | ‖x‖ ≤ 1} := by
    simp only [← dist_zero_right]
    exact IsUltrametricDist.isOpen_closedBall 0 one_ne_zero
  have d : IsOpen {x : ℚ_[q] | ‖x‖ = 1} := by
    simp only [← dist_zero_right]
    exact IsUltrametricDist.isOpen_sphere 0 one_ne_zero
  change IsOpen {g | g ∈ (kin q).range}
  simp_rw [mem_kin_range]
  refine (b.preimage GL2.continuous_a).inter ?_
  refine (b.preimage GL2.continuous_b).inter ?_
  refine (b.preimage GL2.continuous_c).inter ?_
  refine (b.preimage GL2.continuous_d).inter ?_
  exact d.preimage (Units.continuous_val.comp GL2.continuous_det)

@[simp] lemma kin_upper (x : ℤ_[q]) :
    kin q (GL2.upper x) = GL2.upper ↑x := GL2.map_upper _ _
@[simp] lemma kin_lower (x : ℤ_[q]) :
    kin q (GL2.lower x) = GL2.lower ↑x := GL2.map_lower _ _

@[simp] lemma kin_turn : kin q GL2.turn = GL2.turn := GL2.map_turn _

@[simp] lemma kin_diagA (u : ℤ_[q]ˣ) :
    kin q (GL2.diagA u) = GL2.diagA (kinUnit q u) := GL2.map_diagA _ _
@[simp] lemma kin_diagD (u : ℤ_[q]ˣ) :
    kin q (GL2.diagD u) = GL2.diagD (kinUnit q u) := GL2.map_diagD _ _
@[simp] lemma kin_scalar (u : ℤ_[q]ˣ) :
    kin q (GL2.scalar u) = GL2.scalar (kinUnit q u) := GL2.map_scalar _ _

/-- Uniformizer as field unit. -/
def uniformizer : ℚ_[q]ˣ :=
  Units.mk0 q.val (by exact_mod_cast q.property.ne_zero)

@[simp] lemma val_uniformizer : (uniformizer q : ℚ_[q]) = q.val := rfl

namespace Kq

variable (n : ℕ)

/-- Matrix residue mod q^n. -/
def res : Kq q →* GL2 (ZMod (q.val ^ n)) := GL2.map (residue q n)

@[simp] lemma res_a (k : Kq q) : (res q n k).a = residue q n k.a := rfl
@[simp] lemma res_b (k : Kq q) : (res q n k).b = residue q n k.b := rfl
@[simp] lemma res_c (k : Kq q) : (res q n k).c = residue q n k.c := rfl
@[simp] lemma res_d (k : Kq q) : (res q n k).d = residue q n k.d := rfl

lemma continuous_res : Continuous (res q n) := GL2.continuous_map (continuous_residue q n)

lemma res_surjective : Function.Surjective (res q n) := by
  intro x
  by_cases hn : n = 0
  · have : Subsingleton (ZMod (q.val ^ n)) := by rw [hn,pow_zero]; infer_instance
    exact ⟨1, by ext <;> exact Subsingleton.elim ..⟩
  obtain ⟨a,ha⟩ := ZMod.ringHom_surjective (residue q n) x.a
  obtain ⟨b,hb⟩ := ZMod.ringHom_surjective (residue q n) x.b
  obtain ⟨c,hc⟩ := ZMod.ringHom_surjective (residue q n) x.c
  obtain ⟨d,hd⟩ := ZMod.ringHom_surjective (residue q n) x.d
  have u : IsUnit (a*d - b*c) := by
    rw [← isUnit_residue q n hn, map_sub, map_mul, map_mul, ha,hb,hc,hd]
    exact x.unit
  exact ⟨⟨a,b,c,d,u⟩, GL2.ext ha hb hc hd⟩

lemma ext_res {x y : Kq q} (h : ∀ n, res q n x = res q n y) : x = y :=
  GL2.ext
    (PadicInt.ext_of_toZModPow.mp fun n => congrArg GL2.a (h n))
    (PadicInt.ext_of_toZModPow.mp fun n => congrArg GL2.b (h n))
    (PadicInt.ext_of_toZModPow.mp fun n => congrArg GL2.c (h n))
    (PadicInt.ext_of_toZModPow.mp fun n => congrArg GL2.d (h n))

end Kq

end OAI.NumberTheory.RankCircuits.XL.Auto
