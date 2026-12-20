module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Adeles

/-!
# Compact matrices and global residues
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

namespace KA

def det : KA →* UnitHat where
  toFun k := fun q => GL2.det (k q)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul ..

@[simp] lemma det_apply (k : KA) (q : Primes) : det k q = (k q).det := rfl

lemma continuous_det : Continuous det :=
  continuous_pi fun q => GL2.continuous_det.comp (continuous_apply q)


def scalar : UnitHat →* KA where
  toFun u := fun q => GL2.scalar (u q)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul ..

@[simp] lemma scalar_apply (u : UnitHat) (q : Primes) :
    scalar u q = GL2.scalar (u q) := rfl

lemma continuous_scalar : Continuous scalar :=
  continuous_pi fun q => GL2.continuous_scalar.comp (continuous_apply q)

@[simp] lemma det_scalar (u : UnitHat) : det (scalar u) = u ^ 2 :=
  funext fun _ => GL2.det_scalar _

def diagA : UnitHat →* KA where
  toFun u := fun q => GL2.diagA (u q)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul ..

@[simp] lemma diagA_apply (u : UnitHat) (q : Primes) :
    diagA u q = GL2.diagA (u q) := rfl

lemma continuous_diagA : Continuous diagA :=
  continuous_pi fun q => GL2.continuous_diagA.comp (continuous_apply q)

@[simp] lemma det_diagA (u : UnitHat) : det (diagA u) = u :=
  funext fun _ => GL2.det_diagA _

def diagD : UnitHat →* KA where
  toFun u := fun q => GL2.diagD (u q)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul ..

@[simp] lemma diagD_apply (u : UnitHat) (q : Primes) :
    diagD u q = GL2.diagD (u q) := rfl

lemma continuous_diagD : Continuous diagD :=
  continuous_pi fun q => GL2.continuous_diagD.comp (continuous_apply q)

@[simp] lemma det_diagD (u : UnitHat) : det (diagD u) = u :=
  funext fun _ => GL2.det_diagD _

/-- The equivalent matrix over the profinite integers. -/
def pack : KA →* GL2 ZHat where
  toFun k := ⟨fun q => (k q).a, fun q => (k q).b, fun q => (k q).c, fun q => (k q).d,
    (UnitHat.val.toHomUnits (det k)).isUnit⟩
  map_one' := by ext <;> rfl
  map_mul' _ _ := by ext <;> simp

@[simp] lemma pack_a (k : KA) (q : Primes) : (pack k).a q = (k q).a := rfl
@[simp] lemma pack_b (k : KA) (q : Primes) : (pack k).b q = (k q).b := rfl
@[simp] lemma pack_c (k : KA) (q : Primes) : (pack k).c q = (k q).c := rfl
@[simp] lemma pack_d (k : KA) (q : Primes) : (pack k).d q = (k q).d := rfl

lemma continuous_pack : Continuous pack := by
  apply GL2.continuous_hom
  · exact continuous_pi fun q => GL2.continuous_a.comp (continuous_apply q)
  · exact continuous_pi fun q => GL2.continuous_b.comp (continuous_apply q)
  · exact continuous_pi fun q => GL2.continuous_c.comp (continuous_apply q)
  · exact continuous_pi fun q => GL2.continuous_d.comp (continuous_apply q)

variable (N : ℕ) [NeZero N]

/-- Global reduction. -/
def res : KA →* GL2 (ZMod N) :=
  (GL2.map (ZHat.res N)).comp pack

lemma continuous_res : Continuous (res N) :=
  (GL2.continuous_map (ZHat.continuous_res N)).comp continuous_pack

lemma res_a (k : KA) : (res N k).a = ZHat.res N (pack k).a := rfl
lemma res_b (k : KA) : (res N k).b = ZHat.res N (pack k).b := rfl
lemma res_c (k : KA) : (res N k).c = ZHat.res N (pack k).c := rfl
lemma res_d (k : KA) : (res N k).d = ZHat.res N (pack k).d := rfl

@[simp] lemma det_res (k : KA) :
    (res N k).det = UnitHat.res N (det k) :=
  Units.ext (by
    change (GL2.det (GL2.map (ZHat.res N) (pack k)) : ZMod N) = _
    rw [GL2.det_map]
    rfl)

lemma cast_res {N M : ℕ} [NeZero N] [NeZero M] (h : M ∣ N) (k : KA) :
    GL2.map (ZMod.castHom h (ZMod M)) (res N k) = res M k := by
  ext <;> simp only [GL2.map_a, GL2.map_b, GL2.map_c, GL2.map_d,
    res_a, res_b, res_c, res_d, ZHat.cast_res h]

lemma res_prime_power (q : Primes) (n : ℕ) (k : KA) :
    res (q.val ^ n) k = Kq.res q n (k q) := by
  ext <;> simp [res_a, res_b, res_c, res_d, ZHat.res_prime_power]

lemma res_prime (q : Primes) (k : KA) :
    res q.val k = GL2.map PadicInt.toZMod (k q) := by
  ext <;> simp [res_a, res_b, res_c, res_d, ZHat.res_prime]

@[simp] lemma cut_res (q : Primes) (k : KA) :
    GL2.map (ZHat.cut N q) (res N k) = Kq.res q (N.factorization q.val) (k q) :=
  (cast_res (Nat.ordProj_dvd _ _) k).trans (res_prime_power q _ k)

lemma cut_ext {x y : GL2 (ZMod N)}
    (h : ∀ q, GL2.map (ZHat.cut N q) x = GL2.map (ZHat.cut N q) y) :
    x = y :=
  GL2.ext
    (ZHat.cut_ext _ fun q => congrArg GL2.a (h q))
    (ZHat.cut_ext _ fun q => congrArg GL2.b (h q))
    (ZHat.cut_ext _ fun q => congrArg GL2.c (h q))
    (ZHat.cut_ext _ fun q => congrArg GL2.d (h q))

lemma res_eq_iff (k j : KA) :
    res N k = res N j ↔ ∀ q, Kq.res q (N.factorization q.val) (k q)
      = Kq.res q (N.factorization q.val) (j q) := by
  simp_rw [← cut_res]
  exact ⟨fun h => by rw [h]; exact fun _ => rfl, cut_ext N⟩

lemma res_surjective : Function.Surjective (res N) := by
  intro x
  choose k hk using fun q => Kq.res_surjective q _ (GL2.map (ZHat.cut N q) x)
  refine ⟨k, cut_ext N fun q => ?_⟩
  rw [cut_res, hk]

lemma ext_res {k j : KA} (h : ∀ (N : ℕ) [NeZero N], res N k = res N j) : k = j :=
  funext fun q => Kq.ext_res q fun n => by rw [← res_prime_power, ← res_prime_power, h]

end KA

end OAI.NumberTheory.RankCircuits.XL.Auto
