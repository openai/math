module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Rotor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

/-- Any family of lifts with the desired gauge fixings. -/
structure Crew {E : Face p} (R : Rotor E) (ι : Type) where
  z : ι → Lifting E.r
  pinned_hi (k) : (z k).rho (tau p) 0 1 = 0
  pinned_lo (k) : (z k).rho (tau p) 1 0 = 0
  frozen {i} : R.Ice i → ∀ k, (z k).rho (R.up i) 0 1 =
    ink p (R.block i * E.βz (R.up i))

namespace Crew
variable {E : Face p} {R : Rotor E} {ι : Type} (S : Crew R ι)

def pull {ι' : Type} (u : ι' → ι) : Crew R ι' where
  z := S.z ∘ u
  pinned_hi _ := S.pinned_hi _
  pinned_lo _ := S.pinned_lo _
  frozen h _ := S.frozen h _

def raw (g : G p) (i j : Fin 2) : ι → QL p :=
  fun k => (S.z k).rho g i j

lemma raw_cont (i j) : Continuous (fun g => S.raw g i j) :=
  continuous_pi fun k => (S.z k).continuous.matrix_elem i j

lemma raw_mul (g h i j) :
    S.raw (g*h) i j = S.raw g i 0 * S.raw h 0 j + S.raw g i 1 * S.raw h 1 j := by
  funext k
  rw [raw,map_mul,mm]
  rfl

lemma raw_reduce (g i j k) : Reduces (S.raw g i j k) (E.r.rho g i j) :=
  (S.z k).reduction g i j

def west (g : G p) (i : Fin 2) := E.αz g⁻¹ • S.raw g i 0
def east (g : G p) (i : Fin 2) := E.βz g⁻¹ • S.raw g i 1

lemma raw_w (g i) : S.raw g i 0 = E.αz g • S.west g i := by
  rw [west,smul_smul,char_cancel,one_smul]

lemma raw_e (g i) : S.raw g i 1 = E.βz g • S.east g i := by
  rw [east,smul_smul,char_cancel,one_smul]

private lemma twist (a b : ℤ_[p]) (x y : ι → QL p) :
    a • ((b • x) * y) = (b*a) • (x*y) := by rw [smul_mul_assoc,smul_smul,mul_comm a]

lemma west_mul (g h i) : S.west (g*h) i =
    S.west g i * S.west h 0 + E.sink g • (S.east g i * S.west h 1) := by
  rw [west,mul_inv_rev,map_mul,mul_comm (E.αz _),mul_smul,
    raw_mul,smul_add, ← mul_smul_comm, ← mul_smul_comm,
    raw_w S g,raw_e S g,smul_add,twist,twist,char_cancel,one_smul]
  rfl

lemma east_mul (g h i) : S.east (g*h) i =
    E.rise g • (S.west g i * S.east h 0) + S.east g i * S.east h 1 := by
  rw [east,mul_inv_rev,map_mul,mul_comm (E.βz _),mul_smul,
    raw_mul,smul_add, ← mul_smul_comm, ← mul_smul_comm,
    raw_w S g,raw_e S g,smul_add,twist,twist,char_cancel,one_smul]
  rfl

lemma raw_det (g) :
    S.raw g 0 0 * S.raw g 1 1 - S.raw g 0 1 * S.raw g 1 0 =
      algebraMap ℤ_[p] (ι → QL p) (χ p g) := by
  funext k
  exact (Matrix.det_fin_two ((S.z k).rho g)).symm.trans ((S.z k).det _)

lemma aligned_det (g) :
    S.west g 0 * S.east g 1 - S.east g 0 * S.west g 1 = 1 := by
  unfold west east
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,E.pairz,
    mul_smul_comm,smul_mul_assoc,smul_smul,E.pairz,
    ← smul_sub,raw_det,Algebra.smul_def, ← map_mul,char_cancel',map_one]

def a (g : G p) := S.west g 0 - 1
def b (g : G p) := S.east g 0
def c (g : G p) := S.west g 1
def e (g : G p) := S.east g 1 - 1

lemma plus_a (g) : S.west g 0 = S.a g + 1 := by rw [a,sub_add_cancel]
lemma plus_e (g) : S.east g 1 = S.e g + 1 := by rw [e,sub_add_cancel]

lemma a_law (g h) : diff 1 S.a g h = S.a g * S.a h + E.sink g • (S.b g * S.c h) := by
  rw [diff_one,a,west_mul,plus_a,plus_a,b,c,add_mul,mul_add,mul_one,one_mul]
  abel

lemma b_law (g h) : diff E.rise S.b g h =
    S.b g * S.e h + E.rise g • (S.b h * S.a g) := by
  rw [diff]
  unfold b
  rw [east_mul,plus_a,plus_e,add_mul,one_mul,smul_add,mul_add,mul_one,mul_comm (S.a g)]
  abel

lemma c_law (g h) : diff E.sink S.c g h =
    S.c g * S.a h + E.sink g • (S.c h * S.e g) := by
  rw [diff]
  unfold c
  rw [west_mul,plus_a,plus_e,mul_add,mul_one,add_mul,one_mul,smul_add,mul_comm (S.e g)]
  abel

lemma det (g) : S.e g + S.a g = S.b g * S.c g - S.a g * S.e g := by
  have h := S.aligned_det g
  rw [plus_a,plus_e,sub_eq_iff_eq_add,add_comm 1, ← sub_eq_iff_eq_add] at h
  rw [b,c, ← h]
  ring

lemma pin_b : S.b (tau p) = 0 := by
  rw [b,east,show S.raw (tau p) 0 1 = 0 from funext S.pinned_hi,smul_zero]

lemma pin_c : S.c (tau p) = 0 := by
  rw [c,west,show S.raw (tau p) 1 0 = 0 from funext S.pinned_lo,smul_zero]

lemma ice_b {i} (h : R.Ice i) :
    S.b (R.up i) = algebraMap ℤ_[p] (ι → QL p) (R.block i) := by
  rw [b,east,show S.raw (R.up i) 0 1 = algebraMap ℤ_[p] _ (R.block i * E.βz (R.up i))
      from funext (S.frozen h),
    Algebra.smul_def, ← map_mul,mul_left_comm,char_cancel',mul_one]

lemma b_one : S.b 1 = 0 := by
  have h : S.raw 1 0 1 = 0 := by funext k; rw [raw,map_one]; rfl
  rw [b,east,h,smul_zero]

lemma c_one : S.c 1 = 0 := by
  have h : S.raw 1 1 0 = 0 := by funext k; rw [raw,map_one]; rfl
  rw [c,west,h,smul_zero]

lemma ct_a : Continuous S.a :=
  ((rev_cont E.ctαz).smul (S.raw_cont 0 0)).sub continuous_const

lemma ct_b : Continuous S.b := (rev_cont E.ctβz).smul (S.raw_cont 0 1)
lemma ct_c : Continuous S.c := (rev_cont E.ctαz).smul (S.raw_cont 1 0)

lemma red_a (g k) : Reduces (S.a g k) 0 := by
  have h := ((ink_reduces_iff.mpr (E.redα g⁻¹)).mul (S.raw_reduce g 0 0 k)).sub Reduces.one
  rw [show E.r.rho g 0 0 = E.α g from rfl,char_cancel',sub_self] at h
  rw [a,west,Algebra.smul_def]
  exact h

lemma red_b (g k) : Reduces (S.b g k) (E.run g) := by
  rw [b,east,Algebra.smul_def,Face.run,mul_comm (E.r.rho _ _ _)]
  exact (ink_reduces_iff.mpr (E.redβ _)).mul (S.raw_reduce ..)

lemma red_c (g k) : Reduces (S.c g k) 0 := by
  have h := (ink_reduces_iff.mpr (E.redα g⁻¹)).mul (S.raw_reduce g 1 0 k)
  rw [E.upper,mul_zero] at h
  rw [c,west,Algebra.smul_def]
  exact h

lemma red_e (g k) : Reduces (S.e g k) 0 := by
  have h := ((ink_reduces_iff.mpr (E.redβ g⁻¹)).mul (S.raw_reduce g 1 1 k)).sub Reduces.one
  rw [show E.r.rho g 1 1 = E.β g from rfl,char_cancel',sub_self] at h
  rw [e,east,Algebra.smul_def]
  exact h

lemma pool_a (g) : S.a g ∈ pool S.z :=
  (pool S.z).sub_mem ((pool S.z).smul_mem (pool_in S.z g 0 0) _) (one_mem _)
lemma pool_b (g) : S.b g ∈ pool S.z :=
  (pool S.z).smul_mem (pool_in S.z g 0 1) _
lemma pool_c (g) : S.c g ∈ pool S.z :=
  (pool S.z).smul_mem (pool_in S.z g 1 0) _
lemma pool_e (g) : S.e g ∈ pool S.z :=
  (pool S.z).sub_mem ((pool S.z).smul_mem (pool_in S.z g 1 1) _) (one_mem _)

lemma entries (P : Subalgebra ℤ_[p] (ι → QL p))
    (ha : ∀ g, S.a g ∈ P) (hb : ∀ g, S.b g ∈ P) (hc : ∀ g, S.c g ∈ P)
    (he : ∀ g, S.e g ∈ P) : EntriesIn P S.z := by
  intro g
  refine Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨?_,?_⟩,Fin.forall_fin_two.mpr ⟨?_,?_⟩⟩ <;>
    change S.raw _ _ _ ∈ P
  · rw [raw_w,plus_a]; exact P.smul_mem (add_mem (ha _) (one_mem _)) _
  · rw [raw_e]; exact P.smul_mem (hb _) _
  · rw [raw_w]; exact P.smul_mem (hc _) _
  · rw [raw_e,plus_e]; exact P.smul_mem (add_mem (he _) (one_mem _)) _

def x (i : Idx) := S.a (R.flat i)
def y (i : Idx) := S.b (R.up i)
def w (i : Idx) := S.c (R.down i)

end Crew
end OAI.NumberTheory.RankCircuits.XL.Pit
