module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Rack

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

variable {P} {ι : Type} [Fintype ι]
    (A B : Matrix ι ι P.F)

lemma penNib_mul : penNib (A*B) = (penNib A).comp (penNib B) :=
  LinearMap.ext (fun x => (Matrix.mulVec_mulVec x A B).symm)

lemma penNib_add : penNib (A+B) = penNib A + penNib B :=
  LinearMap.ext (Matrix.add_mulVec A B)

lemma penNib_sub : penNib (A-B) = penNib A - penNib B :=
  LinearMap.ext (Matrix.sub_mulVec A B)

lemma penNib_smul (a : P.F) : penNib (a • A) = a • penNib A :=
  LinearMap.ext (fun _ => Matrix.smul_mulVec ..)

lemma penNib_one [DecidableEq ι] : penNib (1 : Matrix ι ι P.F) = .id :=
  LinearMap.ext Matrix.one_mulVec

variable (P)
def float (A : Matrix ι ι K) : Matrix ι ι P.F := A.map P.κ


lemma float_mul (A B : Matrix ι ι K) : P.float (A*B) = P.float A * P.float B :=
  Matrix.map_mul

omit [Fintype ι] in
lemma float_one [DecidableEq ι] : P.float (1 : Matrix ι ι K) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

def mast (q : Nat.Primes) (e : ℤ) : P.Fˣ :=
  ((P.κ.isUnit_map (isUnit_iff_ne_zero.mpr
    (show (q.val : K)^e ≠ 0 from zpow_ne_zero _ (by exact_mod_cast q.prop.ne_zero))))).unit

lemma mast_val (q e) : (P.mast q e : P.F) = P.κ ((q.val:K)^e) := rfl

omit [Fintype ι] in
lemma float_pow [DecidableEq ι] (q : Nat.Primes) (e : ℤ) :
    P.float ((q.val:K)^e • (1 : Matrix ι ι K)) =
      (P.mast q e : P.F) • (1 : Matrix ι ι P.F) := by
  rw [← P.float_one,mast_val]
  ext i j; exact map_mul P.κ _ _

lemma mast_add (q e f) : P.mast q (e+f) = P.mast q e * P.mast q f := by
  apply Units.ext
  simp [mast_val,zpow_add₀ (by exact_mod_cast q.prop.ne_zero : (q.val:K) ≠ 0)]



lemma mast_as (q e) (u : P.Fˣ) (h : (u : P.F) = q.val) : P.mast q e = u ^ e := by
  let f : ℤ →+ Additive P.Fˣ :=
    AddMonoidHom.mk' (fun e => Additive.ofMul (P.mast q e)) (fun e n => P.mast_add q e n)
  have l : P.mast q e = P.mast q 1 ^ e := by
    have m := map_zsmul f e 1
    rw [zsmul_eq_mul,mul_one,Int.cast_id] at m
    exact m
  rw [l,show P.mast q 1 = u by apply Units.ext; simp [mast_val,h]]

lemma mast_p (e) : P.mast p e = P.pp ^ e :=
  P.mast_as p e P.pp (by simp [pp_val,pi])

lemma mast_off {q} (hq : q ≠ p) (e) (L : P.Lattice) :
    P.mast q e ◉ L = L := by
  have unit : IsUnit (q.val : P.T) := by
    have h := P.nat_unit q.val
      ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).not.mpr (fun e => hq (Subtype.ext e.symm)))
    simpa using h.map (Over.ofL K)
  rw [P.mast_as q e (Units.map P.ι.toMonoidHom unit.unit) (by simp), ← map_zpow]

  generalize unit.unit ^ e = b
  let g := Units.map P.ι.toMonoidHom
  change g b ◉ L = L
  refine le_antisymm (scale_ι (b : P.T) L) ?_
  rw [← shift_le_shift ((g b)⁻¹),shift_inv, ← map_inv]
  exact scale_ι ((b⁻¹ : P.Tˣ) : P.T) L

end OAI.NumberTheory.RankCircuits.WPrism
