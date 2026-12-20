module

public import OAI.NumberTheory.RankCircuits.XL.EC.Mirror
public import OAI.NumberTheory.RankCircuits.XL.North.CyclHat
public import OAI.NumberTheory.RankCircuits.XL.North.Current
public import OAI.NumberTheory.RankCircuits.XL.Large

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open North Auto Filter

def Wheel (n : ℕ) [NeZero n] := (UnitHat.res n).comp cyclHat

namespace Prism

def Colored (x : QB) : Prop :=
  ∃ n : ℕ, ∃ _ : NeZero n, ∀ g : GQ, Wheel n g = 1 → g x = x

variable {x y : QB}

theorem dim {m n : ℕ} [NeZero m] [NeZero n] (d : m ∣ n)
    {g : GQ} (h : Wheel n g = 1) : Wheel m g = 1 := by
  change UnitHat.res n (cyclHat g) = 1 at h
  change UnitHat.res m (cyclHat g) = 1
  rw [← UnitHat.cast_res d,h,map_one]

theorem blend {z : QB} (hx : Colored x) (hy : Colored y)
    (h : ∀ g : GQ, g x = x → g y = y → g z = z) : Colored z := by
  obtain ⟨m,_,u⟩ := hx
  obtain ⟨n,_,v⟩ := hy
  exact ⟨m*n, inferInstance, fun g hg =>
    h g (u g (dim (dvd_mul_right m n) hg)) (v g (dim (dvd_mul_left n m) hg))⟩

def rainbow : Subfield QB where
  carrier := {x | Colored x}
  zero_mem' := ⟨1, inferInstance, fun _ _ => map_zero _⟩
  one_mem' := ⟨1, inferInstance, fun _ _ => map_one _⟩
  add_mem' hx hy := blend hx hy fun g i j => by rw [map_add,i,j]
  mul_mem' hx hy := blend hx hy fun g i j => by rw [map_mul,i,j]
  neg_mem' hx := blend hx hx fun g i _ => by rw [map_neg,i]
  inv_mem' _ hx := blend hx hx fun g i _ => by rw [map_inv₀,i]

theorem lights : Lights rainbow := by
  intro n hn
  have hz : Colored (zeta n) := by
    let : NeZero n := ⟨hn⟩
    refine ⟨n, inferInstance, fun g (hg : UnitHat.res n (cyclHat g) = 1) => ?_⟩
    rw [cyclHat_zeta,hg,Units.val_one,root_one (primitive_zeta hn).pow_eq_one]
  exact ⟨⟨_, hz⟩, IsPrimitiveRoot.of_map_of_injective (f := rainbow.subtype)
    (primitive_zeta hn) rainbow.subtype.injective⟩

theorem frobWheel (n : ℕ) [NeZero n] (q : Nat.Primes) (hq : n < q.val) :
    (Wheel n (loc q (frob q)) : ZMod n) = q.val := by
  have hn := NeZero.ne n
  apply cyclHat_exponent
  rw [root_nat (primitive_zeta hn).pow_eq_one]
  apply (via q).injective
  rw [via_loc,map_pow]
  exact (froben_frob q).root_action (via_primitive q hn).pow_eq_one
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) hq)

end Prism

theorem turnVane (d : ℚ) (hd : d ≠ 0) :
    ∃ z : QB, z ^ 2 = d ∧ ∃ (n : ℕ) (_ : NeZero n) (χ : MulChar (ZMod n) ℤ),
      ∀ᶠ q : Nat.Primes in cofinite, loc q (frob q) z = χ q.val * z := by
  obtain ⟨u,hu⟩ := Prism.lights.sqrt d
  let z : QB := Prism.rainbow.subtype u
  have hz : z ^ 2 = d := by rw [← map_pow,hu,map_ratCast]
  have hnz : z ≠ 0 := fun eq => hd <| Rat.cast_eq_zero.mp <| hz.symm.trans (by rw [eq]; simp)
  have aux (g : GQ) : ∃ a : ℤˣ, g z = a.val * z := by
    have : g z ^ 2 = z ^ 2 := by rw [← map_pow,hz,map_ratCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h|h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  choose a ha using aux
  have inj : Function.Injective (fun i : ℤˣ => i.val * z) := fun _ _ eq =>
    Units.ext (Int.cast_injective (mul_right_cancel₀ hnz eq))
  let s : GQ →* ℤˣ :=
    { toFun := a
      map_one' := inj (by dsimp; rw [← ha]; simp)
      map_mul' := fun g h => inj (by
        dsimp
        rw [← ha, AlgEquiv.mul_apply, ha, map_mul, map_intCast, ha, Int.cast_mul]
        ring) }
  obtain ⟨n,_,f⟩ : Prism.Colored z := u.prop
  have ker : (Wheel n).ker ≤ s.ker := by
    intro g hg
    change a g = 1
    apply inj
    dsimp
    rw [← ha,f g hg]; simp
  let e := (Wheel n).liftOfSurjective (G₃ := ℤˣ) surjective_cyclHat_res
  obtain ⟨ψ,hψ⟩ := e.symm.surjective ⟨s,ker⟩
  have lift (g : GQ) : ψ (Wheel n g) = a g :=
    congrArg (fun t => t.val g) hψ
  refine ⟨z,hz,n,inferInstance,MulChar.ofUnitHom ψ,?_⟩
  filter_upwards [large_val n] with q hq
  rw [← Prism.frobWheel n q hq, MulChar.ofUnitHom_coe,lift]
  exact ha _
