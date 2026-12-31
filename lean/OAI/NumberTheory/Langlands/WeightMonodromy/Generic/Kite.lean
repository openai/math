module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Canvas
public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Shear
public import OAI.NumberTheory.Langlands.Tile.Peek
public import OAI.NumberTheory.Langlands.Tile.Erase

/-!
# Bounded shear movement for tiles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open ArithmeticGeometry.Langlands LinearAlgebra.Langlands SetTheory.Langlands

open Tile Word Real _root_.NumberField

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

def rope (c : Codec E K) := c.carryBound c.C * c.carry + 1

abbrev Blot (c : Codec E K) := Fin (2*rope c)

instance (c : Codec E K) : NeZero (2*rope c) := ⟨by unfold rope; omega⟩

variable {ι : Type} [Fintype ι] {x y n : ℕ} {c : Codec E K}

theorem Brief.cell {b r : ι → Word K n} (h : Brief c x y (r ⬝ᵥ b))
    (lx : x ≤ n) (ly : y ≤ n)
    (hb : PrimitiveVec ((word c lx).top ∘ b)) (a) :
    ((word c ly).peeks r '' ((word c lx).erase Unit b).part.cell a).ncard ≤ rope c := by
  obtain ⟨t,dt,ht⟩ := h
  rw [erase_eq _ _ hb]
  let e := (word c lx).expose Unit hb
  let S := e.erase.part.cell a
  let m := r ⬝ᵥ (a - e.plug (e.tap a)) ()
  let f (v : S) := c.τ (e.tap v () ) * t
  have hf (v : S) : house (f v : E) ≤ c.C * c.base^y := by
    refine (house_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (c.house_τ _)
      (house_nonneg _)).trans ?_)
    rw [mul_assoc,mul_comm (c.base ^ _)]
    exact mul_le_mul_of_nonneg_left ht c.C_pos.le
  have eq (v : S) : r ⬝ᵥ v.val () = m + c.red n (f v) := by
    unfold m f
    rw [(e.erase_same ..).mp v.prop,Pi.sub_apply,dotProduct_sub,map_mul,←dt]
    change _ = _ - (r ⬝ᵥ ((c.red n (c.τ _)) • b)) + _
    rw [dotProduct_smul,smul_eq_mul,sub_add_cancel]
  have few : Few (c.carryBound c.C * c.carry)
      (fun v : S => (word c ly).peeks r v.val) := by
    refine ((c.few_high_red ly hf).pair
      ((c.fewAdd_high ly).errors (fun _ => m) (fun v => c.red n (f v)))).of_ker ?_
    intro v w he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    funext ⟨⟩
    apply incl_injective (Nat.sub_le n y)
    simp only [peeks,incl_suf_word,eq]
    rw [h1] at h2
    simpa using h2
  change (_ '' S).ncard ≤ _
  rw [show S = Set.range (Subtype.val : S → _) from Subtype.range_val.symm, ←Set.range_comp]
  exact few.ncard_le.trans (Nat.le_succ _)

abbrev Inkpot (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (n : ℕ) (ι : Type) := Unit → ι → Word K n

abbrev Addr (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (n y : ℕ) := Unit → Word K (n-y)

def altitude (c : Codec E K) := log (2*rope c : ℕ)

theorem altitude_pos (c : Codec E K) : 0 < altitude c :=
  log_pos (by exact_mod_cast (show 1 < 2 * rope c by unfold rope; omega))

variable {Ω : Type} [Finite Ω] [Nonempty Ω]
  (e : Exhibit (Inkpot K n ι × Addr K n y) Ω)

theorem Brief.ramp {b r : ι → Word K n} (h : Brief c x y (r ⬝ᵥ b))
    (lx : x ≤ n) (ly : y ≤ n)
    (hb : PrimitiveVec ((word c lx).top ∘ b)) :
    let t := pad (Blot c) e
    let gate := shear t ((word c ly).peeks r)
    let v := t.left.seen ((word c lx).erase Unit b)
    Reading.Ramp (altitude c) (v.comap gate) v 8 :=
  shear_ramp _ _ _ (h.cell lx ly hb) _ (by simp [Blot])

-- peek identities directly from shear_book
theorem equipped (ly : y ≤ n) {r : ι → Word K n}
    (hr : PrimitiveVec ((word c ly).tail ∘ r)) :
    Equip ((word c ly).peeks (κ:=Unit) r) :=
  Equip.prod_snd.comp (equip_peeks _ Unit hr)

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
