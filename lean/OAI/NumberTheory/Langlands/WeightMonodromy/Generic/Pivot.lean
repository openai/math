module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Kite
import OAI.NumberTheory.Langlands.Tile.Hide
import OAI.NumberTheory.Langlands.PagesOverlap

/-!
# Pivot between experiments

Use a permutation to map the unit-column data experiment onto
a chosen line in the other data. A suffix negation then maps to the
right erasure up to bounded hide cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open Combinatorics.Langlands LinearAlgebra.Langlands


open Real ArithmeticGeometry.Langlands.Word Tile

variable {A Ω : Type}

private theorem swapEx [Finite A] [Nonempty A] (e t : Exhibit A Ω) :
    ∃ f : Equiv.Perm Ω, ∀ x, (e.put x).comap f = t.put x := by
  have eq : Nat.card (A × t.Extra) = Nat.card (A × e.Extra) :=
    Nat.card_congr (t.code.symm.trans e.code)
  rw [Nat.card_prod,Nat.card_prod] at eq
  obtain ⟨g⟩ : Nonempty (t.Extra ≃ e.Extra) :=
    Finite.card_eq.mp (Nat.eq_of_mul_eq_mul_left Nat.card_pos eq)
  let f := t.code.trans ((Equiv.prodCongr (Equiv.refl A) g).trans e.code.symm)
  refine ⟨f,fun x => ?_⟩
  have ff (u) : e.code (f u) = ((t.code u).1,g (t.code u).2) := e.code.apply_symm_apply _
  refine BookPoint.ext <| funext fun r => Partn.ext fun u v => ?_
  change ((e.put _).cut _).same (f u) (f v) ↔ _
  simp [Exhibit.same_put,ff]

section
variable {R P S ι : Type} [CommRing R] [Finite R] [Fintype ι]

private abbrev Thin (R : Type) := Unit → Unit → R

private theorem track {b : ι → R} (hb : PrimitiveVec b) :
    ∃ e : Exhibit (Thin R) (Unit → ι → R), ∀ x y, (e.code x).2 = (e.code y).2 →
      x () - y () = ((e.code x).1 () () - (e.code y).1 () ()) • b := by
  obtain ⟨c,hc⟩ := hb
  let f : Expose (Unit → ι → R) (Thin R) := {
    tap := {
      toFun x u _ := x u ⬝ᵥ c
      map_zero' := by funext _ _; simp
      map_add' x y := by funext _ _; simp [add_dotProduct]
    }
    plug x u := (x u ()) • b
    tap_plug x := by
      funext ⟨⟩ ⟨⟩
      simp [smul_dotProduct,hc]
    plug_zero := by funext _; simp
  }
  refine ⟨⟨_,f.equiv⟩,fun x y he => ?_⟩
  have eq := sub_eq_sub_iff_sub_eq_sub.mp (show x - _ = y - _ from congrArg Subtype.val he)
  rw [sub_smul]
  exact congrFun eq ()

variable [CommRing P] [Finite P] [CommRing S] [Finite S]
    (T : Tile R P S)

private theorem along_cost
    (e : Exhibit (Thin R) (Unit → ι → R)) {b : ι → R}
    (track : ∀ x y, (e.code x).2 = (e.code y).2 →
      x () - y () = ((e.code x).1 () () - (e.code y).1 () ()) • b)
    {r : Unit → R} {c : ι → R} (hr : PrimitiveVec (T.tail ∘ r))
    (hb : b = (r ()) • c) :
    (e.seen (T.peek Unit r)).hideCost ((T.col c).copies Unit) ≤ 17 * T.loss := by
  let m := e.seen (T.peek Unit r)
  have le : m.diff ≤ (T.col c).copies Unit := by
    rintro _ ⟨x,y,h,rfl⟩ ⟨⟩
    obtain ⟨same,eq⟩ := (e.same_seen ..).mp h
    have z := T.diff_peek_le Unit hr (Reading.sub_mem_diff _ same) ()
    rw [mem_row] at z
    have patch : ((e.code x).1 () () - (e.code y).1 () ()) * r () ∈ T.patch := by
      rw [mul_comm]
      simpa [dotProduct] using z
    rw [Pi.sub_apply, track _ _ eq, hb, ←mul_smul]
    exact T.smul_mem_col c patch
  have hid : m.hidden = log (Nat.card P) := by
    rw [←Reading.energy_negPoint',e.negPoint_seen,e.energy_put,Reading.energy_negPoint']
    have a := (T.peek Unit r).mass_add_hidden
    rw [T.peek_mass Unit hr,log_card_fun,log_card_fun,log_card_fun,
      Nat.card_congr T.equiv,log_card_prod] at a
    simp at a
    linarith
  have err := Body.drift_le_err le
  rw [Body.err_copies] at err
  rw [Reading.hideCost_eq,hid,Body.vol_copies]
  simp only [Nat.card_unique,Nat.cast_one,one_mul] at err ⊢
  linear_combination 2*err + 2*T.col_err_le c + T.col_vol_le c

universe u

private theorem pivot [Finite Ω] [Nonempty Ω] (thin : Exhibit (Thin R) Ω)
    (wide : Exhibit (Unit → ι → R) Ω) {b : ι → R} (prim : PrimitiveVec b) :
    ∃ f : Equiv.Perm Ω, ∀ {X : Type u} [MetricSpace X] [Zero X] [CAT0Cone X]
      (B : Book Ω X) (_ : B.Sparse) {r : Unit → R} {c : ι → R},
      PrimitiveVec r → PrimitiveVec c → b = r () • c →
      dist (B ((thin.put (T.peek Unit r).negPoint).comap f))
        (B (wide.put (T.erase Unit c).negPoint)) ^ 2 ≤
      200*B.rate*(1+34*T.loss) := by
  obtain ⟨e,line⟩ := track prim
  obtain ⟨f,eq⟩ := swapEx thin (wide.comp e)
  refine ⟨f,fun B h r c hr hc hb => ?_⟩
  rw [eq,Exhibit.put_comp,←e.negPoint_seen]
  rw [←Book.onFactor_apply,←Book.onFactor_apply,Book.dist_negPoint]
  refine ((h.onFactor wide).dist_sq_hide _ _ ((T.col c).copies Unit)).trans ?_
  rw [Book.rate_onFactor]
  have rate := B.rate_nonneg
  have one := along_cost T e line (hr.map _) hb
  have two := T.erase_hideCost Unit (hc.map _)
  simp only [Nat.card_unique,Nat.cast_one,one_mul] at two
  rw [show 34*T.loss = 17*T.loss + 17*T.loss by ring]
  gcongr

end

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

variable (s : Stock F E K) (n : ℕ)

theorem Stock.shift_primitive (g h : AbsGal F) : PrimitiveVec (s.shift n g h) := by
  obtain ⟨x,hx⟩ := s.R.primitive_col n g
  refine ⟨wick K s.k n (g*h⁻¹)⁻¹ • x, ?_⟩
  rw [shift,smul_dotProduct,dotProduct_smul,hx,smul_eq_mul,smul_eq_mul,mul_one,←map_mul,
    mul_inv_cancel,map_one]

/-- Swivel the cyclotomic experiment by a gate depending only on the low label.
Finite book approximation. -/
theorem Stock.swivel.{u} [Finite Ω] [Nonempty Ω]
    (thin : Exhibit (Inkpot K n Unit) Ω)
    (wide : Exhibit (Inkpot K n s.R.ι) Ω)
    {a : ℕ} (le : a ≤ n) (g : AbsGal F) :
    let T := word s.c le
    ∃ f : Equiv.Perm Ω, ∀ {X : Type u} [MetricSpace X] [Zero X] [CAT0Cone X]
      (B : Book Ω X) (_ : B.Sparse) (h : AbsGal F),
      let r : Unit → _ := redVec n ((lamp F K s.k).row h)
      dist (B ((thin.put (T.peek Unit r).negPoint).comap f))
        (B (wide.put (T.erase Unit (s.shift n g h)).negPoint)) ^ 2 ≤
      200*B.rate*(1+34*T.loss) := by
  intro T
  obtain ⟨f,hf⟩ := pivot.{u} T thin wide (s.shift_primitive n g 1)
  refine ⟨f,fun B sp h =>
    hf B sp ((lamp F K s.k).primitive_row n h) (s.shift_primitive n g h) ?_⟩
  change _ = wick K s.k n h • _
  rw [shift,shift,←mul_smul,mul_comm (wick K s.k n h),←map_mul]
  simp

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
