module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Drive.Air
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Hot
import OAI.NumberTheory.Langlands.FinLaw.Entropy

/-! Carry entropy for duo prediction. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open GaloisReciprocity Tiles Logic.Langlands.Pulse Real
open Veil

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

namespace Drive

open Block

variable {X : Input p} (d : Drive X)

open scoped Fin.CommRing

omit [PeriodRings] in
private lemma carry (n : ℕ) [NeZero n] (x y : UnitAddCircle) :
    ∃ i : Fin 2,
      Parcel.cell n (x+y) = Parcel.cell n x + Parcel.cell n y + i.val := by
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    induction y using QuotientAddGroup.induction_on with
    | _ y =>
      change ∃ i : Fin 2, Parcel.cell n ((x:UnitAddCircle)+y) =
        Parcel.cell n x + Parcel.cell n y + i.val
      simp only [← AddCircle.coe_add,Parcel.cell_coe,mul_add]
      generalize (n:ℝ)*x = a
      generalize (n:ℝ)*y = b
      have lo : ⌊a⌋ + ⌊b⌋ ≤ ⌊a+b⌋ := Int.le_floor.mpr (by
        push_cast; linarith [Int.floor_le a,Int.floor_le b])
      have hi : ⌊a+b⌋ < ⌊a⌋ + ⌊b⌋ + 2 := Int.floor_lt.mpr (by
        push_cast; linarith [Int.lt_floor_add_one a,Int.lt_floor_add_one b])
      rcases lo.eq_or_lt with h|h
      · exact ⟨0, by simp [← h]⟩
      · exact ⟨1, by rw [show ⌊a+b⌋ = ⌊a⌋ + ⌊b⌋ + 1 by omega]; simp⟩

def guess (t : d.Test) (u y : d.V) : d.a.Row :=
  fun j => (ZMod.finEquiv _).symm (Parcel.cell _ (d.window t (u ⬝ᵥ y) j))

lemma drift {t : d.Test} (h : d.a.permits t) (u : d.V) (q : d.Board) (j) :
    ∃ i : Fin 2, (send (d.phase t u)).get q j =
      (send (d.phase t 0)).get q j + d.guess t u (d.y q.1) j + i.val := by
  have e : d.phase t u q.1 j =
      d.phase t 0 q.1 j + d.window t (u ⬝ᵥ d.y q.1) j := by
    rw [phase,cable_get,d.window_add h,phase,cable_get,zero_dotProduct,add_zero]
  obtain ⟨i,g⟩ := carry d.a.radix (d.phase t 0 q.1 j + Veil.offset d.a q.2.1)
    (d.window t (u ⬝ᵥ d.y q.1) j)
  refine ⟨i, ?_⟩
  simp only [send,Pi.add_apply,digits,digit,e,guess]
  rw [add_right_comm (d.phase t 0 q.1 j),g,map_add,map_add,map_natCast]
  simp only [add_assoc]

abbrev Target := (Row d.a).prod d.Post

lemma fare [EN.PredictionResults] {S : Static} {C : Climate S}
    (hc : C.Valid) {t : d.Test} (h : d.a.permits t) (u : d.V) :
    dist (C.tag (d.duo t u) (temp d.a)) (C.tag (d.duo t 0) (temp d.a)) ^ 2 ≤
      4 * d.a.g⁻¹ := by
  choose i g using d.drift h u
  let : AddCommGroup d.Post := inferInstanceAs
    (AddCommGroup (d.V × D p d.m × d.a.Word))
  let : AddCommGroup d.Target := inferInstanceAs
    (AddCommGroup (d.a.Row × d.Post))
  let f (x : d.Target) : d.Target := ((x.1 : d.a.Row) + d.guess t u x.2.1,x.2)
  let leak (q : d.Board) : d.Target :=
    ((d.duo t u).get q : d.Target) - f ((d.duo t 0).get q)
  let bits (j : Fin d.a.digits → Fin 2) : d.Target := (fun k => (j k).val,0)
  have b : leak = bits ∘ i := by
    funext q
    unfold leak
    rw [duo_get,duo_get,Function.comp_apply,sub_eq_iff_eq_add']
    unfold f bits
    refine Prod.ext (funext fun j => g q j) ?_
    exact (add_zero _).symm
  have ent : (FinLaw.unif d.Board).entropy leak ≤ d.a.digits := by
    rw [b]
    apply (FinLaw.entropy_comp_le _ i bits).trans
    apply (FinLaw.entropy_le_log_card _ i).trans
    rw [Nat.card_fun,Nat.card_fin,Nat.card_fin,Nat.cast_pow,log_pow]
    norm_num
    exact mul_le_of_le_one_right (by positivity) (by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)])
  apply (predict_near (Y:=d.Target) hc (d.duo t 0) (d.duo t u)
    (temp_nonneg _) f rfl ent).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← one_div,le_div_iff₀ (g_pos d.valid),mul_assoc,row_scale d.valid]
  rw [one_div]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast d.valid.layers)

end Drive
end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
