module
public import OAI.NumberTheory.RankCircuits.Crystal.Whirl
public import OAI.NumberTheory.RankCircuits.Harp.Register

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA

open Growth ScaleSeq Igneous Harp Stencil
set_option synthInstance.maxSize 4096

abbrev Piles := Legs ×ᵢ Col
abbrev Weft := Legs → ℤˢ

variable (E : EC.Env) (a : Duet) (c : Clocks)

@[internal] def pier : Harp.Pool E Piles :=
  .mk (opack fun ji => peg E (duetRow a (ifst ji)) (isnd ji))
    (opack fun ji => price E (duetRow a (ifst ji)) (tick c (ifst ji)) (isnd ji))

lemma pier_rate (p) :
    (pier E a c).rate p =
      (register E (duetRow a (ifst p)) (tick c (ifst p))).rate (isnd p) := by
  standardize; rfl

lemma pier_root (p) :
    (pier E a c).root p =
      (register E (duetRow a (ifst p)) (tick c (ifst p))).root (isnd p) := by
  standardize; rfl

def ribbon (v : Cols) (k : Weft) : Rod E :=
  k 0 • oneRow E (duetRow a 0) v + k 1 • oneRow E (duetRow a 1) v

def splice (v : Cols) (k : Weft) : Slant Piles :=
  ★[h := k 0, w := k 1](fun b p => (![h,w] p.1) * v b p.2)

lemma splice_apply (v k b p) :
    splice v k b p = k (ifst p) * v b (isnd p) := by
  rcases legs_cases (ifst p) with e|e <;> rw [e] <;> unfold splice <;>
    standardize with e <;> simp [e]

lemma pier_rod (v k) :
    (pier E a c).rod (splice v k) = ribbon E a v k := by
  unfold splice ribbon
  standardize
  classical
  funext z
  rw [Spectral.Pool.rod, finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Pi.add_apply,Pi.smul_apply]
  rw [← Rack.oneRow,← Rack.oneRow,Rack.oneRow_apply,Rack.oneRow_apply]
  simp only [Finset.smul_sum,mul_smul]
  rfl

/-- Single-spool input. -/
def fiberWeft (i : Legs) : Weft := fun j => if i=j then 1 else 0

lemma ribbon_single (v i) :
    ribbon E a v (fiberWeft i) = oneRow E (duetRow a i) v := by
  unfold ribbon fiberWeft
  have h : (0 : Legs) ≠ 1 := by standardize; decide
  rcases legs_cases i with rfl|rfl <;> simp [h,h.symm] <;> standardize <;> simp

/-- Normalized input coordinate. -/
@[trop_unfold] def aspect (s : Stencil) (k : Weft) (q : ℝˢ) (i : Legs) :=
  hsqrt (rate s E (duetRow a i) (tick c i)) / hsqrt q * k i

lemma aspect_shape {s} (hs : Sized s) (k q b p) :
    (pier E a c).factor q p * splice (vec s) k b p =
      aspect E a c s k q (ifst p) * weight s b (isnd p) := by
  rw [splice_apply,aspect,← profile_weight hs (E:=E) (r:=duetRow a (ifst p)) (t:=tick c (ifst p)),
    profile_entry,Harp.Pool.factor,Harp.Pool.factor,pier_rate,hintCast_mul]
  have h : 0 < hsqrt (rate s E (duetRow a (ifst p)) (tick c (ifst p))) := by
    trop [rowPrice_pos E (duetRow a (ifst p)) (tick c (ifst p))]
  field_simp

lemma aspect_basis {s} (hs : Sized s) (j i) :
    aspect E a c s (fiberWeft j) (rate s E (duetRow a j) (tick c j)) i =
       (1 : RealM) i j := by
  unfold aspect fiberWeft
  split
  · subst i
    have pos : 0 < hsqrt (rate s E (duetRow a j) (tick c j)) := by
      trop [rowPrice_pos E (duetRow a j) (tick c j)]
    rw [div_self pos.ne', hintCast_one,mul_one]
    standardize; simp
  · rename_i h
    rw [hintCast_zero,mul_zero]
    standardize with h; simp [Ne.symm h]

lemma weight_mod {s} (h : Sound gS s) (b j) :
    gS.Mod (weight s b j) := by
  trop [h.mod b,entry_le_hvnorm (weight s b) j]

lemma splice_mod {s k q} (h : Sound gS s) (m : ∀ i, gS.Mod (aspect E a c s k q i))
    (b p) :
    gS.Mod ((pier E a c).factor q p * splice (vec s) k b p) := by
  rw [aspect_shape E a c h.sized]
  trop [m (ifst p), weight_mod h b (isnd p)]

lemma id_isO : IsO 1 := by standardize; simp

def spread (s) (o : RealM) (j : Legs) (b : Tile) (p p' : Piles) :=
    (o (ifst p) j * weight s b (isnd p)) * (o (ifst p') j * weight s b (isnd p'))

private lemma both {o} (h : IsO o) (s b p p') :
    spread s o 0 b p p' + spread s o 1 b p p' =
      (1 : RealM) (ifst p) (ifst p') * weight s b (isnd p) * weight s b (isnd p') := by
  have e (i k) : (1 : RealM) i k = o i 0 * o k 0 + o i 1 * o k 1 := by
    standardize with h
    rw [← mul_eq_one_comm.mp h,Matrix.mul_apply,Fin.sum_univ_two]
    rfl
  unfold spread; rw [e]; ring

lemma spread_rotate {o} (h : IsO o) (s b p p') :
    spread s o 0 b p p' + spread s o 1 b p p' =
      spread s 1 0 b p p' + spread s 1 1 b p p' := by
  rw [both h,both id_isO]

end OAI.NumberTheory.RankCircuits.Crystal.Deck
