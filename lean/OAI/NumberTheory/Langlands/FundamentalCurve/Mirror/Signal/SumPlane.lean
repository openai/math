module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Badge

/-! Sum probes and their badges. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Code Matrix
open scoped Ac Space
set_option autoImplicit false

namespace Signal

variable [Phases] [PhaseLaws]




abbrev D := Unit ⊕ Unit
abbrev Addr := D → DeckMod
abbrev Probe := ℤ × ℤ
abbrev L : D := .inl ()
abbrev R : D := .inr ()

def v : Probe →+ D → ℤ where
  toFun p := Sum.elim (fun _ => p.1) (fun _ => p.2)
  map_zero' := by funext i; cases i <;> rfl
  map_add' _ _ := by funext i; cases i <;> rfl

def B : Matrix D D ℤ := Matrix.of fun _ _ => 2
omit [Phases] [PhaseLaws] in
lemma Bsym : B.IsSymm := by ext; rfl

@[instance_reducible] def hi : Badge Probe where
  d := D
  v := v
  B := B
  symm := Bsym
  c := (gauge Bsym).choose
  ne := (gauge Bsym).choose_spec.1
  cocycle p _ h := (gauge Bsym).choose_spec.2 p _ h

@[instance_reducible] def lo : Badge Probe where
  d := D
  v := v
  B := -B
  symm := Bsym.neg
  c p := (hi.c p)⁻¹
  ne p := inv_ne_zero (hi.ne p)
  cocycle p l h := by
    rw [hi.cocycle p h,mul_inv]
    simpa using! (congrArg (· * (hi.c p)⁻¹) (deck_neg B 0 l p).symm)

@[instance_reducible] def raw : Badge Probe where
  d := D
  v := v
  B := 0
  symm := by simp [Matrix.IsSymm]
  c _ := 1
  ne _ := one_ne_zero
  cocycle := by simp

def tip (p : D → P) := p L + p R




lemma raw_q (z) : raw.q z = 0 := by simp [raw,Badge.q,deg]
lemma raw_tw (z p) : raw.tw z p = 0 := by simp [raw,Badge.tw,twist]
lemma hi_q (z) : hi.q z = 2*(z.1+z.2)^2 := by
  simp [hi,Badge.q,deg,dotProduct,Matrix.mulVec,v,B]
  ring

lemma lo_q (z) : lo.q z = -(2*(z.1+z.2)^2) := by
  rw [← hi_q]
  simp [hi,lo,Badge.q,deg,neg_mulVec]

variable {z : Probe} (h : z.1+z.2 = 1)
include h

lemma tip_path (p s) : tip (hi.path z p s) = s + tip p := by
  have : (z.1 : P)+(z.2 : P) = 1 := by rw [← Int.cast_add,h,Int.cast_one]
  simp [tip,L,R,hi,Badge.path,v,along]
  linear_combination s * this

lemma hi_tw (p) : hi.tw z p = 2*tip p := by
  have : (z.1 : P)+(z.2 : P) = 1 := by rw [← Int.cast_add,h,Int.cast_one]
  simp [hi,Badge.tw,twist,v,B,dotProduct,Matrix.mulVec,tip,L,R]
  linear_combination (2*p (Sum.inl ())+2*p (Sum.inr ())) * this

lemma lo_tw (p) : lo.tw z p = -(2*tip p) := by
  rw [← hi_tw h]
  simp [hi,lo,Badge.tw,twist,neg_mulVec]



omit h

lemma parity_B (l) : parity B l = 1 :=
  let A : Matrix D D ℤ := Matrix.of fun _ _ => 1
  by rw [show B = A+A by ext; rfl,parity_mul,← sq,parity_sq]

lemma deck_tip (p l) : multiplier 2 0 (tip l) (tip p) = deck hi.B 0 l p := by
  rw [deck,show hi.B=B from rfl,parity_B,one_mul]
  simp [multiplier,pairing,tip,B,Matrix.mulVec,dotProduct,L,R,mul_add,phase_add_left,zpow_ofNat,hi]

end Signal

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
