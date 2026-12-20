module

public import OAI.NumberTheory.RankCircuits.Spectral.Pool
public import OAI.NumberTheory.RankCircuits.Harp.Words
public import OAI.NumberTheory.RankCircuits.Harp.Arity

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open EC Igneous NSA Growth

abbrev Slant (I : Obj.{0}) := Tile ⟶ᵢ I ⟶ᵢ ℤˢ

@[internal] def queryObj (E : Env) (I : Obj.{0}) : Obj :=
  ★[j := job E, T := Tile](Spectral.Query j T I)

abbrev Query (E : Env) (I : Obj.{0}) : Type := queryObj E I

variable {E : Env} {I A B : Obj.{0}}

namespace Query

@[internal] def vec (u : Query E I) : Slant I := ★(u.vec)
@[internal] def test (u : Query E I) : Pick E := ★(u.test)
@[internal] def rate (u : Query E I) : ℝˢ := ★(u.rate)
@[internal] def mk (v : Slant I) (T : Pick E) (q : ℝˢ) : Query E I := ★(⟨v,T,q⟩)
@[internal] def reverse (u : Query E I) : Query E I := ★(u.reverse)

@[simp] theorem vec_mk (v : Slant I) (T : Pick E) (q) : (mk v T q).vec = v := by standardize; rfl
@[simp] theorem test_mk (v : Slant I) (T : Pick E) (q) : (mk v T q).test = T := by standardize; rfl
@[simp] theorem rate_mk (v : Slant I) (T : Pick E) (q) : (mk v T q).rate = q := by standardize; rfl
@[simp] theorem reverse_vec (u : Query E I) : u.reverse.vec = u.vec := by standardize; rfl
@[simp] theorem reverse_rate (u : Query E I) : u.reverse.rate = u.rate := by standardize; rfl
@[simp] theorem reverse_test (u : Query E I) :
    pickRead u.reverse.test = opack (fun x => pickRead u.test (-x)) := by standardize; rfl

end Query

abbrev QPack (E : Env) (I A : Obj.{0}) := A ⟶ᵢ queryObj E I

abbrev pins (I : Obj.{0}) := I ×ᵢ fixed Bool

abbrev poolObj (E : Env) (I : Obj.{0}) := (I ⟶ᵢ Rod E) ×ᵢ (I ⟶ᵢ ℝˢ)
abbrev Pool (E : Env) (I : Obj.{0}) : Type := poolObj E I

namespace Pool

variable (P : Pool E I)

@[internal] def root : I ⟶ᵢ Rod E := ifst P
@[internal] def rate : I ⟶ᵢ ℝˢ := isnd P
@[internal] def mk (x : I ⟶ᵢ Rod E) (q : I ⟶ᵢ ℝˢ) : Pool E I := ipair x q

@[simp] theorem root_mk (x : I ⟶ᵢ Rod E) (q) : (mk x q).root = x := by standardize; rfl
@[simp] theorem rate_mk (x : I ⟶ᵢ Rod E) (q) : (mk x q).rate = q := by standardize; rfl

abbrev world (E : Env) (I : Obj.{0}) : Obj :=
  ★[j := job E, X := ToneSpace E, C := Tile](Spectral.Pool j X C I)

@[internal] def worldPool : world E I :=
  ★(⟨Prod.fst,P.1,P.2⟩)

@[internal] def rod (v : Slant I) : Rod E := ★[w := P.worldPool](w.rod v)

@[internal] def line (u : Query E I) : Line E := probeLine (P.rod u.vec) u.test

@[internal] def lines (a : QPack E I A) : Book E A := opack fun j => P.line (a j)

@[simp] theorem lines_apply (a : QPack E I A) (j) : P.lines a j = P.line (a j) := by standardize; rfl

@[internal] def peg (p : pins I) : Query E I := ★[w := P.worldPool](w.peg p)
@[internal] def pegs : QPack E I (pins I) := opack P.peg

@[simp] theorem pegs_apply (p) : P.pegs p = P.peg p := by standardize; rfl

theorem peg_vec_entry (p b i) [Decidable (i = ifst p)] :
    (P.peg p).vec b i = if i = ifst p then 1 else 0 := by
  split <;> rename_i h <;> standardize with h <;> simp [Spectral.Pool.peg,h]

@[simp] theorem peg_rate (p) : (P.peg p).rate = P.rate (ifst p) := by standardize; rfl
@[simp] theorem peg_test (p) : (P.peg p).test = basicPick E (isnd p) := by standardize; rfl

@[simp] theorem peg_rod [f : HFinite I] (p) :
    P.rod (P.peg p).vec = P.root (ifst p) := by
  standardize with f
  let := Fintype.ofFinite I
  exact Spectral.Pool.peg_rod _ p

end Pool
end OAI.NumberTheory.RankCircuits.Harp
