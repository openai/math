module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Register
public import OAI.NumberTheory.Langlands.IsoA.MapFlag
public import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Bounded scores on registers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

structure BS (A : Reg R) where
  s : Score A.Cut
  bd : s.Bounded

namespace BS

lemma ext {F G : BS A} (e : F.s = G.s) : F = G := by cases F; cases G; cases e; rfl

instance : Zero (BS A) := ⟨⟨0, by simp⟩⟩
instance : Add (BS A) := ⟨fun F G => ⟨_, F.bd.add G.bd⟩⟩

def scale (F : BS A) (r : ℝ) : BS A := ⟨_, F.bd.scale r⟩
def addConst (F : BS A) (r : ℝ) : BS A := ⟨_, F.bd.addConst r⟩
def ind (x : A.Cut) : BS A := ⟨Score.ind x, by simp⟩

/-- Interpolate, `t=0` the first endpoint. -/
def mix (F G : BS A) (t : ℝ) : BS A :=
  F.scale (1-t) + G.scale t

abbrev mid (F G : BS A) : BS A := F.mix G (1/2)

def mv (F : BS A) (e : Link A B) : BS B :=
  ⟨e.iso.score F.s, F.bd.mapScore _⟩

variable [NeutralTensor R] in
def tensor (F : BS A) (G : BS B) : BS (A ⊗ᵣ B) :=
  ⟨F.s.tensor G.s, (F.bd.mapScore _).add (G.bd.mapScore _)⟩

variable (F G : BS A)

def mean := F.s.nmean
def pair := F.s.npair G.s
def d₁ := F.s.nd1 G.s
def d := F.s.nd2 G.s
def sq := F.pair F
def tax (v : R.Place) (T : ℝ) := Toric.tax v T A.b F.s
def Free : Prop := Toric.Free A.b F.s
def Simple : Prop := F.s.FiniteStep

@[simp] lemma zero_s : (0 : BS A).s = 0 := rfl
@[simp] lemma add_s : (F+G).s = F.s + G.s := rfl
@[simp] lemma scale_s (r : ℝ) : (F.scale r).s = F.s.scale r := rfl
@[simp] lemma addConst_s (r : ℝ) : (F.addConst r).s = F.s.addConst r := rfl
@[simp] lemma ind_s (x : A.Cut) : (ind x).s = Score.ind x := rfl
lemma mv_s (e : Link A B) : (F.mv e).s = e.iso.score F.s := rfl
lemma tensor_s [NeutralTensor R] (H : BS B) : (F.tensor H).s = F.s.tensor H.s := rfl

end BS

namespace Reg
scoped infixr:80 " ⊗ₛ " => BS.tensor
end Reg
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
