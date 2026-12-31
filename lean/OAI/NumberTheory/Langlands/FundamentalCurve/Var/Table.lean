module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Field
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pathway

/-!
# Grade-pressure tables
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m d : Machine D.P} {E : N}
variable {T : Rule m E} {X : M.Sq m.A.pos} {z : M.Rect m.A.pos Unit}
variable {k total : ℝ}
variable {L Q : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice Q] [Ranked Q] [CutOK Q]

open Slide
variable {n : ℕ} {R : ℝ} {p q : Price n}
variable {i : Fin n} {l : ℝ}
variable {φ : Degree L} {see : Rule m E → L} {r : ℝ}

/-- Grading by templates. -/
structure Table (T : Rule m E) (n : ℕ) where
  cut : Fin (n+1) → Rule m E
  formula (j) : D.Formula (cut j)
  bot : cut 0 = ⊥
  top : cut (Fin.last n) = T
  mono : Monotone cut

namespace Table
variable (F : Table T n)

lemma inside (j) : Inside T (F.cut j) :=
  ⟨F.formula j, (F.mono (Fin.le_last _)).trans F.top.le⟩

include F in
lemma cap : D.Formula T := F.top ▸ F.formula _

def volume (X : M.Sq m.A.pos) := fun j => D.mass (F.cut j) X

/-- Template bracketed in a cell. -/
structure Cell (i : Fin n) where
  rule : Rule m E
  formula : D.Formula rule
  lower : F.cut i.castSucc ≤ rule
  upper : rule ≤ F.cut i.succ

variable {F}

lemma Cell.inside (c : F.Cell i) : Inside T c.rule :=
  ⟨c.formula,c.upper.trans (F.inside _).2⟩

/-- Read into a grading. -/
structure Shows (F : Table T n) (see : Rule m E → L) (G : FlagChain L n) : Prop where
  mono {U W} : U ≤ W → W ≤ T → see U ≤ see W
  cut (j) : see (F.cut j) = G.cut j

omit [CutOK L] in
def Shows.cell {G} (h : F.Shows see G) (c : F.Cell i) : G.Cell i :=
  ⟨see c.rule, (h.cut _).ge.trans (h.mono c.lower c.inside.2),
    (h.mono c.upper (F.inside _).2).trans (h.cut _).le⟩

omit [Ranked L] [CutOK L] in
lemma exists_show (F : Table T n) (bot : see ⊥ = ⊥) (top : see T = ⊤)
    (mono : ∀ {U W}, U ≤ W → W ≤ T → see U ≤ see W) :
    ∃ G, F.Shows see G :=
  ⟨⟨see ∘ F.cut, fun _ _ e => mono (F.mono e) (F.inside _).2,
    by rw [Function.comp_apply,F.bot,bot],by rw [Function.comp_apply,F.top,top]⟩,
    mono,fun _ => rfl⟩

def lo (F : Table T n) (i) : F.Cell i :=
  ⟨_,F.formula _,le_rfl,F.mono (Nat.le_succ _)⟩

def hi (F : Table T n) (i) : F.Cell i :=
  ⟨_,F.formula _,F.mono (Nat.le_succ _),le_rfl⟩

end Table

/-- Standard carrier fee. -/
def ticket (k R : ℝ) := (k+R).toNNReal

variable (V) in
/-- Sale at box prices. -/
def Table.visit (F : Table T n) (X : M.Sq m.A.pos) (z) (k R : ℝ) (p : Price n) :=
  V.price X z R ((ticket k R,T)::pulses F.cut p R)

namespace Venue

variable {F : Table T n} {G : FlagChain L n}
variable (a : Venue V X z T k total φ see r) (h : F.Shows see G)
include a

lemma shows (F : Table T n) : ∃ G, F.Shows see G :=
  F.exists_show a.bot a.top a.mono

include h

lemma visit (pr : 0 ≤ R) (hp : Box R p) :
    F.visit V X z k R p * r = G.pressure φ p := by
  rw [Table.visit, a.price _ (by rw [max_eq_left pr]; exact Real.le_coe_toNNReal _)
    (pulses_uses _ _ F.inside),pulses_map,show see ∘ F.cut = G.cut from funext h.cut]
  exact (pulse_price G φ (ascend_box hp le_rfl)).symm

lemma volume (p : Price n) :
    Kite.sales (rk ∘ G.cut) p = Kite.sales (F.volume X) p * r := by
  rw [Kite.sales,Kite.sales,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Function.comp_apply, ← h.cut, a.rank (F.inside _), Table.volume]
  ring

end Venue
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
