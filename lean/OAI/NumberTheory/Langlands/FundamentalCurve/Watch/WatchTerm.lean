module

public import OAI.NumberTheory.Langlands.RankPP.RankLip
public import OAI.NumberTheory.Langlands.PPTerm.Term
public import OAI.NumberTheory.Langlands.RawPP.Over
public import OAI.NumberTheory.Langlands.PPLengthBasic
public import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-! Pure and marked term transfer for windows. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Watch

open Filter Topology

variable {C D : Ac} {V : C → Type} {W : D → Type} {X : C}

def replace (F : AF C D) (x : ∀ {X}, V X → PPTerm W (F X)) :
    {X : C} → PPTerm V X → PPTerm W (F X)
  | _, .var i => x i
  | _, .top => .top
  | _, .bot => .bot
  | _, .sup a b => .sup (replace F x a) (replace F x b)
  | _, .inf a b => .inf (replace F x a) (replace F x b)
  | _, .map f a => .map (F.map f) (replace F x a)
  | _, .pre f a => .pre (F.map f) (replace F x a)

theorem eval_replace {S : RawPP D} {F : AF C D} {x : ∀ {X}, V X → PPTerm W (F X)}
    (t : PPTerm V X) (y : ∀ {X}, W X → S.pred X) :
    (replace F x t).eval y = t.eval (S := S.pull F) (fun i => (x i).eval y) := by
  induction t with
  | var | top | bot => rfl
  | sup a b ha hb | inf a b ha hb =>
    rw [replace,PPTerm.eval,ha,hb]; rfl
  | map f a ha | pre f a ha =>
    rw [replace,PPTerm.eval,ha]; rfl

theorem eval_hom {S T : RawPP C} (h : S.Hom T) (t : PPTerm V X)
    (x : ∀ {X}, V X → S.pred X) :
    h (t.eval x) = t.eval (fun i => h (x i)) := by
  induction t <;> simp_all [PPTerm.eval, h.app_sup,h.app_inf,h.app_bot,h.app_top,h.app_map,h.app_pre]

theorem eval_mono {S : PP C} (t : PPTerm V X) {x y : ∀ {X}, V X → S.pred X}
    (h : ∀ {X} (i : V X), x i ≤ y i) : t.eval x ≤ t.eval y := by
  induction t with
  | var i => exact h i
  | top | bot => exact le_rfl
  | sup _ _ a b => exact sup_le_sup a b
  | inf _ _ a b => exact inf_le_inf a b
  | map _ _ a => exact S.map_mono _ a
  | pre _ _ a => exact S.pre_mono _ a

theorem tendsto_eval {S : RankPP C} (t : PPTerm V X) {ι : Type} {l : Filter ι}
    {x : ι → ∀ {X}, V X → S.pred X} {y : ∀ {X}, V X → S.pred X}
    (h : ∀ {X} (i : V X), Tendsto (x · i) l (𝓝 (y i))) :
    Tendsto (fun n => t.eval (x n)) l (𝓝 (t.eval y)) := by
  induction t with
  | var i => exact h i
  | top | bot => exact tendsto_const_nhds
  | sup _ _ a b => exact (lipschitz_rk_sup.continuous.tendsto _).comp (a.prodMk_nhds b)
  | inf _ _ a b => exact (lipschitz_rk_inf.continuous.tendsto _).comp (a.prodMk_nhds b)
  | map f _ a => exact ((S.continuous_map f).tendsto _).comp a
  | pre f _ a => exact ((S.continuous_pre f).tendsto _).comp a

/-- Range length data. -/
structure Arrow (C : Ac) where
  X : C
  Y : C
  f : Mor X Y

def Arrow.len (a : Arrow C) (S : RankPP C) : ℝ := S.len (S.map a.f ⊤)

class RangeAPI : Prop where
  /-- A variable-free term's length is a difference of two range lengths
  (with arrows independent of interpretation). -/
  formula {C : Ac.{0}} {X : C} (t : PPTerm (fun _ => Empty) X) :
    ∃ a b : Arrow C, ∀ S : RankPP C, S.len (t.eval Empty.elim) = a.len S - b.len S

end OAI.NumberTheory.Langlands.FundamentalCurve.Watch
