module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Game.Row
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Endgame.Trial

/-!
# Running the scalar trial and concluding width obstruction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

namespace Game

open CategoryTheory.Langlands

open Recording Block
open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D] [Abel C] [Abel D] [Abel M] [Measured D]
    {W : Backstage C M} {f : TFun C D}
    {J L : Type} [Fintype J] [Fintype L] [LinearOrder L]
    {B : Book M J L} {q : Params} {P : Reader W J L} {t : Tally L}

variable {S I K : Type} [Finite S] [Fintype I] [Fintype K]
    [LengthComplete D]
    {X : S → C} {π : S → Equiv.Perm I}
    {F : Score (Sb (bipro fun s => f (X s)))}
    {m : I → I → ℝ}

variable (g : Game B q P t π F m K)

local notation "N" => I × K
local notation "T" => P.script K
local notation "p" => twists K π
local notation:max "Z" ξ:max => trays f (P.script K ξ) X (twists K π)

def path (π : S → Equiv.Perm I) (m : I → I → ℝ) (h : List (I × Bool)) :=
  h.map (fun x => key π m x.1 x.2)

local notation "Hist" => List (I × Bool)

variable [TensorMeasured D] [TensorExact C] [LinearOrder (I × K)]

abbrev current (_g : Game B q P t π F m K) (h : Hist) (ξ : I → J → Bool) (l : N → L) :=
  showAt (T ξ) X p F l (path π m h)

def wish (ξ : I → J → Bool) (l : N → L) : ℝ :=
  (g.current [] ξ l).width (target q.R π m)

def earnings (c : Cell f) (h : Hist) (ξ : I → J → Bool) (l : N → L) : ℝ :=
  (sum (Z ξ l)).bid B q (g.current h ξ l) c

def prize (c : Cell f) (h : Hist) (ξ : I → J → Bool) (l : N → L) (i : I) : ℝ :=
  g.stat.A (row i l) * shade B q (Z ξ l) (g.current h ξ l) c (fee π m i)

variable [HasReveals]

lemma cap (h : Hist) (ξ) (l) : (g.current h ξ l).InRange (-√q.R) (√q.R) :=
  (g.scene ξ l).range g.range _ _

open _root_.Filter

lemma pays [DecidableEq I] [DecidableEq J] (h : Hist) (i : I) (ξ : I → J → Bool) (l : N → L)
    (hl : l ∈ (g.stat.iid N).support) :
    ∀ᶠ c in atTop,
      (FinLaw.unif _).expect (fun u =>
        let ζ := Function.update ξ i u
        2 * g.earnings c h ζ l + g.prize c h ζ l i -
          g.earnings c ((i,false) :: h) ζ l - g.earnings c ((i,true) :: h) ζ l) ≤
        16 + 8 * (g.stat.V (row i l) + g.stat.σ (row i l)^2) := by
  have eq (r : ℝ) : 16 + 8 * r = 2 * (8 + 4*r) := by ring
  simp only [eq]
  refine pay (F := fun u => g.current h (Function.update ξ i u) l)
    (X := fun u => Z (Function.update ξ i u) l) (w := fee π m i)
    g.toRegime (fun u => (g.scene _ l).works X p)
    (fun u => (g.cap h _ l).bounded)
    (fun _ _ => (g.shares _ hl).trans (g.shares _ hl).symm) ?_
    (g.route (path π m h) i ξ l hl false)
    (g.route (path π m h) i ξ l hl true) (g.opposite i l)
  have := g.stats_good.V_nonneg (row i l)
  positivity

variable [QLinear D]

lemma distance (h : Hist) (ξ) (l) :
    (g.current [] ξ l).nd2 (g.current h ξ l) ≤ 2 * √h.length := by
  rw [show h.length = (path π m h).length from (List.length_map ..).symm]
  refine (g.scene ξ l).displacement g.range ?_
  intro k hk
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hk
  exact g.key_loss _ _

variable [CanRead]

theorem run : ∃ ξ, (g.stat.iid N).expect (g.wish ξ) < √q.R / q.H := by
  classical
  refine Endgame.trial g.valid g.stats_good g.hI g.hK
    g.sectors (fee π m) (fun i s => g.hm i _) atTop
    List.length [] (fun h i b => (i,b) :: h) rfl (fun _ _ _ => rfl)
    g.wish g.earnings g.prize (fun c ξ => g.init ξ c) ?_ g.pays
  intro c h ξ l hl
  have hu (s) : √q.R * target q.R π m s = ∑ i, fee π m i s :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr g.valid.R_pos).ne'
  exact bounds g.stats_good l ((g.scene ξ l).works_all X p) (g.steady ξ l)
    (g.shares ξ hl).symm (fee π m) _ hu (g.small ξ hl)
    (g.cap h ξ l) (g.cap [] ξ l).bounded.l2 (g.distance h ξ l) c

include g

theorem bound : ∃ ξ : I → J → Bool,
    ∑ l, (∏ i, wt f ((T ξ).desk.cell l i) / wt f ((T ξ).desk.pair i)) *
      ((T ξ).desk.run f p F l).width (target q.R π m) < √q.R / q.H := by
  obtain ⟨ξ,h⟩ := g.run
  refine ⟨ξ, lt_of_eq_of_lt ?_ h⟩
  rw [FinLaw.expect_univ]
  exact Finset.sum_congr rfl (fun l _ => congrArg (· * g.wish ξ l) (g.iid ξ l))

end Game

theorem result [Recording.HasReveals] [Recording.CanRead] : WidthBound := by
  constructor
  intro C M D _ _ _ _ _ _ _ _ _ _ W f r I K J L S _ _ _ _ _ _ _
    q B t P X π F m hw hf hr hq hδ hI hK hb ht hp hX hrange hlift hloss hm hu
  have eq : wt f = r := funext hr
  subst r
  have g : Game B q P t π F m K :=
    ⟨⟨⟨⟨hf,hw⟩, hq, hδ, hb⟩, ht, hp⟩, hI, hK, hX, hrange, hlift, hloss, hm, hu⟩
  exact g.bound

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
