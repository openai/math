module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.FairFundAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Sky.Liability
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.SbDist

/-!
# Spending the bank

We separate out a raw bank proposition `Flush`: there will be a
total word such that for any fund there, a row of legal columns
fills *inside* its cut with sufficient rank.

Thus if available tickets, we can spend at the corner in order
to furnish relation arrows. The realizing columns can even land
in relaxations (e.g., paid at smaller fee) provided these agree at
the corner and give pointwise injections. Using paths we factor
back through these injections and thus attain the relation credits.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm

open PIT _root_.CategoryTheory Filter
open scoped Ac Topology

variable [Serre.Available.{0}]
variable {I : Type} {M : Machine I} {b : Farm M}
variable {ι : Type} {C D : TriCat.{0}} {E L : Ac.{0}} [Abel E] [Measured E] [Abel L] [Measured L]

@[expose] public def Flush (b : Farm M) : Prop :=
  ∀ k, 0 < k → 0 < b.h → ∀ ε, 0 < ε →
    ∃ g, b.Seed g b.x ∧
      ∀ p : b.Fund k g, ∃ (J : Type) (_ : Fintype J), ∃ a : J → Grain M.N,
        ∃ f : ∀ j : J, b.hedge.Arrow (a j) g,
          (∀ j, b.Seed (a j) b.c) ∧
          (∀ j, (b.map (b.carry (f j).shoot)).range ≤ p.cut) ∧
          k * b.h - ε ≤ (len b.G).sb
            (Finset.univ.sup fun j => (b.map (b.carry (f j).shoot)).range)

section

variable {s : Sky ι D E} {F : C ⥤ D}
  (path : s.Path F)
  {e : AF E L} {z : AF b.G L} {r l}
  (he : e.Scales r) (hr : 0 < r) (hz : z.Scales l)
  {X T} {q : F.obj X ⟶ T}
  (source : s.Lit 0 (F.obj X)) (target : s.Lit 0 T)
include path he hr hz source target

omit path he hr hz source target [Serre.Available.{0}] [Abel E] [Measured E] in
lemma corner_comp (s : Sky ι D E) {U V W : D} (f : U ⟶ V) (g : V ⟶ W) :
    s.map 0 (f ≫ g) = s.map 0 f ≫ₐ s.map 0 g :=
  (s.test 0).onTri_comp ..

lemma Ticket.spend {g} (t : b.Ticket s F e z X g) (ht : t.Accepts)
    {a} (ha : b.Seed a b.c)
    (f : b.hedge.Arrow a g)
    (h : z.sub (b.map (b.carry f.shoot)).range ≤ t.inc.push (e.sub (s.map 0 q).ker))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y, ∃ R : Y ⟶ X, s.Lit 0 (F.obj Y) ∧ F.map R ≫ q = 0 ∧
      (len L).sbDist (z.sub (b.map (b.carry f.shoot)).range)
        (t.inc.push (e.sub (s.map 0 (F.map R)).range)) ≤ ε := by
  obtain ⟨Y,W,j,i,v,u,bright,lit,mono,incl,square,size⟩ := ht a ha f ε hε
  have sub : (e.map (s.map 0 (F.map v)) ≫ₐ i.inc).range ≤
      t.inc.push (e.sub (s.map 0 q).ker) := by
    apply le_trans _ h
    rw [square, Mor.range_seq, hz.exact.sub_range]
    exact Mor.push_le_range ..
  have factor : (s.map 0 (F.map v)).range ≤ (s.map 0 (F.map u)).range := by
    rw [← (he.faithful hr).sub_le_sub, he.exact.sub_range, he.exact.sub_range,
      ← i.monic.push_le_push, ← Mor.range_seq, ← Mor.range_seq, incl]
    exact sub.trans (Mor.push_le_range ..)
  obtain ⟨R,rfl⟩ := path.factor _ _ bright source lit mono factor
  have sq : t.inc.push (e.sub (s.map 0 (F.map R)).range) =
      (e.map (s.map 0 (F.map (R ≫ u))) ≫ₐ i.inc).range := by
    rw [he.exact.sub_range, ← Mor.range_seq, F.map_comp, corner_comp, e.map_seq,
      Mor.seq_assoc, incl]
  refine ⟨Y,R,bright.lit,?_,?_⟩
  · apply path.faithfulTop bright target
    have : s.map 0 (0 : F.obj Y ⟶ T) = 0 := (s.test 0).map_zero _ _
    rw [this, corner_comp, ← Mor.range_le_ker_iff,
        ← (he.faithful hr).sub_le_sub, ← t.monic.push_le_push, sq]
    exact sub
  · rw [sq, hz.exact.sub_range, square, Mor.range_seq,
      ← Mor.push_top (z.map _)]
    apply ((len L).sbDist_push ..).trans
    rw [(len L).sbDist_comm, (len L).sbDist_of_le le_top,
      (len L).sb_top]
    change _ - (len L).rk j.inc ≤ ε
    rw [(len L).rk_monic j.monic]
    linarith only [size]

omit path he hr source target in
lemma earned {V : b.G} {J : Type} {ε : ℝ}
    (A : J → Sb V) (B : J → Sb (z V))
    (h : ∀ j, (len L).sbDist (z.sub (A j)) (B j) ≤ ε) (S : Finset J) :
    (len L).sbDist (z.sub (S.sup A)) (S.sup B) ≤ S.card * ε := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert j S notin ih =>
    rw [Finset.sup_insert, Finset.sup_insert, hz.exact.sub_sup, Finset.card_insert_of_notMem notin]
    apply ((len L).sbDist_sup ..).trans
    push_cast
    linarith only [h j, ih]

public theorem flush_relates (flush : b.Flush) (fair : b.Fair)
    {k} (pay : b.Funds s F e z k q)
    {liability}
    (budget : len E (s.val 0 (F.obj X)) ≤ liability + l / r * (k * b.h)) :
    s.Relates F q liability := by
  intro ε hε
  have hh : 0 ≤ b.h := ge_of_tendsto' fair.tends (fun i => (M.bench i).rank_nonneg _)
  by_cases pos : 0 < l/r * (k * b.h)
  swap
  · let := path.exact.additive
    refine ⟨X,0,source,by simp,?_⟩
    have : 0 ≤ (len E).rk (s.map 0 (F.map (0 : X ⟶ X))) := (len E).nonneg _
    linarith only [budget,pos,hε,this]
  have p : 0 < l/r ∧ 0 < k*b.h :=
    (mul_pos_iff.mp pos).resolve_right (fun h => (div_nonneg hz.nonneg hr.le).not_gt h.1)
  have kp : 0 < k ∧ 0 < b.h :=
    (mul_pos_iff.mp p.2).resolve_right (fun h => hh.not_gt h.2)
  have lp : 0 < l := (div_pos_iff_of_pos_right hr).mp p.1
  obtain ⟨g,hg,sale⟩ := flush k kp.1 kp.2 (r*ε/2/l) (by positivity)
  obtain ⟨fund,t,inside,accepts⟩ := pay g hg
  obtain ⟨J,hJ,a,f,seed,meets,rank⟩ := sale fund
  let δ := (r*ε/2) / (Fintype.card J + (1:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  choose Y f' lit killed close using fun j =>
    Ticket.spend path he hr hz source target t accepts (seed j) (f j)
      ((z.sub_mono (meets j)).trans inside) δ hδ
  obtain ⟨B,R,lit',kill',span⟩ := path.combine f' lit killed Finset.univ
  refine ⟨B,R,lit',kill',?_⟩
  let top := t.inc.push (e.sub (s.map 0 (F.map R)).range)
  have le : (Finset.univ.sup fun j => t.inc.push (e.sub (s.map 0 (F.map (f' j))).range)) ≤ top := by
    apply Finset.sup_le
    intro j hj
    apply t.inc.push_mono
    apply e.sub_mono
    obtain ⟨i,h⟩ := span j hj
    rw [← h, F.map_comp, corner_comp, Mor.range_seq]
    exact Mor.push_le_range ..
  have size := (len L).sb_mono le
  unfold top at size
  rw [(len L).sb_push_monic t.monic, he.sb_mul] at size
  have earned := ((len L).sub_le_sbDist ..).trans (earned hz _ _ close Finset.univ)
  rw [hz.sb_mul, Finset.card_univ] at earned
  have rounding : (Fintype.card J + (1:ℝ)) * δ = r*ε/2 := mul_div_cancel₀ _ (by positivity)
  have bound : r * (l / r * (k * b.h)) ≤ r * ((len E).rk (s.map 0 (F.map R)) + ε) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hr.ne']
    unfold Length.rk
    linarith only [size, earned, mul_le_mul_of_nonneg_left rank lp.le, rounding, hδ,
      mul_div_cancel₀ (r*ε/2) lp.ne']
  linarith only [budget,(mul_le_mul_iff_right₀ hr).mp bound]

end
end OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm
