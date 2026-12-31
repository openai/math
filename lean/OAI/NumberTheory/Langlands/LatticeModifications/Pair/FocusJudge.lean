module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ScopeOps
import all OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen.Model.Mismatch
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Outgoing
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Rows
import OAI.CategoryTheory.Langlands.ExactChainBasic
import OAI.NumberTheory.Langlands.TriCat.Pi
import OAI.NumberTheory.Langlands.CpxCost
import OAI.NumberTheory.Langlands.ULPlan.Family
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Cut recognition in the fog localization

Analyze component cuts in the raw product of the projection categories.
There, kit of observations → mist is still cohomological, and has
row propagation. Thus the left box cuts identify a low part whose
observations are concentrated at zero (when the input passes tests).
Hence their comparison debts are negligible. Thus also the actual
source cut looks like this in observations.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Gauge DG _root_.CategoryTheory Limits Filter
open scoped Ac

variable {s : Format} {I : Type} {g : Gauge I}
  {C : I → DGCat.{0}} [∀ i, Stable (C i)] {P : BUP.Prices C}
  {E : I → Ac.{0}} [∀ i, Abel (E i)] [∀ i, Measured (E i)]
  [Serre.Available.{0}]

namespace Focus

variable {D : I → TriCat.{0}} (g) (R : ∀ i, Screen s (D i) (E i))

abbrev F (l : s.Label) (i) : AF (TriCat.pi D).ac (E i) :=
  (TriCat.exact_proj D i).af.seq ((R i).view l)

def screen : Screen s (TriCat.pi D) (g.space E) where
  view l := (g.mist E).into (F R l) (fun _ => trivial)
  edge t k :=
    { app := fun X => g.arrow fun i => ((R i).edge t k).app ((TriCat.exact_proj D i).af X)
      natural := fun f => by
        rw [ULPlan.into_map,ULPlan.into_map]
        change g.arrow _ ≫ₐ g.arrow _ = g.arrow _ ≫ₐ g.arrow _
        rw [← arrow_seq, ← arrow_seq]
        exact g.arrow_congr fun i => ((R i).edge t k).natural (((TriCat.exact_proj D i).af).map f) }


lemma cost (X : TriCat.pi D) (l j) :
    g.cost E (obs ((screen g R).view l) X j) =
      g.bar (fun i => len _ (obs ((R i).view l) (X i) j)) :=
  g.congr (.of_forall fun i =>
    (len _).iso (((R i).view l).sampleIso ((TriCat.exact_proj D i).shift X j).some))

lemma zero (X : TriCat.pi D) (l j)
    (h : ∀ i, IsZeroA (obs ((R i).view l) (X i) j)) :
    IsZeroA (obs ((screen g R).view l) X j) := by
  rw [← (g.cost_faithful E).eq_zero,cost]
  exact (g.congr (.of_forall fun i => (len _).isZero (h i))).trans g.bar_zero

lemma mist_zero {x : ∀ i, E i} (h : ∀ i, IsZeroA (x i)) : IsZeroA (g.obj x) :=
  g.isZero_obj.mpr ((g.congr (.of_forall fun i => (len _).isZero (h i))).trans g.bar_zero)

lemma lace {n} {x : ∀ i, ℕ → ℤ → E i} {d : ∀ i k, Mor (x i k 0) (x i (k+1) 0)}
    (h : ∀ i, Laced n (x i) (d i)) :
    Laced n (fun k j => g.obj (fun i => x i k j)) (fun k => g.arrow fun i => d i k) := by
  choose L a b using h
  let w : Lace (fun k j => g.obj (fun i => x i k j)) (fun k => g.arrow fun i => d i k) :=
    { Z := fun k j => g.obj (fun i => (L i).Z k j)
      f := fun k j => g.arrow (fun i => (L i).f k j)
      g := fun k j => g.arrow (fun i => (L i).g k j)
      h := fun k j => g.arrow (fun i => (L i).h k j)
      fg := fun k j => g.arrow_exact (fun i => (L i).fg k j)
      gh := fun k j => g.arrow_exact (fun i => (L i).gh k j)
      hf := fun k j => g.arrow_exact (fun i => (L i).hf k j)
      edge := fun k => (g.arrow_seq _ _).symm.trans (g.arrow_congr (fun i => (L i).edge k)) }
  exact ⟨w,fun j => mist_zero _ (fun i => a i j),fun k n j => mist_zero _ (fun i => b i k n j)⟩

omit [Serre.Available] in
lemma list {α : Type} (l : List α) (f : I → α → ℝ) (h : ∀ j ∈ l, g.bar (fun i => f i j) = 0) :
    g.bar (fun i => (l.map (f i)).sum) = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,g.bar_add,h a (by simp),
      ih (fun j u => h j (by simp [u])),zero_add]

variable {R} {Q : ∀ i, Price (D i)} (m : ∀ i, (R i).Model (Q i))
include m

lemma co : (screen g R).Cohom :=
  fun l _ _ _ _ _ t => g.arrow_exact fun i => (m i).cohom l (TriCat.pi_tri.mp t i)

lemma laced (X : TriCat.pi D) : ((screen g R).rows X).Laced where
  lace t := lace g fun i => (m i).laced t
    ⟨fun j => (tower X).obj j i,fun j => ((tower X).step j).map (TriCat.exact_proj D i)⟩
  span h j z := g.isZero_obj.mpr (le_antisymm
    ((g.le fun i => (m i).span ((D i).pack ((tower X).obj j i)) h).trans_eq
      (list _ _ _ fun l p => g.isZero_obj.mp (z l p))) (g.nonneg fun _ => (len _).nonneg _))


variable {g}

lemma tests {X} (p : (screen g R).Pos X) : (screen g R).Tests X :=
  (laced g m X).exact fun l j h => by rw [Screen.rows_value]; exact Screen.pos_iff_zero.mp p _ _ h

lemma blank {W : TriCat.pi D} (h : g.bar (fun i => (Q i).mass (W i)) = 0) :
    (screen g R).Blank W := by
  intro l j
  rw [← (g.cost_faithful E).eq_zero,cost]
  apply le_antisymm _ (g.nonneg fun _ => (len _).nonneg _)
  have le i : len _ (obs ((R i).view l) (W i) j) ≤ s.K * (Q i).mass (W i) := by
    rw [← (Q i).mass_intShift (W i) j]
    exact ((m i).forward l).cost _
  exact (g.le le).trans_eq (by rw [bar_mul,h,mul_zero])

omit m in
lemma debt {V : TriCat.pi D} (v : (screen g R).Pos V) :
    g.bar (fun i => Screen.Model.debt (R i) (V i)) = 0 := by
  unfold Screen.Model.debt
  rw [bar_mul,bar_mul,bar_sum,Finset.sum_eq_zero,mul_zero,mul_zero]
  intro j hj
  rw [← cost]
  exact (g.cost E).isZero (v.down _ _ (by have := (Finset.mem_Icc.mp hj).2; omega))

lemma judge (ok : s.Ok) {H X L : TriCat.pi D}
    (r : (screen g R).Ready X) (e : ∀ i, (D i).ext (H i) (X i) (L i))
    (h : ∀ i, (Q i).High (3/100) (H i)) (l : ∀ i, (Q i).Low (97/100) (L i)) :
    (screen g R).Up 1 H ∧ (screen g R).Pos L := by
  choose U V t a b using fun i => (m i).box_trunc (X i) 1
  norm_num at a b
  have u : (screen g R).Up 1 U := by
    intro i j hj
    erw [← Screen.rows_value]
    refine (laced g m U).high ok 0 ?_ i j (by omega)
    intro k hk
    erw [Screen.rows_value]
    exact zero g R _ _ _ fun j => a j k (by exact_mod_cast (by omega : -k < 1))
  have c := co g m
  have v : (screen g R).Pos V := by
    obtain ⟨_,_,t⟩ := TriCat.pi_ext.mpr t
    have up : (screen g R).Up 0 V :=
      c.cone_up t.ext (fun i j hj => u i j (by omega)) r.1
    erw [Screen.pos_iff_zero]
    intro i j hj
    erw [← Screen.rows_value]
    refine (laced g m V).concentrate ok ?_ ((c.tests t u).mp r.2) i j hj
    intro k hk
    erw [Screen.rows_value]
    rcases hk.lt_or_gt with hk|hk
    · exact zero g R _ _ _ fun j => b j k (by exact_mod_cast neg_pos.mpr hk)
    · exact up _ _ (by omega)
  choose W f h d using fun i => (m i).mismatch ok (t i) (a i) (b i) (e i) (h i) (l i)
  have w : (screen g R).Blank W :=
    blank m (le_antisymm ((g.le d).trans_eq (debt v)) (g.nonneg fun i => (Q i).mass_nonneg _))
  have sw : (screen g R).Pos ((TriCat.pi D).shift W 1) :=
    Screen.pos_iff_zero.mpr fun i j _ => (w i _).of_iso (obsShift _ _ _ _)
  exact ⟨c.up (TriCat.pi_ext.mpr f) u (fun i j _ => w i j),
    c.pos ((TriCat.pi_ext.mpr h).rot ((TriCat.pi D).shift_one _)) v sw⟩

end Focus

namespace FocusPass

open CategoryTheory.Langlands

variable [BUP.Law] {R : ∀ i, Screen s (C i).triCat (E i)}
  (S : Scope g P R) (F : ∀ i, Projector (R i)) (X : g.Air P)

abbrev pr (X : g.Air P) : TriCat.pi (fun i => (F i).cat) :=
  fun i => (F i).proj.obj (X.1 i)

abbrev view (g) := Focus.screen g (fun i => (F i).screen)

lemma ziff (l j) :
    IsZeroA (obs (S.screen.view l) X.z j) ↔
    IsZeroA (obs ((view F g).view l) (pr F X) j) := by
  simp only [← (g.cost_faithful E).eq_zero,(S.compare l).cost_obs,view,Focus.cost]
  rw [funext fun i => (len _).iso ((F i).obsCompare l (X.1 i) j)]

lemma pos : S.screen.Pos X.z ↔ (view F g).Pos (pr F X) := by
  simp only [Screen.pos_iff_zero,ziff S F]

lemma up (n) : S.screen.Up n X.z ↔ (view F g).Up n (pr F X) := by
  simp only [Screen.Up,ziff S F]

omit [BUP.Law] in
lemma tests : S.screen.Tests X.z ↔ (view F g).Tests (pr F X) := by
  let e l i := ((F i).compare l).app ((C i).triCat.pack (X.1 i))
  refine forall_congr' fun t => ExactChain.iso_iff
    (fun _ => ((S.compare _).app X).trans (g.iso (e _))) ?_
  intro k
  change (S.screen.edge t k).app _ ≫ₐ (((S.compare _).app X).hom ≫ₐ g.arrow _) =
    (((S.compare _).app X).hom ≫ₐ g.arrow _) ≫ₐ g.arrow _
  rw [← Mor.seq_assoc, S.edge, Mor.seq_assoc, Mor.seq_assoc, ← arrow_seq, ← arrow_seq]
  exact congrArg (_ ≫ₐ ·) (g.arrow_congr fun i => (F i).edge t k _)

public lemma judge_tests (p : ∀ i, (R i).Projects (P i)) (v : S.screen.Pos X.z) :
    S.screen.Tests X.z := by
  choose F m using fun i => (p i).exists_sound
  exact (tests S F X).mpr (Focus.tests (fun i => (m i).model) ((pos S F X).mp v))

public lemma judge_cut (p : ∀ i, (R i).Projects (P i)) {a : ℝ} (H L : g.Air P)
    (b : a ∈ Set.Icc (5/100) (95/100))
    (t : ∀ i, (P i).IsCut a (H.1 i) (X.1 i) (L.1 i)) (v : S.screen.Ready X.z) :
    S.screen.Up 1 H.z ∧ S.screen.Pos L.z := by
  choose F m using fun i => (p i).exists_sound
  rw [up S F, pos S F]
  exact Focus.judge (fun i => (m i).model) (p g.u.nonempty.some).ok
    ⟨(up S F X _).mp v.1, (tests S F X).mp v.2⟩
    (fun i => (t i).ext.map (F i).exact)
    (fun i => (m i).above ((P i).high_ge (t i).high) (by linarith [b.1]))
    (fun i => (F i).price.low_mono ((m i).below (t i).low) (by linarith [b.2]))

end FocusPass
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
