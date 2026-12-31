module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier.Casual
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Beamlet.Playing
import all OAI.NumberTheory.Langlands.LatticeModifications.Pair.Panel.PlateModel
import all OAI.NumberTheory.Langlands.LatticeModifications.Pair.Plate.PlateFund
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.Price.Scale

/-!
# Funding from estimates

We scale the price on the finite probe category so mass comparison
works with the small absolute constant (`4`) required for the outgoing
estimate. At scaled mass, length cost per point is at most 1; the
other direction of mass comparison, and the ratio of finite probe
mass to box observation mass, are then bounded by `L*L`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier

namespace Casual

open DG Probe _root_.CategoryTheory Panel Plate

variable {d : ℕ} {L : ℝ} {A : DGCat.{0}} [Stable A] {C : TriCat.{0}}
    {p : Plate d 0} {F : C ⥤ (cat ℚ (one d) A).triCat}
    {P : Price A.triCat} {V : Price C} {Q : Price (cat ℤ (one d) A).triCat}

lemma of_estimates {M} (est : Estimates p F P V Q M)
    (two : 2 ≤ L) (high : (d : ℝ) + 1 ≤ L) (cost : M ≤ L) :
    Casual p F P V Q L where
  phase := est.projection.sends.mono (by norm_num)
  forward X := (est.projection.cost _).trans (mul_le_mul_of_nonneg_right two (V.mass_nonneg X))
  back X := (est.projection.recover X).trans (mul_le_mul_of_nonneg_right two (Q.mass_nonneg _))
  finite := {
    left_lower h := fun _ l => est.finite.left_lower h (by linarith)
    left_upper i h := P.low_mono (est.finite.left_upper i h) (by linarith)
    right_lower i h := fun _ l => est.finite.right_lower i h (by linarith)
    right_upper h := Q.low_mono (est.finite.right_upper h) (by linarith)
  }
  eval_mass i X := (est.bounded.mass i X).trans (mul_le_mul_of_nonneg_right cost (Q.mass_nonneg _))
  eval_phase i := (est.bounded.phase i).mono high
  box_mass x hx {_ _} he h :=
    (est.bounded.box_mass x hx he h).trans (mul_le_mul_of_nonneg_right cost he)

/-! ## Budget -/

structure Funds (L : ℝ) (s : Panel (one d)) (b : Budget) : Prop where
  pos : 0 < L
  reps : L * L ≤ 1 / 1000 * b.repeatBox
  depth : L < b.depth
  K : L * L ≤ b.K
  card (l : s.Label) : (Nat.card (Index b l) : ℝ) ≤ b.K
  both (l : s.Label) : (Nat.card (Index b l) : ℝ) * (L * L) ≤ b.K

lemma fund (s : Panel (one d)) (l : 1 ≤ L) (N : ℕ) (large : 1000 * L * L ≤ N) :
    ∃ b : Budget, b.repeatBox = N ∧ Funds L s b := by
  obtain ⟨m, hm⟩ := exists_nat_gt L
  obtain ⟨K, h⟩ := (Set.finite_range (fun j : s.Label =>
    Nat.card (Index ⟨N,m,0⟩ j) * (L*L))).bddAbove
  let b : Budget := ⟨N, m, max K (L*L)⟩
  have both (j : s.Label) : Nat.card (Index b j) * (L * L) ≤ b.K := by
    have := (h (Set.mem_range_self j)).trans (le_max_left _ (L*L))
    cases j <;> exact this
  refine ⟨b, rfl, one_pos.trans_le l, ?_, hm, le_max_right .., fun j => ?_, both⟩
  · change _ ≤ _ * (N:ℝ)
    linarith
  · exact le_trans (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le l l))
      (both j)

variable {b : Budget} (f : Funds L p.panel b)
include f

lemma Funds.rep : 0 < b.repeatBox := by
  have h := (mul_pos f.pos f.pos).trans_le f.reps
  exact_mod_cast (show (0:ℝ) < b.repeatBox by linarith)

lemma Funds.ok : (p.panel.format b).Ok :=
  Panel.ok ((mul_pos f.pos f.pos).trans_le f.K) f.rep

/-! ## Model -/

variable {E : Ac.{0}} [Abel E] [Measured E] {H : AF A.triCat.ac E}
    (z : P.Zeroth H) (h : Casual p F P V Q L)

local notation "Q'" => Q.scale L 0
local notation "Δ" => tests ℤ (one d) A
local notation "S" => Raster.screen (raw p.panel H) b

include z h

lemma cost (l : p.panel.Label) (X) :
    len E ((S).view l ((cat ℤ (one d) A).triCat.pack X)) ≤ Nat.card (Index b l) * (Q').mass X := by
  let := Fintype.ofFinite (Index b l)
  rw [(raw p.panel H).length, Panel.cost, finsum_eq_sum_of_fintype, Price.scale_mass _ f.pos]
  calc
    _ ≤ ∑ _ : Index b l, L * Q.mass X :=
      Finset.sum_le_sum fun i _ =>
        (z.length_le_mass ((Δ (entry b l i).val).obj X)).trans
          (h.eval_mass ((entry b l i).property ()) X)
    _ = _ := by simp [Nat.card_eq_fintype_card]

lemma sends (l : p.panel.Label) : Forward Q' ((S).view l) b.depth b.K where
  cost X := (cost f z h l X).trans (mul_le_mul_of_nonneg_right (f.card l) ((Q').mass_nonneg _))
  above {X t} high := by
    rw [Price.scale_ge, sub_zero] at high
    exact (label_above z).mpr fun i =>
      ((h.eval_phase ((entry b l i).property ())).mono f.depth.le).ge high
  below {X t} low := by
    rw [Price.scale_low, sub_zero] at low
    exact (label_below z).mpr fun i =>
      ((h.eval_phase ((entry b l i).property ())).mono f.depth.le).low low

variable {l : p.panel.Label} {x : Width} {n : ℕ} (o : Over b l x n)
    {X : (cat ℤ (one d) A).triCat} {a : ℝ}
include o

lemma cost_back (hx : x = origin ∨ x = last d p.top)
    {c : ℝ} (cst : L * L ≤ c * n) (X) :
    (Q').mass X ≤ c * total ((S).view l) X := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast o.pos
  let T := total ((S).view l) X
  have nn : 0 ≤ T := le_trans (mul_nonneg pn.le (P.mass_nonneg _)) (large z o X x (corner _ _))
  have nt : 0 ≤ T / n := by positivity
  rw [Price.scale_mass _ f.pos]
  calc
    _ ≤ L * (L * (T / n)) := mul_le_mul_of_nonneg_left (h.box_mass x hx nt
      (fun y hy => (le_div_iff₀' pn).mpr (large z o X y hy))) f.pos.le
    _ ≤ c * n * (T / n) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right cst nt
    _ = c * T := by rw [mul_assoc, mul_div_cancel₀ _ pn.ne']

omit f h in
lemma all_ge (u : Above ((S).view l) a X) (i) (g : i ∈ box (one d) x) :
    P.Ge a ((Δ i).obj X) :=
  let ⟨j, e⟩ := o.get i g
  e ▸ (label_above z).mp u j

omit f h in
lemma all_low (u : Below ((S).view l) a X) (i) (g : i ∈ box (one d) x) :
    P.Low a ((Δ i).obj X) :=
  let ⟨j, e⟩ := o.get i g
  e ▸ (label_below z).mp u j

omit z in
lemma orth (i) (g : i ∈ box (one d) x) :
    Q.Strict P (Δ i) b.depth := by
  obtain ⟨j, rfl⟩ := o.get i g
  exact (h.eval_phase ((entry b l j).property ())).strict f.depth

variable [BoxedAPI]

lemma coarse_above (u : Above ((S).view l) a X) :
    (Q').Ge (a - b.depth) X := by
  obtain ⟨B, hi, lo⟩ := (BoxedAPI.boxed (one d) A).cuts x P.toCuts
  rw [Price.scale_ge, sub_zero]
  intro r lt
  exact Q.high_of_orth fun Y y => B.orth
    ((hi (r + b.depth) X).mpr fun i g => all_ge z o u i g (by linarith))
    ((lo _ Y).mpr fun i g => (orth f h o i g).low y)

lemma coarse_below (u : Below ((S).view l) a X) :
    (Q').Low (a + b.depth) X := by
  obtain ⟨B, hi, lo⟩ := (BoxedAPI.boxed (one d) A).cuts x P.toCuts
  rw [Price.scale_low, sub_zero]
  exact Q.low_of_orth fun Y y => B.orth
    ((hi a Y).mpr fun i g => by simpa using (orth f h o i g).high y)
    ((lo _ X).mpr (all_low z o u))

omit o

lemma to_model : (S).Model Q' := by
  have lhs : Over (p := p.panel) b .box origin b.repeatBox := over_box _ _ f.rep
  have rhs : Over (p := p.panel) b .right (last d p.top) 1 := over_right _ _
  exact {
    cohom := (raw p.panel H).cohom b fun x _ _ _ _ _ t => z.exact (eval_exact _ _ _ _ t)
    laced := raw_laced (fun _ _ _ _ _ t => z.exact t) b
    span := (raw p.panel H).span b
    forward := sends f z h
    box := {
      cost := cost_back f z h lhs (.inl rfl) f.reps
      above u := by
        rw [Price.scale_ge, sub_zero]
        exact h.finite.left_lower (all_ge z lhs u)
      below u := coarse_below f z h lhs u
    }
    right := {
      cost := cost_back f z h rhs (.inr rfl) (by rw [Nat.cast_one, mul_one]; exact f.K)
      above u := coarse_above f z h rhs u
      below u := by
        rw [Price.scale_low, sub_zero]
        exact h.finite.right_upper (all_low z rhs u)
    }
    box_below := fun low => (label_below z).mpr fun i => h.finite.left_upper (lhs.inside i)
      (by rwa [Price.scale_low, sub_zero] at low)
    box_trunc := truncates z lhs
    right_trunc := truncates z rhs
  }

/-! ## Projection -/

lemma projects
    (enh : ∃ D : DGCat.{0}, ∃ _ : Stable D, D.triCat = C)
    (e : TriCat.Exact F) {r : Raster p.panel C E} (ag : r.Agrees (p.draw e H)) :
    (r.screen b).Projects V := by
  have ex : @TriCat.Exact C (cat ℤ (one d) A).triCat (π p F) :=
    e.comp (p.zoom.mesh ..).exact
  have eq : p.draw e H = pre ex (raw p.panel H) := by
    rw [draw_wide, wide, raw_eq]
    exact ink_comm (p.zoom.ints.panel_res (one d) A) rfl e (p.zoom.mesh ..).exact _ _ H
  rw [eq] at ag
  obtain ⟨ai, he⟩ := ag
  let proj : Projector (r.screen b) := {
    cat := _
    price := Q'
    proj := π p F
    exact := ex
    screen := S
    compare l := sumAI (fun i => ai (entry b l i))
    edge i k X := matrix_natural _ _ _ _ fun a b => he i k a b X
  }
  have charge (X) : (Q').mass ((π p F).obj X) ≤ L * L * V.mass X := by
    rw [Price.scale_mass _ f.pos, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.forward X) f.pos.le
  refine ⟨enh,f.ok,proj,to_model f z h,?_,?_,?_,?_,?_⟩
  · intro X a u
    change (Q').Ge _ _
    rw [Price.scale_ge, sub_zero]
    exact h.phase.ge u
  · intro X a u
    change (Q').Low _ _
    rw [Price.scale_low, sub_zero]
    exact h.phase.low u
  · intro X
    exact (charge X).trans (mul_le_mul_of_nonneg_right (f.K.trans (le_max_right ..))
      (V.mass_nonneg X))
  · intro X
    have g : V.mass X ≤ (Q').mass ((π p F).obj X) := by
      rw [Price.scale_mass _ f.pos]
      exact h.back X
    exact g.trans (le_mul_of_one_le_left ((Q').mass_nonneg _) (by norm_num))
  · intro i X
    refine (cost f z h i ((π p F).obj X)).trans ((mul_le_mul_of_nonneg_left (charge X)
      (Nat.cast_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((f.both i).trans (le_mul_of_one_le_left
      f.ok.cost.le (by norm_num))) (V.mass_nonneg X)

end Casual

open Casual Probe

public theorem casualLaw [BoxedAPI] : CasualLaw where
  issue d n dn {L} l N large := by
    let sample : Plate d 0 := ⟨1,one_pos,n,dn,⟨0,0,0⟩⟩
    obtain ⟨b,rep,f⟩ := fund sample.panel l N large
    have any {p : Plate d 0} (top : p.top = n) : Funds L p.panel b :=
      (show sample.panel = p.panel by cases p; cases top; rfl) ▸ f
    refine ⟨b,rep,?_,?_⟩
    · intro p D A _ _ E _ _ P H z F e r ag V Q h top
      exact projects (any top) z h ⟨D,inferInstance,rfl⟩ e ag
    · intro _ _ _ I U f' F m O g a v t r p h V Q est top
      exact ⟨v.prints t r h, projects (any top) g.ready.tails.zeroth est
        ⟨_,inferInstance,rfl⟩
        (g.gauge.look.exact.comp (t.pencil.light _).exact) (t.agrees r h _)⟩
  from_estimates h _ two high cost := of_estimates h two high cost

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier
