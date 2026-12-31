module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Source
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TieFine
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Day

/-!
# Joined cost from single measurements

A flash is an energy polarization with exactly k entries paying
the second price. Take single flashes at each teller. The union of
disjoint sales has the expected energy, since the row contributions
of each teller see no difference from other vertical fees.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open AG

variable {R : Roster} {S : Shape R} {A : Ordnance S}
variable {p : Birch A} {a : Aperture S} {μ : Set A.D.D → ℝ} (e : A.Epoch)
variable {X : A.Rig}

def rays (w) (c : VDivR X.farm.param) (k : ℕ) :=
  List.replicate (S.dim-k) (X.farm.hrz w) ++
    List.replicate k (X.farm.hrz w - X.farm.cl c)

def Epoch.flash (w : S.Panel → ℝ) (d c : VDivR X.farm.param) (k : ℕ) : ℝ :=
  ∑ j, A.depth * ((e.seed X).row j).eval d * (e.seed X).mass (rays w c k) j

def Epoch.Shoots (μ) (X : A.Rig) (b : Basin A.D S) (d : VDivR X.farm.param) :=
  ∀ w t k, k ≤ S.dim →
    e.flash w d (t • d) k =
      if k = S.dim then b.cap * b.rank μ R.wellVol t else 0

variable {W : Founts S} {I : Type} [Fintype I]

namespace Birch.Lot
variable {l : Lot X I} (h : p.Source a W) (g : l.Fresh p)

include h g in
private lemma other {x i} (day : X.farm.Day S.dim) (pos : x ∈ X.farm.supp (l.d i)) :
    X.farm.cl l.bill - X.farm.cl (l.slope i • l.d i) ∈
      (X.farm.special.gd.weakAt x).lineal := by
  classical
  have eff j := h.eff (g.tells j)
  rw [bill,map_sum,← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine Submodule.sum_mem _ (fun j hj => ?_)
  rw [map_smul]
  have dis := h.localizes (g.tells i) (g.tells j) (g.different (Finset.mem_erase.mp hj).1.symm)
  exact Submodule.smul_mem _ _ ⟨day.weakAt (eff _) (dis.notMem_of_mem_left pos),
    X.farm.dayCross day.good (eff _) (eff _) dis.le_compl_right pos⟩

private lemma repeat_pair {α : Type*} {r : α → α → Prop} {a b : α} (h : r a b) (n) :
    List.Forall₂ r (List.replicate n a) (List.replicate n b) := by
  induction n with
  | zero => exact .nil
  | succ n ih => rw [List.replicate_succ,List.replicate_succ]; exact .cons h ih

private lemma glue {α : Type*} {r : α → α → Prop} {a b c d}
    (h : List.Forall₂ r a b) (k : List.Forall₂ r c d) : List.Forall₂ r (a++c) (b++d) := by
  induction h with
  | nil => exact k
  | cons p _ ih => exact .cons p ih

include h g in
lemma solo (w i k) :
    e.flash w (l.d i) l.bill k =
      e.flash w (l.d i) (l.slope i • l.d i) k := by
  have day := e.armed.policy.day X
  refine Finset.sum_congr rfl (fun j _ => ?_)
  let y := (e.seed X).row j
  have eff := h.eff (g.tells i)
  have nn : 0 ≤ y.eval (l.d i) := nonneg_of_mul_nonneg_right
    (h.range (g.tells i) y).1 A.positive
  rcases nn.eq_or_lt with eq | pos
  · rw [show ((e.seed X).row j).eval _ = _ from eq.symm,mul_zero,zero_mul,zero_mul]
  apply congrArg
  refine (e.seedHonest X).mass_congr (glue (repeat_pair ?_ _) (repeat_pair ?_ _))
  · rw [sub_self]
    exact ⟨fun _ _ => zero_mem _, fun _ _ => zero_mem _⟩
  rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_left]
  have mem := (y.center_mem day.good.toRegular eff).mpr pos
  have cl := eff.closed day.good.toRegular
  refine ⟨fun _ hx => ?_,fun _ hx => (other h g day (hx.mem_closed cl mem)).1⟩
  rw [← neg_sub]
  exact (other h g day (hx.mem_closed cl mem)).2

set_option backward.isDefEq.respectTransparency.types false in
lemma all_fees (l : Lot X I) (w k) :
    e.flash w l.bill l.bill k =
      ∑ i, l.slope i * e.flash w (l.d i) l.bill k := by
  simp only [Epoch.flash, bill, map_sum,map_smul,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma algebra (b : Basin A.D S) (t : ℝ) :
    t * (b.cap * b.rank μ R.wellVol t) / (S.dim+1 : ℝ) =
      b.energy μ R.wellVol t := by
  rw [Basin.energy,Basin.rank,pow_succ,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,div_mul_eq_div_div]
  ring

variable {e}

include h g
set_option backward.isDefEq.respectTransparency.types false in
lemma price (test : ∀ i, e.Shoots μ X (l.basin i) (l.d i)) : l.Price e μ a where
  zone := h.aperture g
  rank w i := by
    have r := (solo e h g w i S.dim).trans
      ((test i w (l.slope i) _ le_rfl).trans (ite_eq_left rfl))
    simp only [Epoch.flash,rays,Nat.sub_self,List.replicate_zero,List.nil_append] at r
    unfold Farm.Crop.load
    rw [show (e.ledger.crop X).dim = _ from e.seedDim X]
    exact r
  pay w := by
    rw [Farm.Crop.delta,show (e.ledger.crop X).dim = _ from e.seedDim X]
    simp only [map_zero,sub_zero]
    change (∑ k ∈ _, e.flash w l.bill l.bill k) / _ = _
    rw [Finset.sum_eq_single S.dim]
    · rw [all_fees,Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [solo e h g,test i _ _ _ le_rfl,ite_eq_left rfl,algebra]
    · intro k hk ne
      rw [all_fees]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [solo e h g,test i _ _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),ite_eq_right ne,mul_zero]
    · simp

end Birch.Lot

def Epoch.FlashPass (μ : Set A.D.D → ℝ) : Prop :=
  ∀ (X : A.Rig) {b : Basin A.D S} {d g}, b.Valid → VDivR.Eff d →
    Sprinkler b g X d → e.Shoots μ X b d

lemma Birch.Source.sells (h : p.Source a W) (test : e.FlashPass μ) :
    p.Sells e μ a where
  issues := h.issues
  valid := h.valid
  mild := h.mild
  pull := h.pull
  eff := h.eff
  range := h.range
  localizes := h.localizes
  read := h.read
  price g := Lot.price h g fun i => by
    have m := g.tells i
    obtain ⟨_,s⟩ := h.slice m
    exact test _ (h.valid m) (h.eff m) s

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
