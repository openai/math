module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Annual
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
Finite packing into a diagonal bus.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

universe u
variable {I : Type u} {U : UFrame I} (S : Sound U)
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, Tau (C i)]
  [Serre.Available.{u}] {X : ∀ i, C i}
  {ν : Type} [Fintype ν]

/-- Diagonal-packing inclusion. -/
def pocket (r : ν) (x : S.Pic X) : S.Pic (fun i => Diagonal.carrier ν (X i)) :=
  Snapshot.push (S.shutter _) (S.map (fun i => Diagonal.incl (X i) r)) x

/-- Finite packing. -/
def rack (x : ν → S.Pic X) :=
  Finset.univ.sup fun r => pocket S r (x r)

variable {S} {x : ν → S.Pic X} {raw : ν → ∀ i, Sb (X i)}

omit [Fintype ν] in
private lemma shows_sum (h : ∀ r, S.Shows (raw r) (x r)) (t : Finset ν) :
    S.Shows (fun i => t.sup (fun r => raw r i)) (t.sup x) := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sup_empty]; exact S.shows_bot
  | insert a s ha ih =>
    simp only [Finset.sup_insert]
    exact (h a).sup ih

lemma shows_rack (h : ∀ r, S.Shows (raw r) (x r)) :
    S.Shows (fun i => Sb.prodPi (fun r => raw r i)) (rack S x) := by
  refine (shows_sum (fun r => (h r).push (fun i => bipro.incl (fun _ => X i) r)) Finset.univ).congr ?_
  filter_upwards with i
  apply eq_of_forall_ge_iff
  intro T
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Mor.push_le_iff,
    Sb.prodPi_le_iff]

variable (S)

lemma rack_bot : rack S (fun _ : ν => (⊥ : S.Pic X)) = ⊥ :=
  (shows_rack (fun _ => S.shows_bot)).eq S.shows_bot (.of_forall fun _ => Sb.prodPi_bot _)

variable (x) (y : ν → S.Pic X)

lemma rack_sup : rack S (fun r => x r ⊔ y r) = rack S x ⊔ rack S y := by
  choose Xf hx using fun r => S.exists_shows (x r)
  choose Yf hy using fun r => S.exists_shows (y r)
  exact (shows_rack (fun r => (hx r).sup (hy r))).eq ((shows_rack hx).sup (shows_rack hy))
    (.of_forall fun _ => Sb.prodPi_sup ..)

lemma rack_inf : rack S (fun r => x r ⊓ y r) = rack S x ⊓ rack S y := by
  choose Xf hx using fun r => S.exists_shows (x r)
  choose Yf hy using fun r => S.exists_shows (y r)
  exact (shows_rack (fun r => (hx r).inf (hy r))).eq ((shows_rack hx).inf (shows_rack hy))
    (.of_forall fun _ => Sb.prodPi_inf ..)

lemma rack_mono : Monotone (rack S (X := X) (ν := ν)) := by
  intro x y h
  apply sup_eq_right.mp
  rw [← rack_sup]
  exact congrArg _ (funext fun r => sup_eq_right.mpr (h r))

lemma rack_lower (t : ℝ) : rack S (fun r => lower t (x r)) = lower t (rack S x) := by
  choose f h using fun r => S.exists_shows (x r)
  refine (shows_rack (fun r => (h r).lower t)).eq ((shows_rack h).lower t) (.of_forall fun i => ?_)
  rw [← bipro.push_prodPi]
  congr 1
  exact bipro.ext_in fun j => by rw [bipro.map_proj, tau_nat]

lemma rank_rack : rk (rack S x) = ∑ r, rk (x r) := by
  choose f h using fun r => S.exists_shows (x r)
  refine tendsto_nhds_unique (shows_rack h).tendsto ?_
  refine (tendsto_finsetSum Finset.univ (fun r _ => (h r).tendsto)).congr' (.of_forall fun i => ?_)
  rw [← Finset.sum_div]
  exact congrArg (· / _) ((len (C i)).sb_prodPi _).symm

lemma gap_rack : gap (rack S x) (rack S y) = ∑ r, gap (x r) (y r) := by
  unfold gap
  rw [← rack_inf, rank_rack, rank_rack, Finset.sum_sub_distrib]

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
