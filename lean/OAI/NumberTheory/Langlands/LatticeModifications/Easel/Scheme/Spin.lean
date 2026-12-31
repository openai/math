module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Session

/-!
# Ordinary free insertion and bank prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

open Filter
open scoped Topology


variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    {r : I → RateCard} {c : ∀ i, Cost (N i)}

lemma spin {P : Shelf} (j : Job) {b : ∀ i, Book (N i) Badge}
    (h : Joint U P j.t r c b) :
    ∀ᶠ i in U.f, Spin P (c i) (b i) (r i) j := by
  have z : ∀ᶠ i in U.f, ∀ X ∈ P.inventory.powerset, ∀ Y ∈ P.inventory.powerset,
      P.Multi X → P.Multi Y → Disjoint X Y → P.Lags Y X →
      UpTo j.L (X ∪ Y) → Balanced Y →
      Insert.Single (c i) ((b i).mul X Y (X ∪ Y)) none (j.e * (r i).unit X) := by
    simp only [eventually_all_finset,eventually_all]
    rintro X - Y - a b d l e ⟨_,p,-,f⟩
    filter_upwards [h.trim j.Lpos j.epos (half_pos p) X Y a b d l e f] with i g
    intro _ _ u o k v t
    rcases k with k|⟨_,⟨⟩,-⟩
    exact g u o (.inl k) v t
  filter_upwards [z] with i g
  constructor
  intro X Y x y
  exact g X (mem_powerset.mpr x.sub) Y (mem_powerset.mpr y.sub) x y

lemma tag_mem (s : m.slots = S.face.slots) :
    S.tag d (m.token S.col.1) ∈ S.base d m.word :=
  mark_base s ▸ mem_singleton_self _

lemma ratio (j : Job) (p : S.Legible d T) (h : T.Prices U r) :
    ∀ᶠ i in U.f, ∀ A m, TestWord S.face T.kit j.R A m →
      ∀ b : Bank, b.Fits T.kit A m → b.ratio (S.scale d (r i)) m ≤ 5*j.e := by
  have e : 0 < 5*j.e := mul_pos (by norm_num) j.epos
  let u := (5*j.e) / (T.kit.tokens.card + 1 : ℝ)
  have up : 0 < u := div_pos e (by positivity)
  have z : ∀ᶠ i in U.f, ∀ x ∈ T.badges, ∀ y ∈ T.badges,
      x.slot = y.slot → T.lags x y → (r i).rate x ≤ u * (r i).rate y := by
    simp only [eventually_all_finset,eventually_all]
    intro x a y b g k
    exact ((h x a y b g k).eventually (gt_mem_nhds up)).mono
      fun i g => ((div_lt_iff₀ ((r i).pos y)).mp g).le
  filter_upwards [z] with i g A m a b f
  have s l : (b.mark l).slots = S.face.slots := f.1.trans a.slots
  let x l := (b.mark l).token S.col.1
  have legal l := (b.subset l).trans (f.2.1.trans a.valid)
  have word l : x l ∈ b.word l := by unfold Bank.word; rw [word_one (s l)]; exact mem_singleton_self _
  have xi : Function.Injective x :=
    fun l k e => by_contra fun n =>
      disjoint_left.mp (b.disjoint n) (word l) (e.symm ▸ word k)
  have size : b.n ≤ T.kit.tokens.card := by
    have sub : univ.image x ⊆ T.kit.tokens := image_subset_iff.mpr fun l _ => legal l (word l)
    simpa [card_image_of_injective _ xi] using card_le_card sub
  have cost l : (S.scale d (r i)).unit (b.mark l) ≤ u * (S.scale d (r i)).unit m := by
    rw [scale_eq (s l), scale_eq a.slots]
    have c := tag_mem (d := d) (s l)
    have t := tag_mem (d := d) a.slots
    exact g _ (p.base (legal l) c) _ (p.base (a.marked.subset.trans a.valid) t)
      rfl (base_lags (f.2.2.mono (b.subset l) Subset.rfl) c t)
  have pos := (S.scale d (r i)).unit_pos m
  rw [Bank.ratio,div_le_iff₀ pos]
  refine le_trans (sum_le_sum fun l _ => cost l) ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ pos.le
  unfold u
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm _ (5*j.e)]
  exact mul_le_mul_of_nonneg_left (le_trans (Nat.cast_le.mpr size) (by linarith)) e.le

lemma setup (j : Job) {w₀ w : ∀ i, Weave (N i) Badge} {V}
    (p : S.Legible d T)
    (f : T.kit.tokens.card * (dials d).drift ≤ 1)
    (h : Oracle U (T.shelf S.face) j.t r c w₀ V)
    (k : ∀ᶠ i in U.f, (w₀ i).b = (w i).b)
    (t : ∀ᶠ i in U.f, Installation T.badges (c i) (w i)) :
    ∀ᶠ i in U.f, S.Setup d T (r i) (c i) (w i) j := by
  have o : T.Prices U r := fun _ a _ b => h.core.speed a b
  filter_upwards [k,t,o.sorted,swivel j h.joint,spin j h.joint,ratio j p o] with i k t u v w' b
  exact ⟨p,t,u,f,k ▸ v,k ▸ w',fun x => b _ _ x⟩

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
