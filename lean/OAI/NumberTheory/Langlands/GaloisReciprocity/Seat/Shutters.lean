module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Hall.Resize
public import OAI.NumberTheory.Langlands.Finset.Direct

/-!
# Partitions by orbital masks
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} (S : Seat R K) (p : Nat.Primes)
variable {ι : Type*}

/-- Orbital mask partition, modulo null sets on the support of F. -/
structure Shutters (F : Profile K.G) (M : ι → S.Mask p) : Prop where
  orbital (i) : S.Orbital p (M i)
  cover (e) : ∀ᵐ z ∂K.κ, F z ≠ 0 → ∃! i, z ∈ M i e

theorem orbital_bot : S.Orbital p ⊥ := by
  have h := Orbital.shadow (S := S) (p := p) MeasurableSet.empty 0 (logPrime p - 1)
    (by linarith) (by simp)
  rwa [show S.shadow p ∅ = ⊥ by ext; simp [shadow]] at h

variable {S p}
variable {F G : Profile K.G} {M N : S.Mask p}

theorem Orbital.neg (hm : S.Orbital p M) : S.Orbital p Mᶜ :=
  hm.compl

theorem Orbital.inf (hm : S.Orbital p M) (hn : S.Orbital p N) :
    S.Orbital p (M ⊓ N) :=
  hm.inter hn

theorem Orbital.sup (hm : S.Orbital p M) (hn : S.Orbital p N) :
    S.Orbital p (M ⊔ N) := by
  simpa using (hm.neg.inf hn.neg).neg

variable {w a b : ℝ} {C : R.Bundle} {x : S.Acut C w p a b}
variable (h : S.Hall p w F)

include h in
theorem Hall.clip_sup (hx : S.Zoned C w p a b F x)
    (hm : S.Orbital p M) (hn : S.Orbital p N) :
    x ⊓ S.pane C w p a b F (M ⊔ N) =
      x ⊓ S.pane C w p a b F M ⊔ x ⊓ S.pane C w p a b F N := by
  apply le_antisymm
  · rw [← (h.inf hx (h.zone_pane C a b (hm.sup hn))).2 M hm]
    refine sup_le_sup (inf_le_inf inf_le_left le_rfl) ?_
    rw [inf_assoc, h.pane_inter C a b (hm.sup hn) hm.compl]
    exact inf_le_inf le_rfl (h.pane_mono C a b ((hm.sup hn).inter hm.compl) hn
      (fun _ => .of_forall fun _ _ ⟨k,n⟩ => Or.resolve_left k n))
  · exact sup_le
      (inf_le_inf le_rfl (h.pane_mono C a b hm (hm.sup hn)
        (fun _ => .of_forall fun _ _ => Or.inl)))
      (inf_le_inf le_rfl (h.pane_mono C a b hn (hm.sup hn)
        (fun _ => .of_forall fun _ _ => Or.inr)))

variable {L : ι → S.Mask p}

theorem Orbital.finsup (hl : ∀ i, S.Orbital p (L i)) (s : Finset ι) :
    S.Orbital p (s.sup L) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.orbital_bot p
  | @insert i s _ ih =>
    rw [Finset.sup_insert]
    exact (hl i).sup ih

include h in
theorem Hall.clip_finsup (hx : S.Zoned C w p a b F x)
    (hl : ∀ i, S.Orbital p (L i)) (s : Finset ι) :
    x ⊓ S.pane C w p a b F (s.sup L) =
      s.sup fun i => x ⊓ S.pane C w p a b F (L i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.sup_empty,
      h.pane_empty C a b (S.orbital_bot p) (by simp), inf_bot_eq]
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.clip_sup hx (hl i) (Orbital.finsup hl s), ih]

theorem Shutters.mono (k : S.Shutters p F L) (le : G.toFun ≤ᵐ[K.κ] F) :
    S.Shutters p G L := by
  refine ⟨k.orbital, fun e => ?_⟩
  filter_upwards [le, k.cover e] with z hz hc h
  exact hc (((G.nonneg z).lt_of_ne h.symm).trans_le hz).ne'

namespace Hall

open Langlands

variable (k : S.Shutters p F L)
include h k

theorem pane_off {i j} (ne : i ≠ j) :
    S.pane C w p a b F (L i) ≤ S.pane C w p a b F (L j)ᶜ :=
  h.pane_mono C a b (k.orbital i) (k.orbital j).neg fun e =>
    (k.cover e).mono fun _ hc hz hi hj => ne ((hc hz).unique hi hj)

theorem pane_indep (s : Finset ι) :
    s.SupIndep (fun i => S.pane C w p a b F (L i)) := by
  intro t _ i _ hi
  exact (h.pane_disjoint C a b (k.orbital i)).mono_right
    (Finset.sup_le fun j hj => h.pane_off k (by rintro rfl; exact hi hj))

variable [Fintype ι]

theorem clip_all (hx : S.Zoned C w p a b F x) :
    (Finset.univ.sup fun i => x ⊓ S.pane C w p a b F (L i)) = x := by
  rw [← h.clip_finsup hx k.orbital]
  refine Eq.trans (congrArg (x ⊓ ·) ?_) (inf_eq_left.mpr hx.1)
  apply h.pane_full C a b (Orbital.finsup k.orbital _)
  intro e
  filter_upwards [k.cover e] with z hc hz
  obtain ⟨i, hi, _⟩ := hc hz
  exact Finset.le_sup (f := L) (Finset.mem_univ i) e hi

theorem pane_all : (Finset.univ.sup fun i => S.pane C w p a b F (L i)) = S.aper C w p a b F :=
  le_antisymm (Finset.sup_le fun i _ => h.pane_le C a b (k.orbital i))
    ((h.clip_all k (h.zone_aper C a b)).symm.trans_le (Finset.sup_mono_fun fun _ _ => inf_le_right))

variable {Y Z : ι → S.Acut C w p a b} (hy : ∀ i, Y i ≤ S.pane C w p a b F (L i))
include hy

theorem clip_piece (i) :
    Finset.univ.sup Y ⊓ S.pane C w p a b F (L i) = Y i := by
  classical
  rw [← Finset.insert_erase (Finset.mem_univ i), Finset.sup_insert]
  exact Halves.left (h.pane_disjoint C a b (k.orbital i)) (hy i)
    (Finset.sup_le fun j hj => (hy j).trans (h.pane_off k (Finset.mem_erase.mp hj).1))

theorem rk_pieces : rk (Finset.univ.sup Y) = ∑ i, rk (Y i) :=
  ((h.pane_indep k _).mono (fun i _ => hy i)).rk_sup rk_ap_bot

theorem inf_pieces (hz : ∀ i, Z i ≤ S.pane C w p a b F (L i)) :
    Finset.univ.sup Y ⊓ Finset.univ.sup Z = Finset.univ.sup (fun i => Y i ⊓ Z i) :=
  (h.pane_indep k _).inf_sup_sup (fun i _ => hy i) (fun i _ => hz i)

theorem inf_pieces_zone (hx : S.Zoned C w p a b F x) :
    Finset.univ.sup Y ⊓ x = Finset.univ.sup (fun i => Y i ⊓ x) := by
  conv_lhs => rw [← h.clip_all k hx]
  rw [h.inf_pieces k hy (fun _ => inf_le_right)]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [← inf_assoc, inf_eq_left.mpr (inf_le_left.trans (hy i))]

end Hall

theorem Zoned.finsup {Y : ι → S.Acut C w p a b}
    (hy : ∀ i, S.Zoned C w p a b F (Y i)) (s : Finset ι) :
    S.Zoned C w p a b F (s.sup Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact .bot
  | @insert i s _ ih => rw [Finset.sup_insert]; exact (hy i).sup ih

namespace Hall

variable [Fintype ι] (k : S.Shutters p F L)
include h k

theorem clip_le {y} (hx : S.Zoned C w p a b F x)
    (le : ∀ i, x ⊓ S.pane C w p a b F (L i) ≤ y) : x ≤ y := by
  rw [← h.clip_all k hx]
  exact Finset.sup_le fun i _ => le i

theorem clip_ext {y} (hx : S.Zoned C w p a b F x) (hy : S.Zoned C w p a b F y)
    (eq : ∀ i, x ⊓ S.pane C w p a b F (L i) = y ⊓ S.pane C w p a b F (L i)) :
    x = y :=
  (h.clip_le k hx (fun i => (eq i).trans_le inf_le_left)).antisymm
    (h.clip_le k hy (fun i => (eq i).symm.trans_le inf_le_left))

theorem rk_clips (hx : S.Zoned C w p a b F x) :
    ∑ i, rk (x ⊓ S.pane C w p a b F (L i)) = rk x := by
  conv_rhs => rw [← h.clip_all k hx]
  exact (h.rk_pieces k (fun _ => inf_le_right)).symm

end Hall
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
