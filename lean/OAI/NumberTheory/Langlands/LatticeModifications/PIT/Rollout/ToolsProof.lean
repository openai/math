module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-! # Annual roller toolkit -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
open Supply
open scoped Ac

variable {I : Type} (M : Machine I) (i : I)
local notation "B" => M.bench i
local notation "N" => M.N i
local notation "R" => M.R i

section support
variable {t : (M.bench i).S.Region}

private lemma regrade {g h : Grade} {x y : N} {f : Car R (B).A g x y}
    (hf : (B).s.Supports t f.arr) (e : g = h) :
    (B).s.Supports t (f.regrade e).arr := by cases e; exact hf

variable {p q : Pkt (M.N i) Grade} {f : Mat (M.R i) (M.bench i).A p q}

lemma held_wl (h : Held M i t f) (r) : Held M i t (f.wl r) := by
  rintro ⟨a,u⟩ ⟨b,v⟩
  obtain rfl|e := eq_or_ne a b
  · rw [Mat.wl_same,Ent.wl]
    exact regrade M i (((h u v).wl _).seq ((B).s.supports_passive _ _)) _
  · rw [Mat.wl_ne _ _ _ _ e]
    exact (B).s.supports_zero ..


lemma held_wr (h : Held M i t f) (r) : Held M i t (f.wr r) := by
  rintro ⟨u,a⟩ ⟨v,b⟩
  obtain rfl|e := eq_or_ne a b
  · rw [Mat.wr_same,Ent.wr]
    refine regrade M i ?_ _
    exact ((B).s.supports_passive _ _).seq
      ((((h u v).wl _).seq ((B).s.supports_passive _ _)).seq ((B).s.supports_passive _ _))
  · rw [Mat.wr_ne _ _ _ _ e]
    exact (B).s.supports_zero ..

end support

variable (s : Pkt (M.N i) Grade)

section box
variable {x y z : Atom (M.N i) Grade}

abbrev box (f : Ent R (B).A x y) : Mat R (B).A (.single x) (.single y) := fun _ _ => f

lemma box_id (x) : box M i (Ent.id _ _ x) = Mat.id _ _ _ :=
  Mat.ext (by rintro ⟨⟩ ⟨⟩; rw [Mat.id_same]; rfl)

lemma box_seq (f : Ent R (B).A x y) (g : Ent R (B).A y z) :
    box M i (f.seq g) = (box M i f).seq (box M i g) := by
  let : Unique (Pkt.single y).idx := inferInstanceAs (Unique Unit)
  exact Mat.ext (fun _ _ => by rw [Mat.seq_at,Fintype.sum_unique]; rfl)

abbrev packed (f : Ent R (B).A x y) (p) :=
  ((box M i f).wl s).wr p

lemma edge_def (f : Ent R (B).A x y) (p) :
    edge M i s f p = M.fire i (packed M i s f p) := rfl

end box

section diag
variable (g : Grade) (p : Pkt (M.N i) Grade) {x y : M.N i} (u : (M.bench i).Arr x y)

lemma off (j k : Pos M i s p) (h : j ≠ k) :
    (packed M i s (add M i g u) p).at j k = 0 := by
  obtain ⟨⟨a,⟨⟩⟩,b⟩ := j
  obtain ⟨⟨c,⟨⟩⟩,d⟩ := k
  obtain rfl|e := eq_or_ne b d
  · have n : a ≠ c := by rintro rfl; exact h rfl
    rw [packed,Mat.wr_same,Mat.wl_ne _ _ _ _ n,Ent.wr_zero]
  · exact Mat.wr_ne _ _ _ _ e

lemma diag (j : Pos M i s p) :
    ((packed M i s (add M i g u) p).at j j).eval = col M i s g p u j := by
  obtain ⟨⟨a,⟨⟩⟩,b⟩ := j
  rw [packed,Mat.wr_same,Mat.wl_same]
  change ((((add M i g u).wl (s.term a)).wr (p.term b))).eval = _
  rw [add,Ent.wl_ofEq,Ent.wr_ofEq,Ent.ofEq,Ent.eval,Car.act_regrade]
  exact Car.act_pure ..

end diag

lemma facts : Facts M i s where
  id x p := by
    rw [edge_def,packed,box_id,Mat.wl_id,Mat.wr_id]
    exact M.fire_id ..
  seq f g p := by
    rw [edge_def,packed,box_seq,Mat.wl_seq,Mat.wr_seq]
    exact M.fire_seq ..
  support f p h :=
    M.supports_fire i _ (held_wr _ _ (held_wl _ _ (fun _ _ => h) s) p)
  ray_support _ _ _ g _ h :=
    M.supports_fire i _ (held_wl _ _ h _)
  slide f g t u v := by
    have h : ((box M i f).wl s).Commute g := fun j k a b =>
      (held_wl M i (t := t) (f := box M i f) (fun _ _ => u) s j k).commute (v a b) disjoint_compl_right
    rw [edge_def,edge_def,packed,packed,ray,ray,← M.fire_seq,← M.fire_seq]
    rw [h.interchange]
  post_add g p _ _ u j := by
    rw [edge_def,post,M.into_fire]
    erw [Finset.sum_eq_single j]
    · rw [diag]
    · intro _ _ n
      rw [off _ _ _ _ _ _ _ _ (Ne.symm n),Ent.eval_zero,Mor.zero_seq]
    · exact fun h => False.elim (h <| Finset.mem_univ _)

public theorem tools : Tools := ⟨fun _ _ _ => facts ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
