module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Office.Seal

/-!
# Nobility in the ambient tape
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections Fwd.Delivery
open scoped Ac
variable {A : Arith} [A.Full] {P : PrimePlaces A} {t : Terrain} {L : ℝ} {T : ETape P L}

namespace Letter

open Classical in
def rate (x : Letter t T) : ℝ := if h : x.Noble then h.1.choose else 0

open Classical in
def base (x : Letter t T) : ∀ w, (T.T w).Cut :=
  if h : x.Noble then h.1.choose_spec.2.choose else ⊥

variable {x : Letter t T}

lemma Noble.size (h : x.Noble) : x.Size x.rate := by
  rw [rate,dite_eq_left h]
  exact h.1.choose_spec.1

lemma Noble.back (h : x.Noble) : x.Backing x.rate x.base := by
  rw [rate, base, dite_eq_left h, dite_eq_left h]
  exact h.1.choose_spec.2.choose_spec

lemma Noble.peer (h : x.Noble) : ∃ y : Letter t T, y.Noble ∧ x.Dry y := by
  obtain ⟨e,y,f,c⟩ := h
  exact ⟨y,⟨f, x,e,fun i => (c i).symm⟩,c⟩

end Letter

namespace Office

open Combinatorics.Langlands

variable (h : Office T)
include h

lemma top_rank {w} (hw : 0 ≤ w) : rk (⊤ : (T.T w).Cut) = w := by
  rw [Sb.rk_top]
  have e := h.v.rank hw
  rw [h.m,one_mul] at e
  exact e

lemma fill (t : Terrain) {r : ℝ} (hr : 0 < r) :
    ∃ B : t.Frame L, B.val.mass = r := by
  let I : FBand L := ⟨0,min t.L L,lt_min t.L_pos h.v.pos, by simp⟩
  have e : I.len ≤ t.L := by simp [FBand.len, I]
  exact ⟨⟨⟨I,_,div_pos hr I.len_pos⟩,e.trans_lt (by linarith [t.L_pos])⟩,
    div_mul_cancel₀ _ I.len_pos.ne'⟩

variable {x y : Letter t T} (n : x.Noble) (m : y.Noble) (c : x.Dry y)
include n m c

lemma rate_pair : x.rate + y.rate = 1 := by
  obtain ⟨B,_⟩ := h.fill t zero_lt_one
  let i : Page t L := ⟨B,_,h.base B⟩
  rw [← n.size.dry i, ← m.size.dry i,
    ← rk_sup_add_rk_inf, (c i).inf_eq_bot, (c i).sup_eq_top, rk_bot, add_zero, h.dry_rank]

lemma base_pair {w} (hw : 0 ≤ w) :
    IsCompl (x.base w) (y.base w) := by
  have e : x.base w ⊔ y.base w = ⊤ := by
    refine eq_of_le_of_rk_ge le_top ?_
    rw [h.top_rank hw]
    by_contra! f
    obtain ⟨r,lo,hi⟩ := exists_between f
    obtain ⟨B,hb⟩ := h.fill t ((rk_nonneg _).trans_lt lo)
    let i : Page t L := ⟨B,w,hb.trans_lt hi⟩
    have j := sup_le_sup (n.back.slot i) (m.back.slot i)
    rw [← RankUnit.val_sup,(c i).sup_eq_top,RankUnit.val_top] at j
    exact lo.not_ge (hb.symm.trans_le ((h.box_rank i).symm.trans_le (rk_mono j)))
  have k := rk_sup_add_rk_inf (x.base w) (y.base w)
  rw [e,h.top_rank hw,n.back.length hw,m.back.length hw, ← add_mul,
    h.rate_pair n m c,one_mul,add_eq_left] at k
  exact ⟨disjoint_iff.mpr (eq_of_le_of_rk_ge bot_le (by rw [k,rk_bot])).symm, codisjoint_iff.mpr e⟩

omit m c

lemma base_g (i : Page t L) : (x.g i).val = x.base i.w ⊓ box T i.w i.box := by
  obtain ⟨y,m,c⟩ := n.peer
  have k := sup_inf_assoc_of_le (y.g i).val (n.back.slot i)
  rw [← RankUnit.val_sup,(c i).sup_eq_top,
    ((h.base_pair n m c i.pos.le).symm.1.mono_left (m.back.slot i)).eq_bot,
    sup_bot_eq] at k
  exact k.symm.trans (inf_comm ..)

omit n in
lemma box_larger {B C : t.Frame L} {w} (l : C ≤ B) (hw : 0 ≤ w) :
    box T w C ≤ box T w B := by
  rw [box, ← h.v.res_evG l hw,box]
  simp only [← Mor.push_top, Mor.seq_push]
  exact Mor.push_mono _ le_top

omit n in
lemma box_rad (p B) {u w} (hu : 0 ≤ u) (e : u ≤ w) :
    (T.radTG p u w).push (box T w B) ≤ box T u B := by
  rw [box, ← Mor.push_top, ← Mor.seq_push, h.v.ev_radTG _ _ hu e, box,
    ← Mor.push_top, Mor.seq_push]
  exact Mor.push_mono _ le_top

lemma travels : x.Travels where
  larger {w B C} b _ l := by
    rw [h.base_g n,h.base_g n]
    exact inf_le_inf le_rfl (h.box_larger l (B.val.mass_pos.trans b).le)
  rad p {u w B} bu _ e := by
    rw [h.base_g n,h.base_g n]
    have k := (B.val.mass_pos.trans bu).le
    exact le_inf ((Mor.push_mono _ inf_le_left).trans (n.back.rad p k e))
      ((Mor.push_mono _ inf_le_right).trans (h.box_rad p _ k e))

lemma backed : x.glyph.Backed .broad :=
  ⟨_,_,n.back.clear,n.back.length, fun {_ _} b => h.glyph_size n.size ⟨_,_,b⟩,
    n.back.rad, fun {B w} b _ => by
      rw [x.push ⟨B,w,b⟩]; exact n.back.slot _⟩

omit n

lemma weak_pure (e : x.Weak) : x.glyph.Pure .broad := by
  rcases e with n|⟨d,y,m,c⟩
  · obtain ⟨y,m,c⟩ := n.peer
    exact h.pure c (h.travels n) (h.travels m) n.size
  obtain ⟨_,s⟩ := d.size
  exact h.pure c d.travels (h.travels m) s

end Office

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
