module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Zip
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.DustStack

/-!
# Equations on product columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust

open scoped Ac

variable {N : Ac.{0}} [Tensor N]
variable {α : Type} [DecidableEq α]
variable {F : Finset α} {c d e : Cell α}
variable {m : Mill N α} {X : N}

namespace Mill

private lemma diff (c : Cell α) {i : Finset α} {lo hi : Bits c.G}
    (h : AreMates i lo hi) :
    (m.cell c).d ≫ₐ bipro.proj _ ⟨i,lo,hi,h⟩ =
      (bipro.proj _ lo ≫ₐ m.emit c.A (c.A ∪ i) c.G i false) -
      (bipro.proj _ hi ≫ₐ m.emit c.A (c.A ∪ i) c.G i true) :=
  (m.cell c).d_proj _

private lemma map_sub_t {A B C D : N} (f g : Mor A B) (h : Mor C D) :
    (f - g) ⊗ₐ h = f ⊗ₐ h - g ⊗ₐ h := by
  have hs : (f-g) ▷ₐ C = f ▷ₐ C - g ▷ₐ C := (tRight C).map_sub _ _
  rw [← wr_seq_wl, hs, Mor.sub_seq, wr_seq_wl, wr_seq_wl]

namespace Valid
variable (v : m.Valid F)
include v

private lemma leg_zip (j : Join c d e) (fit : e.Fits F) {i : Finset α} (ic : i ∈ c.G)
    (s : Bits e.G) (k : Bool) :
    m.zip c d e ≫ₐ bipro.proj _ s ≫ₐ m.emit e.A (e.A ∪ i) e.G i k =
      (bipro.proj _ (s.res c.G) ≫ₐ m.emit c.A (c.A ∪ i) c.G i k) ⊗ₐ
        bipro.proj _ (s.res d.G) ≫ₐ
        m.prod (c.A ∪ i) d.A (e.A ∪ i) c.G d.G e.G := by
  have ie := j.dust.left ic
  have ei : CatWords e.A i (e.A ∪ i) := ⟨fit.apart ie, rfl⟩
  have ci : CatWords c.A i (c.A ∪ i) := ⟨(j.leftCell fit).apart ic, rfl⟩
  have hd := Finset.union_subset fit.sub (Finset.mem_powerset.mp (fit.grains ie))
  erw [← Mor.seq_assoc, zip_proj, Mor.seq_assoc,
    v.emit_left j.base ei ci hd j.dust fit.grains ic]
  strings

private lemma diff_zip (j : Join c d e) (fit : e.Fits F) {i : Finset α}
    {lo hi : Bits e.G} (h : AreMates i lo hi)
    {l r : Bits c.G} (p : AreMates i l r) (s : Bits d.G)
    (a : lo.res _ = l) (b : hi.res _ = r) (u : lo.res _ = s) (w : hi.res _ = s) :
    m.zip c d e ≫ₐ (m.cell e).d ≫ₐ bipro.proj _ ⟨i,lo,hi,h⟩ =
      (m.cell c).d ▷ₐ _ ≫ₐ bipro.proj _ ⟨i,l,r,p⟩ ⊗ₐ bipro.proj _ s ≫ₐ
      m.prod (c.A ∪ i) d.A (e.A ∪ i) c.G d.G e.G := by
  conv =>
    rhs
    erw [← Mor.seq_assoc, tMap_seq_tMap, diff, Mor.aid_seq, map_sub_t, Mor.sub_seq]
  erw [diff, Mor.seq_sub, v.leg_zip j fit p.mem, v.leg_zip j fit p.mem, a,b,u,w]
  rfl

variable {x : Mor X ((m.cell c).col ⊗ₒ (m.cell d).col)}

lemma zip_left_zero (j : Join c d e) (fit : e.Fits F)
    (left : x ≫ₐ (m.cell c).d ▷ₐ _ = 0)
    (p : Pair e.G) (ic : p.j ∈ c.G) :
    x ≫ₐ m.zip c d e ≫ₐ (m.cell e).d ≫ₐ bipro.proj _ p = 0 := by
  have nd : p.j ∉ d.G := Finset.disjoint_left.mp j.dust.disj ic
  rcases p with ⟨i,lo,hi,h⟩
  rw [v.diff_zip j fit h (h.res ic) (hi.res d.G) rfl rfl (h.res_eq nd) rfl,
    ← Mor.seq_assoc, left, Mor.zero_seq]

lemma zip_zero (j : Join c d e) (fit : e.Fits F)
    (left : x ≫ₐ (m.cell c).d ▷ₐ _ = 0)
    (right : (x ≫ₐ (tBraid ..).hom) ≫ₐ (m.cell d).d ▷ₐ _ = 0) :
    x ≫ₐ m.zip c d e ≫ₐ (m.cell e).d = 0 := by
  apply bipro.ext_in
  intro p
  rw [Mor.zero_seq, Mor.seq_assoc, Mor.seq_assoc]
  have mem : p.j ∈ c.G ∪ d.G := j.dust.eq.symm ▸ p.mates.mem
  rcases Finset.mem_union.mp mem with h|h
  · exact v.zip_left_zero j fit left p h
  · rw [v.zip_braid j fit, Mor.seq_assoc, ← Mor.seq_assoc x]
    exact v.zip_left_zero j.swapCells fit right p h

omit v in
private lemma mates_above {G H J : Finset α} (f : CatWords G H J) {i}
    {l r : Bits G} (p : AreMates i l r) (s : Bits H) :
    ∃ lo hi : Bits J, AreMates i lo hi ∧ lo.res _ = l ∧ hi.res _ = r ∧
      lo.res _ = s ∧ hi.res _ = s := by
  rcases f with ⟨h, rfl⟩
  exact ⟨_, _, p.join_left s (Finset.disjoint_left.mp h p.mem), l.join_left s h,
    r.join_left s h, l.join_right s h, r.join_right s h⟩

lemma zip_cleaves (j : Join c d e) (fit : e.Fits F)
    (iso : ∀ i ∈ c.G, (m.b.mul (c.A ∪ i) d.A (e.A ∪ i)).IsIso)
    (h : x ≫ₐ m.zip c d e ≫ₐ (m.cell e).d = 0) :
    x ≫ₐ (m.cell c).d ▷ₐ _ = 0 := by
  apply split_ext
  rintro ⟨i,l,r,p⟩ s
  obtain ⟨lo,hi,g,a,b,u,w⟩ := mates_above j.dust p s
  apply (v.prod_iso (iso i p.mem) j.dust fit.grains).cancel_right.mp
  erw [Mor.zero_seq, Mor.zero_seq, Mor.seq_assoc, Mor.seq_assoc,
    ← v.diff_zip j fit g p s a b u w]
  erw [← Mor.seq_assoc (m.zip ..), ← Mor.seq_assoc, h, Mor.zero_seq]

end Valid
end Mill

end OAI.NumberTheory.Langlands.LatticeModifications.Dust
