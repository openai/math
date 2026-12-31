module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Exchange
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Block
import Mathlib.Tactic.Linarith

/-!
# Prices against intersections of rows

All comparisons take place after exchanging currencies.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar

open Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {H : I → Studio}
variable {X Y : Wire H}

abbrev meet {α : Type*} [Fintype α] (R : α → Stock H X) :=
  Finset.univ.inf R

namespace Cash

variable (c : Cash U)

lemma gap_chain (A B D : Stock H X) :
    c.gap A (B ⊓ D) = c.gap A B + c.gap (A ⊓ B) D := by
  simp only [gap_inf,inf_assoc]
  abel

lemma gap_inf_le (A B D : Stock H X) :
    c.gap A (B ⊓ D) ≤ c.gap A B + c.gap A D :=
  (c.gap_chain ..).le.trans <| add_le_add le_rfl (c.gap_mono inf_le_left le_rfl)

lemma gap_finset_inf {α : Type*} (A : Stock H X) (t : Finset α) (R : α → Stock H X) :
    c.gap A (t.inf R) ≤ ∑ j ∈ t, c.gap A (R j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (c.gap_eq_zero (le_top (a := A))).le
  | insert j t h ih =>
    rw [Finset.inf_insert,Finset.sum_insert h]
    exact (c.gap_inf_le ..).trans (add_le_add le_rfl ih)

lemma rows {α : Type*} [Fintype α] {R : α → Stock H X}
    {D : Stock H X} (h : c.gap (meet R) D = 0)
    (A : Stock H X) : c.gap A D ≤ ∑ j, c.gap A (R j) := by
  apply (c.gap_triangle A (meet R) D).trans
  rw [h,add_zero]
  exact c.gap_finset_inf ..

lemma gap_transfer (K A R S : Stock H X) (k : K ≤ A)
    (h : c.gap K S = 0) (u : c.gap R S = 0) :
    c.gap K R ≤ c.gap A R - c.gap A S := by
  have a := c.gap_chain A S R
  rw [inf_comm S R,gap_chain] at a
  have b := c.gap_chain K S R
  have t := c.gap_mono (le_refl K) (inf_le_right (a := S) (b := R))
  have v := c.gap_mono (inf_le_inf_right S k) (le_refl R)
  have w := c.gap_mono (inf_le_right (a := A) (b := R)) (le_refl S)
  linarith

lemma cost_nonneg (A : Stock H X) (f : Port H X Y) (D : Stock H Y) :
    0 ≤ c.cost A f D := by rw [cost_back]; exact c.gap_nonneg ..

lemma cost_le_gap {A : Stock H X} {f : Port H X Y} {D : Stock H Y}
    (h : c.cost A f D = 0) (B : Stock H X) :
    c.cost B f D ≤ c.gap B A := by
  simpa [h] using c.cost_loss B A f D D

/-- Two-stage charging. -/
lemma tiers {A B : Stock H X} {f : Port H X Y} {D L : Stock H Y}
    (ba : c.gap B A = 0) (bd : c.cost B f D = 0) (ld : c.gap L D = 0) :
    c.cost A f D + c.cost B f L ≤ c.cost A f L := by
  -- pull kernels: gap B K_L ≤ gap A K_L − gap A K_D
  let S := back f D
  let R := back f L
  have u := c.cost_loss R R f D L
  rw [c.cost_back R f L,gap_self,ld,add_zero,add_zero] at u
  have v := c.cost_loss (B ⊓ A) B f D D
  rw [bd,gap_self,c.gap_eq_zero inf_le_left,add_zero,add_zero] at v
  rw [cost_back] at bd u v
  have h := c.gap_transfer _ A R S inf_le_right
    (le_antisymm v (c.gap_nonneg ..)) (le_antisymm u (c.gap_nonneg ..))
  have m := c.gap_chain B A R
  have n := c.gap_mono (le_refl B) (inf_le_right (a := A) (b := R))
  simp only [cost_back]
  change c.gap A S + c.gap B R ≤ _
  linarith

variable {α : Type*} [Fintype α]

/-- Upper estimate by row charges. -/
lemma cost_rows {S : α → Stock H Y} {L : Stock H Y} (h : c.gap (meet S) L = 0)
    (A : Stock H X) (f : Port H X Y) :
    c.cost A f L ≤ ∑ j, c.cost A f (S j) := by
  simp only [cost_forward]
  exact c.rows h _

/-- Reverse estimate paying the independence defect of the input rows. -/
lemma cost_lower {R : α → Stock H X} {S : α → Stock H Y}
    {D : Stock H X} {L : Stock H Y} {f : Port H X Y}
    (h : c.gap (meet R) D = 0)
    (u : ∀ j, c.cost (R j) f (S j) = 0) (w : ∀ j, c.gap L (S j) = 0)
    (A : Stock H X) :
    c.gap A D + ∑ j, (c.cost A f (S j) - c.gap A (R j)) ≤ c.cost A f L := by
  let K := A ⊓ back f L
  have e := c.gap_chain A (back f L) D
  have v := c.gap_mono (le_refl A) (inf_le_right (a := back f L) (b := D))
  have k : c.cost K f L = 0 := (c.cost_back ..).trans (c.gap_eq_zero inf_le_right)
  have m : c.gap K D ≤ ∑ j, (c.gap A (R j) - c.cost A f (S j)) := by
    refine (c.rows h K).trans ?_
    apply Finset.sum_le_sum; intro j _
    have a := u j
    have b := c.cost_loss K K f (S j) L
    rw [k,gap_self,w,add_zero,add_zero] at b
    rw [cost_back] at a b ⊢
    exact c.gap_transfer _ _ _ _ inf_le_left (le_antisymm b (c.gap_nonneg ..)) a
  rw [Finset.sum_sub_distrib] at m ⊢
  rw [c.cost_back A f L]
  linarith

lemma routed {A : Stock H X} {f : Port H X Y} {D : Stock H Y}
    (h : ∀ i, (H i).g.Leads (A i) (f i) (D i)) :
    c.cost A f D = 0 := by
  rw [cost_forward]
  exact c.gap_eq_zero h

@[simp] lemma cost_zero (A : Stock H X) (D : Stock H Y) :
    c.cost A 0 D = 0 := c.routed (fun _ => Palet.leads_zero)

lemma cost_sign (A : Stock H X) (f : Port H X Y) (D : Stock H Y)
    (r : ℤ) (h : r*r = 1) :
    c.cost A (r • f) D = c.cost A f D := by
  have e : r = 1 ∨ r = -1 := sq_eq_one_iff.mp (by rwa [sq])
  rcases e with rfl|rfl
  · rw [one_smul]
  simp only [neg_smul,one_smul,cost_forward]
  suffices forward (-f) A = forward f A by rw [this]
  funext i
  simp [forward,Palet.map]

end Cash

variable {α β : Type} [Fintype α] [Fintype β] {P : α → Wire H} {Q : β → Wire H}

abbrev reel (P : α → Wire H) (i : I) := bipro (fun s => P s i)

def line (A : ∀ s, Stock H (P s)) : Stock H (reel P) :=
  fun i => (H i).g.block (fun s => A s i)

def weir (f : ∀ t s, Port H (P s) (Q t)) : Port H (reel P) (reel Q) :=
  fun i => bipro.matrix (fun t s => f t s i)

namespace Cash

variable (c : Cash U)

lemma line_size (A : ∀ s, Stock H (P s)) : c.size (line A) = ∑ s, c.size (A s) := by
  unfold size
  rw [← exch_sum]
  exact c.exch_eq (Eventually.of_forall fun i => (H i).g.block_size _)

lemma line_gap (A B : ∀ s, Stock H (P s)) :
    c.gap (line A) (line B) = ∑ s, c.gap (A s) (B s) := by
  have h : line (A ⊔ B) = line A ⊔ line B := funext fun i => (H i).g.block_sup ..
  unfold gap
  rw [← h,line_size,line_size,Finset.sum_sub_distrib]
  rfl

lemma tied {A B : ∀ s, Stock H (P s)} (h : ∀ s, c.gap (A s) (B s) = 0) :
    c.gap (line A) (line B) = 0 := by simp [line_gap,h]

lemma line_meet {R : β → ∀ s, Stock H (P s)} {L}
    (h : ∀ s, c.gap (meet (fun j => R j s)) (L s) = 0) :
    c.gap (meet fun j => line (R j)) (line L) = 0 := by
  let A := meet fun j => line (R j)
  let B s := meet fun j => R j s
  have e : A ≤ line B := by
    intro i
    rw [← (H i).g.map_aid (A i)]
    refine ((H i).g.block_piled _).tgt.mpr fun s => ?_
    erw [Mor.aid_seq,Palet.Leads]
    unfold B meet
    rw [Finset.inf_apply]
    apply Finset.le_inf; intro j hj
    have u : A ≤ line (R j) := Finset.inf_le hj
    exact (((H i).g.block_piled _).proj s).mono (u i) le_rfl
  exact le_antisymm ((c.gap_mono e le_rfl).trans (c.tied h).le) (c.gap_nonneg ..)

lemma line_bound (A : ∀ s, Stock H (P s)) (f : ∀ t s, Port H (P s) (Q t))
    (B : ∀ t, Stock H (Q t)) :
    c.cost (line A) (weir f) (line B) ≤ ∑ s, ∑ t, c.cost (A s) (f t s) (B t) := by
  let D s := meet fun t => back (f t s) (B t)
  have h : c.cost (line D) (weir f) (line B) = 0 := by
    apply c.routed; intro i
    apply (((H i).g.block_piled _).rectangle ((H i).g.block_piled _) _).mpr
    intro t s
    change (H i).g.Leads (D s i) (bipro.entry (weir f i) t s) (B t i)
    rw [weir,bipro.entry_matrix,Palet.Leads,Palet.map_le]
    have u : D s ≤ back (f t s) (B t) := Finset.inf_le (Finset.mem_univ t)
    exact u i
  apply (c.cost_le_gap h _).trans
  rw [line_gap]
  apply Finset.sum_le_sum; intro s _
  simp only [cost_back]
  exact c.gap_finset_inf ..

lemma gated {A : ∀ s, Stock H (P s)} {f : ∀ t s, Port H (P s) (Q t)}
    {B : ∀ t, Stock H (Q t)} (h : ∀ t s, c.cost (A s) (f t s) (B t) = 0) :
    c.cost (line A) (weir f) (line B) = 0 :=
  le_antisymm ((c.line_bound ..).trans (by simp [h])) (c.cost_nonneg ..)


variable {Q' : α → Wire H}

lemma line_diag (A : ∀ s, Stock H (P s))
    (f : Port H (reel P) (reel Q')) (d : ∀ s, Port H (P s) (Q' s))
    (hf : ∀ s i, bipro.incl (fun s => P s i) s ≫ₐ f i = d s i ≫ₐ bipro.incl (fun s => Q' s i) s)
    (B : ∀ s, Stock H (Q' s)) :
    (∑ s, c.cost (A s) (d s) (B s)) ≤ c.cost (line A) f (line B) := by
  simp only [cost_forward, ← line_gap]
  apply c.gap_mono _ le_rfl
  intro i
  refine (H i).g.pile_le.mpr fun s => ?_
  change (H i).g.map (bipro.incl (fun s => Q' s i) s) ((H i).g.map (d s i) _) ≤ (H i).g.map (f i) _
  rw [← Palet.map_seq,← hf,Palet.map_seq]
  exact (H i).g.map_mono _ (((H i).g.block_piled (fun s => A s i)).incl s)

lemma matching {γ : Type} [Fintype γ] (A : ∀ s, Stock H (P s))
    (f : ∀ t s, Port H (P s) (Q t)) (B : ∀ t, Stock H (Q t))
    (l : γ → α) (r : γ → β) (h : ∀ a b, a ≠ b → f (r b) (l a) = 0) :
    (∑ a, c.cost (A (l a)) (f (r a) (l a)) (B (r a))) ≤
      c.cost (line A) (weir f) (line B) := by
  let u : Port H (reel fun a => P (l a)) (reel P) :=
    fun i => bipro.desc (fun a => bipro.incl (fun s => P s i) (l a))
  let v : Port H (reel Q) (reel fun a => Q (r a)) :=
    fun i => bipro.lift (fun a => bipro.proj (fun s => Q s i) (r a))
  let L := line (fun a => A (l a))
  let D := line (fun a => B (r a))
  have g : c.cost L u (line A) = 0 := by
    apply c.routed; intro i
    apply ((H i).g.block_piled _).src.mpr; intro a
    change (H i).g.Leads _ (bipro.incl _ a ≫ₐ bipro.desc _) _
    rw [bipro.incl_desc]
    exact ((H i).g.block_piled (fun s => A s i)).incl _
  have k : c.cost (line B) v D = 0 := by
    apply c.routed; intro i
    apply ((H i).g.block_piled _).tgt.mpr; intro a
    change (H i).g.Leads _ (bipro.lift _ ≫ₐ bipro.proj _ a) _
    rw [bipro.lift_proj]
    exact ((H i).g.block_piled (fun s => B s i)).proj (r a)
  apply le_trans (b := c.cost L (fun i => u i ≫ₐ weir f i ≫ₐ v i) D)
  · apply c.line_diag
    intro a i; apply bipro.ext_in; intro b
    dsimp only [u,v,weir]
    rw [← Mor.seq_assoc (bipro.incl ..),bipro.incl_desc,Mor.seq_assoc,Mor.seq_assoc,
      bipro.lift_proj,← bipro.entry,bipro.entry_matrix,Mor.seq_assoc]
    by_cases e : a = b
    · subst b; rw [bipro.incl_proj,Mor.seq_aid]
    · rw [h a b e,bipro.incl_proj_ne _ e,Mor.seq_zero]
      rfl
  · apply (c.cost_triangle L u (line A) _ D).trans
    rw [g,zero_add]
    apply (c.cost_triangle (line A) (weir f) (line B) v D).trans
    rw [k,add_zero]

end Cash
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
