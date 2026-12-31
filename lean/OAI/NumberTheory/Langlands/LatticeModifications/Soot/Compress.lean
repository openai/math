module

public import OAI.NumberTheory.Langlands.DustStack
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Enlarge
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# The price of packing

In the binary dust ABI, the column indexed by low bit is meant to live
in one channel; high bit has all channels. We use that fact for a refinement
of `Mill.derivative`. On inserting a bit (one new grain j), nullity can only
drop by

`(nullity after ordinary word shift − current nullity) * share`

where share is the low channel's share of carrier rank; so the RHS in the
derivative estimate also gets this factor. The proof compares three problems,
restricting the new low-bit column and new-equation residual to one channel.

Importantly the nullities estimated here are still **packed** (no restriction
on low-bit columns). We will use the estimate iteratively before passing to
signed prices.
-/


namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

noncomputable section

open scoped Ac
open Dust Supply

variable {N : Ac.{0}} [Tensor N]
variable {α : Type} [DecidableEq α]
variable {m : Mill N α} {F A : Finset α} {G H : Finset (Finset α)} {j : Finset α}
variable {p : Cost N}

/-! ### Abstract compression -/

open Mill

variable {X Y X' Y' : N}

-- Mesh calculation as in DustStack but from a pair
-- of test morphisms z instead of universal columns.
lemma mesh_bound (c : p.Meter) (hj : j ∉ G)
    (z : Bool → Mor X (m.problem A H G).col)
    (zs : ∃ r, bip.lift (z false) (z true) ≫ₐ r = aid X)
    (f : Mor X Y)
    (axis : ∀ b, ∃ h, z b ≫ₐ (m.problem A H G).d = f ≫ₐ h)
    (cross : ∃ h, z false ≫ₐ m.raiseCol A H G j false -
      z true ≫ₐ m.raiseCol A H G j true = f ≫ₐ h) :
    p.loss f ≤ (m.problem A H (insert j G)).null p := by
  let g : Mor X (m.problem A H (insert j G)).col :=
    bipro.lift fun s => z (s.high j) ≫ₐ m.cproj A H G (s.res G)
  have col (s) : g ≫ₐ m.cproj _ _ _ s = z (s.high j) ≫ₐ m.cproj _ _ _ (s.res G) :=
    bipro.lift_proj (X := (m.problem A H (insert j G)).X) ..
  have spl : ∃ r, g ≫ₐ r = aid X := by
    let drop (b : Bool) : Mor (m.problem A H (insert j G)).col (m.problem A H G).col :=
      bipro.lift fun s => m.cproj _ _ _ (s.set j b)
    have h (b) : g ≫ₐ drop b = z b := by
      apply bipro.ext_in
      intro s
      erw [Mor.seq_assoc, bipro.lift_proj]
      change g ≫ₐ m.cproj _ _ _ (s.set j b) = z b ≫ₐ m.cproj _ _ _ s
      rw [col, Bits.set_high s hj, Bits.set_res s hj]
    obtain ⟨r,hr⟩ := zs
    exact ⟨bip.lift (drop false) (drop true) ≫ₐ r, by
      rw [← Mor.seq_assoc, bip.seq_lift, h, h, hr]⟩
  suffices ∃ h, g ≫ₐ (m.problem A H (insert j G)).d = f ≫ₐ h by
    obtain ⟨_,h⟩ := this
    obtain ⟨_,s⟩ := spl
    have : p.loss g = 0 := sub_eq_zero.mpr (c.split_mono s).symm
    simpa only [this, add_zero, Problem.null] using c.loss_square h
  apply bipro.fact
  rintro ⟨l,s,t,a⟩
  change ∃ h, _ ≫ₐ m.rproj _ _ _ _ = _ ≫ₐ h
  rw [Mor.seq_assoc, d_rproj, Mor.seq_sub, raₐ% col, raₐ% col]
  dsimp only
  by_cases e : j = l
  · subst l
    obtain ⟨h,k⟩ := cross
    refine ⟨h ≫ₐ m.cproj (A ∪ j) H G (t.res G), ?_⟩
    rw [a.high_lo, a.high_hi, a.res_eq hj, ← Mor.seq_assoc f, ← k, Mor.sub_seq,
      Mor.seq_assoc, Mor.seq_assoc, raise_cproj, raise_cproj]
  · have hl := (Finset.mem_insert.mp a.mem).resolve_left (Ne.symm e)
    obtain ⟨h,k⟩ := axis (t.high j)
    refine ⟨h ≫ₐ m.rproj _ _ _ ⟨l,_,_,a.res hl⟩, ?_⟩
    rw [a.high_eq e, ← Mor.seq_assoc f, ← k, Mor.seq_assoc, d_rproj, Mor.seq_sub]

lemma compress (c : p.Meter) (hj : j ∉ G) (sq : ∀ k, m.Commutes A H G j k)
    {d : Mor X Y} {i : Mor X (m.problem A H G).col} {r : Mor Y (m.problem A H G).row}
    {d' : Mor X' Y'} {i' : Mor X' (m.problem (A ∪ j) H G).col}
    {r' : Mor Y' (m.problem (A ∪ j) H G).row}
    (s : i ≫ₐ (m.problem A H G).d = d ≫ₐ r)
    (s' : i' ≫ₐ (m.problem (A ∪ j) H G).d = d' ≫ₐ r')
    (spl : ∃ q, i ≫ₐ q = aid _) (spl' : ∃ q, r' ≫ₐ q = aid _)
    (low : ∃ u, i ≫ₐ m.raiseCol A H G j false = u ≫ₐ i')
    (high : ∃ u, m.raiseCol A H G j true = u ≫ₐ i') :
    p.loss d + (m.problem A H G).null p - p.loss d' ≤
      (m.problem A H (insert j G)).null p := by
  obtain ⟨u,e⟩ := low; obtain ⟨w,h⟩ := high
  let f := bip.map d (m.problem A H G).d
  let g := bip.fst ≫ₐ u - bip.snd ≫ₐ w

  have wedge : ∃ a, g ≫ₐ d' = f ≫ₐ a := by
    obtain ⟨q,hq⟩ := spl'
    have raise k := Commutes.raise _ _ _ _ _ (sq k)
    let b := bip.fst ≫ₐ r ≫ₐ m.raiseRow A H G j false - bip.snd ≫ₐ m.raiseRow A H G j true
    have h₁ : g ≫ₐ d' ≫ₐ r' = f ≫ₐ b := by
      rw [← s', Mor.sub_seq, Mor.seq_assoc, Mor.seq_assoc, ← raₐ% e, ← raₐ% h,
        raise, raise, raₐ% s, Mor.seq_sub, bip.map_fst_seq, bip.map_snd_seq]
    refine ⟨b ≫ₐ q, ?_⟩
    rw [← Mor.seq_assoc f, ← h₁, Mor.seq_assoc, Mor.seq_assoc, hq, Mor.seq_aid]
  obtain ⟨a,ha⟩ := wedge
  rw [Problem.null, ← c.loss_bip]
  refine (c.loss_lift ha).trans ?_
  refine mesh_bound c hj (fun k => cond k bip.snd (bip.fst ≫ₐ i)) ?_ (bip.lift f g) ?_ ?_
  · obtain ⟨q,hq⟩ := spl
    refine ⟨bip.map q (aid _), ?_⟩
    apply bip.ext_in <;> simp [hq]
  · rintro (_ | _)
    · exact ⟨bip.fst ≫ₐ bip.fst ≫ₐ r, by simp [f, s]⟩
    · exact ⟨bip.fst ≫ₐ bip.snd, by simp [f]⟩
  · exact ⟨bip.snd ≫ₐ i', by simp [g, Mor.sub_seq, e, h]⟩

/-! ### Expand one channel -/

section
variable (A G H j)

def slip (i : Mor X (m.car {j})) : Mor (m.term A G ⊗ₒ X) (m.term A H) :=
  _ ◁ₐ i ≫ₐ m.enlarge A G {j} H

variable {G H j} (B : Finset α) (v : m.Valid F) (gh : CatWords G {j} H)
  (hf : H ⊆ F.powerset)
include v gh hf

lemma factor_emit {b : Bool} {i : Mor X (m.car {j})} {k : Mor Y (m.car {j})}
    (h : ∃ a, i ≫ₐ m.turn {j} j b = a ≫ₐ _ ◁ₐ k) :
    ∃ u, slip A G H j i ≫ₐ m.emit A B H j b = u ≫ₐ slip B G H j k := by
  obtain ⟨a,ha⟩ := h
  refine ⟨_ ◁ₐ a ≫ₐ (tInterchange ..).hom ≫ₐ m.b.mul A j B ▷ₐ _ ≫ₐ (tAssoc ..).inv, ?_⟩
  unfold slip enlarge emit tInterchange
  rw [v.rotor.strong.braid gh hf]
  calc
    _ = (tAssoc ..).hom ≫ₐ _ ◁ₐ ((tBraid ..).hom ≫ₐ i ▷ₐ _ ≫ₐ
        m.r.book.mul {j} G H ≫ₐ m.turn H j b) ≫ₐ (tAssoc ..).inv ≫ₐ
        m.b.mul A j B ▷ₐ _ := by strings
    _ = _ := by
      rw [v.turn_left gh.symm hf (Finset.mem_singleton_self _),
          ← Mor.seq_assoc (i ▷ₐ _), ← wr_seq, ha]
      strings

lemma factor_high {i : Mor X (m.car {j})}
    (h : ∃ a, m.turn {j} j true = a ≫ₐ _ ◁ₐ i) :
    ∃ u, m.emit A B H j true = u ≫ₐ slip B G H j i := by
  obtain ⟨u,e⟩ := factor_emit A B v gh hf (b := true) (i := aid _) (k := i)
    (by rw [Mor.aid_seq]; exact h)
  obtain ⟨q,_,hq⟩ := v.enlarge_iso A gh hf
  refine ⟨q ≫ₐ u, ?_⟩
  rw [Mor.seq_assoc, ← e, ← Mor.seq_assoc, slip]
  simp [hq]

lemma coupled (i : Mor X (m.car {j})) :
    Problem.Coupled (m.problem A G G) (m.problem A H G)
      (fun _ => slip A G H j i) (fun e => slip (A ∪ e.j) G H j i) := by
  intro e b
  apply congrArg (_ ≫ₐ ·)
  change slip A _ _ _ i ≫ₐ m.emit _ (A ∪ e.j) H e.j b =
    m.emit _ (A ∪ e.j) G e.j b ▷ₐ _ ≫ₐ slip _ _ _ _ i
  rw [slip, Mor.seq_assoc, v.emit_enlarge _ _ gh hf e.mates.mem, slip]
  strings

lemma slip_split {i : Mor X (m.car {j})} (h : ∃ r, i ≫ₐ r = aid _) :
    ∃ r, slip A G H j i ≫ₐ r = aid _ := by
  obtain ⟨r,s⟩ := h
  obtain ⟨q,u,_⟩ := v.enlarge_iso A gh hf
  refine ⟨q ≫ₐ _ ◁ₐ r, ?_⟩
  rw [slip, Mor.seq_assoc, ← Mor.seq_assoc (m.enlarge ..), u,
    Mor.aid_seq, ← wl_seq, s]
  simp

end

section
variable {V : Type} [Finite V] {L M : V → N} {f : ∀ v, Mor (L v ⊗ₒ X) (M v)}

lemma expand_split (h : ∀ v, ∃ q, f v ≫ₐ q = aid _) :
    ∃ q, Problem.expand f ≫ₐ q = aid _ := by
  obtain ⟨q,e⟩ := Classical.axiomOfChoice h
  refine ⟨bipro.map q ≫ₐ (bipro.wrIso ..).inv, ?_⟩
  rw [Problem.expand, Mor.seq_assoc, ← Mor.seq_assoc (bipro.map _), bipro.map_seq_map]
  simp [e]

lemma factor_expand {g : Mor Y (bipro M)}
    (h : ∀ v, ∃ q, g ≫ₐ bipro.proj M v = q ≫ₐ f v) :
    ∃ q, g = q ≫ₐ Problem.expand f := by
  obtain ⟨q,e⟩ := Classical.axiomOfChoice h
  refine ⟨bipro.lift q ≫ₐ (bipro.wrIso ..).inv, ?_⟩
  rw [Mor.seq_assoc, Problem.expand]
  apply bipro.ext_in
  intro v
  simp [e]

end

/-! ### Estimate -/

lemma bound (c : p.Meter) (v : m.Valid F) (light : m.Light p.rank F)
    (hj : j ∉ G) (sq : ∀ k, m.Commutes A H G j k)
    (gh : CatWords G {j} H) (hf : H ⊆ F.powerset)
    {i : Mor X (m.car {j})} (spl : ∃ r, i ≫ₐ r = aid _)
    (low : ∃ a, i ≫ₐ m.turn {j} j false = a ≫ₐ _ ◁ₐ i)
    (high : ∃ a, m.turn {j} j true = a ≫ₐ _ ◁ₐ i) :
    (m.problem A G G).null p - (m.problem A H (insert j G)).null p ≤
      (p.loss (m.stack A H G j) - p.rank (m.problem A H G).col) * p.rank X := by
  have shift B := v.null_extend c light B (Finset.Subset.refl _) gh.left hf
  have h :
      (m.problem (A ∪ j) H G).null p - (m.problem A H G).null p ≤
      p.loss (m.stack A H G j) - p.rank (m.problem A H G).col := by
    have : (m.problem (A ∪ j) H G).null p + p.cost (m.problem A H G).d ≤
        p.loss (m.stack A H G j) :=
      c.loss_desc (Commutes.raise _ _ _ _ _ (sq false)).symm
    apply le_sub_iff_add_le.mpr
    refine le_trans (le_of_eq ?_) this
    unfold Problem.null Cost.loss
    abel
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (c.rank_nonneg X))
  have price B : (m.problem B H G).null p * p.rank X =
      p.loss ((m.problem B G G).d ▷ₐ X) := by rw [c.loss_wr, ← shift]; rfl
  rw [shift, sub_mul, price, price, sub_le_iff_le_add', ← add_sub_assoc,
    le_sub_iff_add_le', ← sub_le_iff_le_add]
  refine compress c hj sq (coupled A v gh hf i).d (coupled (A ∪ j) v gh hf i).d ?_ ?_ ?_ ?_
  · exact expand_split fun _ => slip_split A v gh hf spl
  · exact expand_split fun _ => slip_split _ v gh hf spl
  · obtain ⟨u,e⟩ := factor_emit A (A ∪ j) v gh hf low
    apply factor_expand
    intro s
    change ∃ q, _ ≫ₐ m.cproj (A ∪ j) H G s = q ≫ₐ slip _ _ _ _ i
    rw [Mor.seq_assoc, raise_cproj]
    unfold cproj
    erw [raₐ% Problem.expand_proj, e]
    exact ⟨_, (Mor.seq_assoc ..).symm⟩
  · obtain ⟨u,e⟩ := factor_high A (A ∪ j) v gh hf high
    apply factor_expand
    intro s
    change ∃ q, _ ≫ₐ m.cproj (A ∪ j) H G s = q ≫ₐ slip _ _ _ _ i
    rw [raise_cproj, e]
    exact ⟨_, (Mor.seq_assoc ..).symm⟩

/-- Derivative estimate, with channel share factor. -/
public theorem derivative (c : p.Meter) (v : m.Valid F) (light : m.Light p.rank F)
    (hj : j ∉ G) (fit : (Cell.mk A (insert j G)).Fits F)
    (apart : ∀ i ∈ G, Disjoint j i)
    {i : Mor X (m.car {j})} (spl : ∃ r, i ≫ₐ r = aid _)
    (low : ∃ a, i ≫ₐ m.turn {j} j false = a ≫ₐ _ ◁ₐ i)
    (high : ∃ a, m.turn {j} j true = a ≫ₐ _ ◁ₐ i) :
    let H := insert j G
    (m.problem A G G).null p - (m.problem A H H).null p ≤
      (p.loss (m.stack A H G j) - p.rank (m.problem A H G).col) * p.rank X := by
  intro H
  have gh : CatWords G {j} H := by
    constructor
    · simpa using hj
    · simp [H]
  refine bound c v light hj ?_ gh fit.grains spl low high
  -- as in Dust.Exact
  have s := gh.left
  have hf : H ⊆ F.powerset := fit.grains
  intro k i hi a
  have jh : j ∈ H := Finset.mem_insert_self _ _
  have ai : CatWords A i (A ∪ i) := ⟨fit.apart (s hi),rfl⟩
  have aj : CatWords A j (A ∪ j) := ⟨fit.apart jh,rfl⟩
  have ji : CatWords (A ∪ j) i (A ∪ j ∪ i) :=
    ⟨Finset.disjoint_union_left.mpr ⟨ai.disj, apart i hi⟩, rfl⟩
  have ij : CatWords (A ∪ i) j (A ∪ j ∪ i) :=
    deg_cat (by rw [← ji.add, ← ai.add, ← aj.add, add_right_comm])
  have sf : A ∪ j ∪ i ⊆ F := Finset.union_subset
    (Finset.union_subset fit.sub (Finset.mem_powerset.mp (hf jh)))
    (Finset.mem_powerset.mp (hf (s hi)))
  exact v.emit_comm aj ai ji ij sf hf jh (s hi) (by rintro rfl; contradiction) _ _

end

end OAI.NumberTheory.Langlands.LatticeModifications.Soot
