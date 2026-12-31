module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Offer
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Canal.Streams

/-!
# Pricing bare cubes

* Matching estimate through a perfect axis.
* Behavior under a spectator.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open Fire Cube
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
  (G : Palet N C)
variable {α β γ : Type} [Finite α] [Finite β] [Fintype γ] {X : α → N} {Y : β → N}

lemma counter_diag {X Y : γ → N} (f : ∀ i, Mor (X i) (Y i)) :
    G.counter.cost (bipro.map f) = ∑ i, G.counter.cost (f i) := by
  simp only [cost_rank']
  rw [← (len C).rk_seq_monic _ (G.ev.biproIso Y).hom_monic,
    G.ev.biproIso_natural,(len C).rk_epic_seq (G.ev.biproIso X).hom_epic,
    (len C).rk_bipro_map]
  simp [div_eq_mul_inv, Finset.sum_mul]

lemma counter_aid (T : N) : G.counter.cost (aid T) = G.rank T := by
  rw [cost_counter,cost_rank',G.ev.map_aid,(len C).rk_aid,G.len_ev,
    mul_div_cancel_left₀ _ G.pos.ne']

lemma rank_bipro (X : γ → N) : G.rank (bipro X) = ∑ i, G.rank (X i) := by
  simpa [cost_rank',len_ev,mul_div_cancel_left₀ _ G.pos.ne'] using G.counter_diag (fun i => aid (X i))

lemma counter_matching (f : Mor (bipro X) (bipro Y))
    (l : γ → α) (r : γ → β)
    (h : ∀ a b, a ≠ b → bipro.entry f (r b) (l a) = 0) :
    ∑ a, G.counter.cost (bipro.entry f (r a) (l a)) ≤ G.counter.cost f := by
  rw [← G.counter_diag]
  let u := bipro.desc (fun a => bipro.incl X (l a))
  let v := bipro.lift (fun a => bipro.proj Y (r a))
  have eq : u ≫ₐ f ≫ₐ v = bipro.map (fun a => bipro.entry f (r a) (l a)) := by
    apply bipro.ext; intro b a
    simp only [u,v,bipro.entry, Mor.seq_assoc]
    by_cases n : a = b
    · subst b; simp
    · simpa [bipro.incl_proj_ne_seq _ n, bipro.entry] using h a b n
  simp only [← eq,cost_rank',G.ev.map_seq]
  exact div_le_div_of_nonneg_right (((len C).rk_seq_le_right ..).trans
    ((len C).rk_seq_le_left ..)) G.pos.le

variable {n : ℕ} (X : Vtx n → N) (e : ∀ s t, Edge s t → Mor (X s) (X t))

lemma counter_entry {k} (t : Layer n (k+1)) (s : Layer n k)
    (h : Edge s.val t.val) :
    G.counter.cost (bipro.entry (diff X e k) t s) = G.counter.cost (e s t h) := by
  rw [entry_diff,inc_edge h]
  have p := sq_eq_one_iff.mp ((sq _).trans h.sign_sq)
  rcases p with h'|h' <;> simp [h', cost_rank']

open Pillar.Canal.Weft (side outgoing touch)
open Pillar.Canal

lemma perfect (j : Fin n)
    (h : ∀ {s t} (d : Step s t j), G.rank (X s) = G.rank (X t) ∧
      G.rank (X s) ≤ G.counter.cost (e s t d.edge))
    (k : ℕ) :
    balance G.counter X e k ≤ 0 := by
  rw [balance]
  apply sub_nonpos.mpr; apply sub_le_iff_le_add'.mpr
  change G.rank _ ≤ _
  rw [rank_bipro, ← Fintype.sum_fiberwise (fun s => s.val j), Fintype.sum_bool]
  apply add_le_add
  · cases k with
    | zero =>
      have : IsEmpty (side 0 j true) := ⟨fun t => (Weft.incoming _ _ t).1 rfl⟩
      simp [incoming]
    | succ k =>
      choose s st using fun t : side (k+1) j true =>
        (show ∃ s : Layer n k, Step s.val t.val.val j from (Weft.incoming (k+1) j t).2)
      refine le_trans ?_ (G.counter_matching _ s (fun t => t.val) ?_)
      · apply Finset.sum_le_sum; intro t _
        rw [counter_entry _ _ _ _ _ (st t).edge, ← (h (st t)).1]
        exact (h (st t)).2
      · intro a b ne
        rw [entry_diff]; apply inc_zero; intro ed
        have u := touch ed (st a).src (st b).tgt
        apply ne
        apply Subtype.ext; apply Subtype.ext
        funext i
        by_cases p : i = j
        · rw [p,u.tgt,(st a).tgt]
        · rw [← (st a).same i p,u.same i p]
  · choose t st using outgoing k j
    refine le_trans ?_ (G.counter_matching _ (fun s => s.val) t ?_)
    · apply Finset.sum_le_sum; intro s _
      rw [counter_entry _ _ _ _ _ (st s).edge]
      exact (h (st s)).2
    · intro a b ne
      rw [entry_diff]; apply inc_zero; intro ed
      have u := touch ed (st a).src (st b).tgt
      apply ne
      apply Subtype.ext; apply Subtype.ext
      funext i
      by_cases p : i = j
      · rw [p,u.src,(st b).src]
      · rw [u.same i p,(st b).same i p]

lemma counter_spec {X Y X' Y' : N} {f : Mor X Y} {g : Mor X' Y'} (E : N)
    (i : IsoA (X ⊗ₒ E) X') (j : IsoA (Y ⊗ₒ E) Y')
    (h : f ▷ₐ E ≫ₐ j.hom = i.hom ≫ₐ g) :
    G.counter.cost g = G.counter.cost f * G.rank E := by
  rw [cost_counter,cost_counter,div_mul_eq_mul_div, ← cost_wr,wr_top,wr_bot]
  symm
  congr 1
  apply Moves.cost _ _ h
  · exact ⟨i.hom_isIso,G.map_top i.hom_isIso⟩
  · exact ⟨j.hom_isIso,G.map_bot _⟩

variable (Y : Vtx n → N) (e' : ∀ s t, Edge s t → Mor (Y s) (Y t))

lemma balance_spec (E : N) (i : ∀ s, IsoA (X s ⊗ₒ E) (Y s))
    (h : ∀ s t u, e s t u ▷ₐ E ≫ₐ (i t).hom = (i s).hom ≫ₐ e' s t u)
    (k : ℕ) :
    balance G.counter Y e' k = balance G.counter X e k * G.rank E := by
  let F := tRight E
  let j l := (F.biproIso (fun s : Layer n l => X s)).trans (bipro.iso fun s => i s)
  have dc (l) : G.counter.cost (diff Y e' l) = G.counter.cost (diff X e l) * G.rank E := by
    apply counter_spec G E (j l) (j (l+1))
    change F.map _ ≫ₐ _ = _
    simp only [diff, j, IsoA.trans]
    rw [← Mor.seq_assoc, F.biproIso_matrix, Mor.seq_assoc, Mor.seq_assoc]
    congr 1
    apply bipro.ext; intro t s
    rw [bipro.iso_hom,bipro.iso_hom,bipro.entry_seq_map,bipro.entry_map_seq,
      bipro.entry_matrix,bipro.entry_matrix]
    by_cases u : Edge s.val t.val
    · rw [inc_edge u,inc_edge u]
      have hh : F.map _ ≫ₐ _ = _ := h _ _ u
      rcases sq_eq_one_iff.mp ((sq _).trans u.sign_sq) with he|he <;>
        simp [he,hh]
    · simp [inc_zero u]
  have b : G.counter.rank (bipro (fun s : Layer n k => Y s)) =
      G.counter.rank (bipro (fun s : Layer n k => X s)) * G.rank E :=
    (G.isRank.iso (j k).symm).trans (G.isRank.tensor _ _)
  rw [balance,balance,b,dc,sub_mul,sub_mul]
  cases k with
  | zero => rw [incoming,incoming,zero_mul]
  | succ k => rw [incoming,incoming,dc]

end OAI.NumberTheory.Langlands.LatticeModifications.Palet
