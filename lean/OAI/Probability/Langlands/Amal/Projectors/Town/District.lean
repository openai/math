module

public import OAI.Probability.Langlands.Amal.Projectors.Globe
public import OAI.Probability.Langlands.Amal.Projectors.Town
public import OAI.NumberTheory.Langlands.Meter.Read
import OAI.NumberTheory.Langlands.Port.EndRank
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.Port.TensorLaws

/-!
# District labels

Restrict the big grid label to cross-block and extra-row labels.
-/

@[expose] public section
noncomputable section

namespace OAI.Probability.Langlands.Amal.Projectors.Town

open NumberTheory.Langlands

open GridSpectrum Meter Port Bridge
open scoped Ac

variable {A B : Ac.{0}}
  [Tensor A] [Abel A] [Measured A]
  [Tensor B] [Abel B] [Measured B]
  {j : TFun A B} {prob : List (ℕ × ℕ) → ℝ}
  {b : Bridge j prob}

variable (T : Town b)

variable [TensorMeasured A]

private theorem build [LengthComplete A]
    {X : A} {I J K : Type} [Nonempty K]
    (m : Stamp T.V (Square Bool))
    (q : K → Port X T.V)
    (p : I × J → Mor X X)
    (f : K → Square Bool → Bulbs I J) (hf : ∀ k, Measurable (f k))
    (h : ∀ k t, (q k).insert (p t) = glow (m.map (f k) (hf k)) t) :
    ∃ n : Stamp X (Bulbs I J),
      (∀ t, glow n t = p t) ∧ ∀ k, m.Read (tap (q k) n) (f k) := by
  obtain ⟨n,hn⟩ : ∃ n : Stamp X (Bulbs I J), ∀ t, glow n t = p t := by
    obtain ⟨k⟩ := ‹Nonempty K›
    have hi := (q k).insert_injective (by rw [V,T.all.len_one]; exact zero_lt_one)
    refine exists_glow p (fun t => hi ?_) (fun s t => hi ?_)
    · rw [insert_seq,h]; exact Meter.proj_idem ..
    · rw [insert_seq,insert_seq,h,h]; exact (Meter.commute_self _).proj ..
  refine ⟨n,hn,fun k => ⟨hf k, ?_⟩⟩
  apply ext_glow
  intro t
  rw [← h, ← hn]
  exact (prism_tap ..).symm

section Cross

abbrev arch (T : Town b) : Bool → Port T.W (T.W ⊗ₒ T.W)
  | false => inl ..
  | true => inr ..

def fan (t : (Bool × ℕ) × (Bool × ℕ)) :=
  cell b ((T.gate false t.1.2).trans (T.arch t.1.1))
    ((T.gate true t.2.2).trans (T.arch t.2.1))

omit [TensorMeasured A] in
private theorem arch_apart (c d : Bool) (i k : ℕ) :
    ((T.gate false i).trans (T.arch c)).Apart ((T.gate true k).trans (T.arch d)) := by
  have h : (T.gate false i).Apart (T.gate true k) := T.island.apart (by simp)
  cases c <;> cases d
  · exact h.post _
  · exact (Apart.both ..).through ⟨_,rfl⟩ ⟨_,rfl⟩
  · exact (Apart.both ..).symm.through ⟨_,rfl⟩ ⟨_,rfl⟩
  · exact h.post _

private theorem fan_test
    (m : Stamp T.V (Square Bool)) (hm : ∀ t, glow m t = T.billboard.lamp t)
    {i k} {q} (hq : Duo (T.house i) (T.house k) q) (t) :
    q.insert (T.fan t) = glow (m.map _ (test.measurable_cross i k)) t := by
  have he : ∀ c, (T.arch c).trans q = T.house (cond c k i)
    | false => hq.left
    | true => hq.right
  rw [fan, insert_cell _ (arch_apart ..), trans_assoc, trans_assoc, he, he,
    glow,prism,proj_map _ _ (lit_meas _)]
  change _ = glow m (test.row (.inl (cond t.1.1 k i, t.1.2)),
    test.col (cond t.2.1 k i, t.2.2))
  rw [hm]
  simp only [Billboard.lamp,billboard,addr_rows,addr_cols]
  rfl

theorem fan_label [LengthComplete A]
    (m : Stamp T.V (Square Bool)) (hm : ∀ t, glow m t = T.billboard.lamp t) :
    ∃ n : Stamp (T.W ⊗ₒ T.W) Cross,
      ∀ {i k q}, Duo (T.house i) (T.house k) q → m.Read (tap q n) (test.cross i k) := by
  let K := Σ (i k : ℕ), { q // Duo (T.house i) (T.house k) q }
  have : Nonempty K := by
    obtain ⟨q,h⟩ := T.all.two (show Sum.inl 0 ≠ Sum.inl 1 by simp)
    exact ⟨0,1,q,h⟩
  obtain ⟨n,_,h⟩ := T.build m (fun s : K => s.2.2.1)
    T.fan _ (fun s => test.measurable_cross s.1 s.2.1)
    (fun s => T.fan_test m hm s.2.2.2)
  exact ⟨n, fun {i k q} hq => h ⟨i,k,q,hq⟩⟩

end Cross

section Extra

def beam : Option ℕ × ℕ → Mor (b.row ⊗ₒ T.W) (b.row ⊗ₒ T.W)
  | (some i, k) => b.row ◁ₐ cell b (T.gate false i) (T.gate true k)
  | (none, k) => ((Port.refl _).tensor (T.gate true k)).insert b.p

private theorem beam_test
    (m : Stamp T.V (Square Bool)) (hm : ∀ t, glow m t = T.billboard.lamp t)
    {i c q} (hq : Duo (T.extra c) (T.house i) q) (t) :
    q.insert (T.beam t) = glow (m.map _ (test.measurable_extra i c)) t := by
  rw [glow,prism,proj_map _ _ (lit_meas _)]
  change _ = glow m (test.row (t.1.elim (.inr c) fun k => .inl (i,k)), test.col (i,t.2))
  rw [hm]
  simp only [Billboard.lamp,billboard,addr_rows,addr_cols]
  obtain ⟨_|r,k⟩ := t
  · change _ = cell b (T.extra c) (T.entry true (i,k))
    rw [beam, ← insert_trans]
    symm
    apply cell_joint
    · rw [← trans_assoc, inl_trans_tensor, refl_trans, hq.left]
    · rw [← trans_assoc, inr_trans_tensor, trans_assoc, hq.right]
  · have h : (T.gate false r).Apart (T.gate true k) := T.island.apart (by simp)
    rw [beam, ← insert_inr, ← insert_trans,hq.right, insert_cell _ h]
    rfl

theorem beam_label [LengthComplete A]
    (m : Stamp T.V (Square Bool)) (hm : ∀ t, glow m t = T.billboard.lamp t) :
    ∃ n : Stamp (b.row ⊗ₒ T.W) Extra,
      (∀ t, glow n t = T.beam t) ∧
      ∀ {i c q}, Duo (T.extra c) (T.house i) q → m.Read (tap q n) (test.extra i c) := by
  let K := Σ (i : ℕ) (c : Bool), { q // Duo (T.extra c) (T.house i) q }
  have : Nonempty K := by
    obtain ⟨q,h⟩ := T.all.two (show Sum.inr false ≠ Sum.inl 0 by simp)
    exact ⟨0,false,q,h⟩
  obtain ⟨n,hn,h⟩ := T.build m (fun s : K => s.2.2.1)
    T.beam _ (fun s => test.measurable_extra s.1 s.2.1)
    (fun s => T.beam_test m hm s.2.2.2)
  exact ⟨n,hn,fun {i c q} hq => h ⟨i,c,q,hq⟩⟩

end Extra

end OAI.Probability.Langlands.Amal.Projectors.Town
