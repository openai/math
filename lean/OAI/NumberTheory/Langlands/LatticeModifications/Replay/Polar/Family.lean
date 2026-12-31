module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar.Error
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar.Outer
public import OAI.NumberTheory.Langlands.Recording.Layers.LayersSum
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar.Finale
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar.Relation
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Recording.Layers.LayersBasic
import Mathlib.Algebra.BigOperators.Ring.Finset
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-! # Polarized flags and realization -/

open OAI.CategoryTheory.Langlands

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar

open Recording Frame
open scoped Ac

variable {E D : Ac.{0}} [Abel E] [Abel D] {J : Type} [Fintype J]
  {T : E} {U : D} {G : AF E D}

attribute [local instance_reducible] Frame.on Layers.map

lemma valid_on {F : Frame T J} (v : F.Valid) (hg : G.Exact) (u : IsoA (G T) U) :
    (F.on G u).Valid where
  monic := (hg.map_monic v.monic).seq u.hom_monic
  idem j := by simp [on, ← G.map_seq, v.idem]
  diff h := by simp [on, ← G.map_seq, v.diff h]
  total := by simp [on, ← G.map_sum, v.total]

lemma flag_on (F : Frame T J) (hg : G.Exact) (u : IsoA (G T) U) (s) :
    (F.on G u).flag s = u.hom.push (G.sub (F.flag s)) := by
  unfold flag
  split
  · rw [AF.sub_top, Mor.push_top, u.hom_epic.range]
  split
  · simp [pocket, off, on, hg.sub_push, hg.sub_ker, Mor.seq_push]
  · simp

variable [LinearOrder J] {B : Type} [Fintype B] [LinearOrder B]

omit [Fintype B] [LinearOrder J] in
lemma flag_window {F : Frame T J} (v : F.Valid) (p : J → B) :
    Window (bins p) F.flag where
  lo := by simp [flag]
  hi := by simp [flag]
  mono := v.flag_mono
  inter b := bins_inter p v b

structure Ready (p : J → B) (F : Frame T J) (P : Layers T (Label J))
    (r : Length E ℝ) (H : Set (J → Bool)) (ρ cost : ℝ) : Prop where
  valid : F.Valid
  settled : Settled (bins p) F.flag P r (guards H) ρ cost

variable {p : J → B} {F : Frame T J} {P : Layers T (Label J)} {r : Length E ℝ}
  {H : Set (J → Bool)} {ρ cost : ℝ}

lemma ready_raw (v : F.Valid) (h : F.Trim P r cost)
    (hw : ∀ d ∈ H, ∑ b, gap p (fun s => r.sb (F.pocket s)) d b ≤ ρ * r T) :
    Ready p F P r H ρ cost where
  valid := v
  settled := ⟨flag_window v p,h.valid,h.within,h.strip,
    fun d hd => (sum_gap_bins p F r d).trans_le (hw _ hd)⟩

lemma Ready.on (h : Ready p F P r H ρ cost)
    (hg : G.Exact) {l : Length D ℝ} {k : ℝ} (hk : 0 ≤ k) (hl : ∀ X, l (G X) = r X * k)
    (u : IsoA (G T) U) :
    Ready p (F.on G u) ((P.map G).move u) l H ρ cost := by
  have sb {X} (S : Sb X) : l.sb (G.sub S) = r.sb S * k :=
    (l.rk_monic (hg.map_monic S.incl_monic)).trans (hl _)
  have v := valid_on h.valid hg u
  have q := (P.map G).link_move u
  refine ⟨v, flag_window v p,q.valid (h.settled.valid.map hg),fun a => ?_,?_,?_⟩
  · rw [← q.span, P.span_map hg, flag_on F hg]
    exact u.hom.push_mono (G.sub_mono (h.settled.within a))
  · rw [← l.iso u, hl, ← mul_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h.settled.strip hk)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [flag_on F hg, ← q.cut, l.sb_push_monic (IsoA.hom_monic _), P.cut_map hg, sb]
  · intro d hd
    rw [← l.iso u, hl, ← mul_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (h.settled.thin d hd) hk)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [gap, flag_on F hg, l.sb_push_monic u.hom_monic, sb, sub_mul, add_mul]

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar

end

/-! # Requesting the cheap tools -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar
open Recording Frame
open scoped Ac

variable {E : Ac.{0}} [Abel E] [Tensor E] [Measured E] [QLinear E]
  {I B : Type} [LinearOrder B] {m : Motion I E} {A : Room I E} {μ : ℝ}

private lemma free_sign {L : Type} (R : m.Rules A) (hμ : 0 ≤ μ)
    (p : L → B) (f : (i j : I) → Set L → Sb (A.pair i j))
    (d : I → L → Bool) (b : B) (l : L) (h : ∀ k, p k = b → k = l) :
    ∃ g, m.shear A g ≤ μ ∧ ∀ i j, Acts p (f i j) b (d i) (g i j) := by
  refine ⟨A.ofLeft (fun i => if d i l then -aid _ else aid _), by rw [R.left]; exact hμ,
    fun i j c x hx => ?_⟩
  simp only [Room.ofLeft]
  by_cases hc : d i l = c
  · rw [hc]
    cases c <;> simp [neg_tMap]
  · rw [slice_thin p (d i) b c (d i l) (fun k hk => congrArg _ (h k hk)), ite_eq_right hc] at hx
    refine Sb.sub_mem _ ?_ ?_
    · split <;> simp [neg_tMap,hx,Sb.neg_mem _ hx]
    · split
      · exact Sb.neg_mem _ hx
      · exact hx

variable {J : Type} [Fintype J]

lemma Answers.tools (R : m.Rules A) (hμ : 0 ≤ μ)
    {p : J → B} {F : (i j : I) → Frame (A.pair i j) J} (v : ∀ i j, (F i j).Valid)
    {H : Set (J → Bool)} (hc : IsCode H) (ht : (fun _ => true) ∈ H)
    {n : ℕ} (hm : Masks p H n) (h : Answers m μ F H n) :
    Tools m μ (bins p) (fun i j => (F i j).flag) (guards H) := by
  constructor
  · intro b
    by_cases hb : b = ⊤
    · subst b
      refine ⟨A.ofLeft (fun _ => aid _), by rw [R.left]; exact hμ, fun i j => ?_⟩
      simp [flag, upto, Room.ofLeft]
      exact ⟨by simp, by simp⟩
    let set := {k | label k ≤ b}
    obtain ⟨K,_,s,hK,hs,he⟩ := hm set
    obtain ⟨g,_,hg,-,a⟩ := h hK (by simp) (fun _ => s) (fun _ => Empty.elim)
      (fun _ => hs) (by simp)
    refine ⟨g,hg,fun i j => ?_⟩
    rw [flag_upto p _ hb]
    obtain ⟨h1,h2⟩ := pick_project (U := p ⁻¹' set) (v i j) he (a i j)
    exact ⟨h1,fun hx => h2 _ hx⟩
  · intro b d hd
    cases b using cases_label with
    | bot => exact free_sign R hμ _ _ d ⊥ ⊥ (fun k => (bins_bot ..).mp)
    | top => exact free_sign R hμ _ _ d ⊤ ⊤ (fun k => (bins_top ..).mp)
    | mid b =>
      obtain ⟨K,_,s,hK,hs,he⟩ := hm {k | k < b}
      let D i := d i ∘ label
      obtain ⟨_,g,-,hg,a⟩ := h hK hK (fun i k j => s k j ^^ (D i j ^^ true)) (fun _ => s)
        (fun i k => hc.xor_mem _ (hs k) _ (hc.xor_mem (D i) (hd i) _ ht)) (fun _ => hs)
      refine ⟨g,hg,fun i j c x hx => ?_⟩
      rw [flag_slice] at hx
      rw [flag_pre]
      exact pick_signed (v i j) he (D i) (a i j) (slice p b (D i) c) c
        (fun _ hk h => (hk.resolve_left h).2) hx

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar

end

/-! # Boost to answer all requests -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar
open Recording Frame
open scoped Ac

variable {I J : Type} {E : Ac.{0}} [Tensor E] [Abel E] [Measured E]

/-- Shear-cheap selection for any finite family. -/
def Permit (m : Motion I E) (A : Room I E) (η : ℝ) (N k : ℕ) (μ : ℝ) : Prop :=
  ∀ {K : Type} [Finite K] (R : K → A.Relations), (∀ a, A.DyTest (R a) η N k) →
    ∃ b : A.Boost, b.extra.Pos ∧ ∀ a, ∃ p q,
      m.shear _ p ≤ μ ∧ m.shear _ q ≤ μ ∧ b.target.Selects (b.relation (R a)) p q

variable {m : Motion I E} {A : Room I E}
  {F : (i j : I) → Frame (A.pair i j) J} {H : Set (J → Bool)}

def boost (b : A.Boost) (F : (i j : I) → Frame (A.pair i j) J)
    (i j : I) : Frame (b.target.pair i j) J :=
  (F i j).on (tRight _) (b.pairIso i j).symm

variable [Fintype J] [TensorMeasured E] {n N k : ℕ} {η μ : ℝ}

lemma answer [Finite I] (h : Permit m A η N k μ) (hr : Requests F H n η N k) :
    ∃ b : A.Boost, b.extra.Pos ∧ Answers m μ (boost b F) H n := by
  let Q := Σ l : Fin (n+1), I → Fin l.val → H
  let R : Q × Q → A.Relations := fun a i j =>
    (F i j).rel (fun x => a.1.2 i x) (fun x => a.2.2 i x)
  have card (q : Q) : Fintype.card (Fin q.1.val) ≤ n := by
    rw [Fintype.card_fin]; exact Nat.le_of_lt_succ q.1.isLt
  obtain ⟨b,hb,r⟩ := h R (fun a => hr (card a.1) (card a.2) a.1.2 a.2.2)
  refine ⟨b,hb,?_⟩
  intro K L _ _ hK hL s t hs ht
  let e := (Fintype.equivFin K).symm
  let e' := (Fintype.equivFin L).symm
  let x : Q := ⟨⟨_,Nat.lt_succ_of_le hK⟩, fun i k => ⟨s i (e k),hs _ _⟩⟩
  let y : Q := ⟨⟨_,Nat.lt_succ_of_le hL⟩, fun i k => ⟨t i (e' k),ht _ _⟩⟩
  obtain ⟨p,q,hp,hq,a⟩ := r (x,y)
  refine ⟨p,q,hp,hq,fun i j => ?_⟩
  rw [← rel_reindex _ _ _ e e', boost, rel_on _ _ _ (tRight_exact _)]
  exact picks_of_selects a i j

omit [Fintype J] in
lemma target_pos (h : A.Pos) (b : A.Boost) (hb : b.extra.Pos) : b.target.Pos := by
  constructor
  · intro i; rw [(len E).iso (b.left i), len_tObj]; exact mul_pos (h.1 i) (hb.1 i)
  · intro j; rw [(len E).iso (b.right j), len_tObj]; exact mul_pos (h.2 j) (hb.2 j)

lemma read_ready [HasShear] [Finite I] [LinearOrder J] [QLinear E] [Flex E]
    {B : Type} [Fintype B] [LinearOrder B] {p : J → B} (hp : Monotone (bins p))
    (hn : Fintype.card B ≤ n) (ms : Masks p H n)
    (hc : IsCode H) (ht : (fun _ => true) ∈ H)
    {P : A.PairLayers (Label J)} {ρ cost : ℝ} (hρ : 0 ≤ ρ) (hz : 0 ≤ cost)
    (w : ∀ i j, Ready p (F i j) (P i j) (len E) H ρ cost)
    (h : Permit m A η N k μ) (hr : Requests F H n η N k)
    (ha : A.Pos) {L δ ε : ℝ} (hm : m.Good L δ) (hL : 0 ≤ L) (hμ : 0 ≤ μ)
    (he : 3 * (rate (n+2) * μ + L * √ρ) ≤ ε) :
    ∃ b : A.Boost, b.extra.Pos ∧ Room.CheapLeft (b.pairs P) m (ε + 100 * L * √cost) := by
  obtain ⟨b,hb,a⟩ := answer h hr
  have pos := target_pos ha b hb
  have R := HasShear.rules hm _ pos

  have w' (i j) : Ready p (boost b F i j) ((b.pairs P) i j) (len E) H ρ cost :=
    (w i j).on (tRight_exact _) ((len E).nonneg _) (fun X => len_tObj X _) (b.pairIso i j).symm
  exact ⟨b,hb, finale R hm pos hz hρ hL
    (by rw [card_bins]; exact Nat.add_le_add_right hn _) hμ he hp (guards_code hc)
    (fun i j => (w' i j).settled)
    (a.tools R hμ (fun i j => (w' i j).valid) hc ht ms)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar
