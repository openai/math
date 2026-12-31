module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.DeckStock
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation

/-!
# Paying plain words in a microscopic year
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Finset Filter
open scoped Topology

lemma Lane.history_tokens {l} (p : l ∈ pool l.n) : l.tokens ⊆ history (l.n+1) l.n :=
  fun _ h => history_of_lt p (listed h) (Nat.lt_succ_of_le (listed h).batch)

lemma Lane.slack {l} (p : l ∈ pool l.n) : l.tokens.slack ≤ (l.n+1 : ℚ)⁻¹ := by
  have k := card_le_card (history_tokens p)
  rw [Tokens.slack,sum_congr rfl (g:=fun _ => thin l.n) (fun _ h => by rw [(listed h).n]),
      sum_const,nsmul_eq_mul]
  calc
    _ ≤ ((history (l.n+1) l.n).card+1 : ℚ)*thin l.n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le k) (thin_pos _).le
    _ = _ := by rw [thin]; field_simp

variable {I : Type} {U : UFrame I} {D : Deck U}

lemma Deck.Valid.slack (v : D.Valid) :
    Tendsto (fun i => ((D.kit i).tokens.slack : ℝ)) U.f (𝓝 0) := by
  have h (i) : (D.kit i).tokens = D.biUnion fun a => (a.lane i).tokens := by
    simp only [kit,Tray.kit,tray,image_biUnion]; rfl
  have tend : Tendsto (fun i => ∑ a ∈ D, ((a.lane i).n+1 : ℝ)⁻¹) U.f (𝓝 0) := by
    rw [← sum_const_zero (s:=D)]
    exact tendsto_finsetSum _ fun _ a => by
      simp_rw [←one_div]; exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (v.growing a)
  refine squeeze_zero' (Eventually.of_forall fun _ => Rat.cast_nonneg.mpr (Tokens.slack_nonneg _)) ?_ tend
  filter_upwards [v.pool] with i g
  rw [h,Tokens.slack,sum_biUnion,Rat.cast_sum]
  · apply sum_le_sum
    intro a ha
    simpa [Tokens.slack] using (Rat.cast_le (K:=ℝ)).mpr (Lane.slack (g _ ha _ le_rfl))
  · intro a ha b hb n
    exact disjoint_left.mpr fun _ h g => n (v.names ha hb
      ((Lane.listed h).name.symm.trans (Lane.listed g).name))

lemma Deck.Valid.pay (v : D.Valid) {A : I → Tokens}
    (a : ∀ᶠ i in U.f, A i ⊆ (D.kit i).tokens ∧ (A i).Plain)
    (c : Col) {x : ℝ} (h : Tendsto (fun i => (A i).widthR c) U.f (𝓝 x)) :
    Tendsto (fun i => ((A i).pay.width c : ℝ)) U.f (𝓝 x) := by
  have k := h.add v.slack
  rw [add_zero] at k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h k
    (a.mono fun _ a => Rat.cast_le.mpr (a.2.lower c)) ?_
  filter_upwards [a] with i a
  simp only [Tokens.widthR]
  exact_mod_cast (a.2.upper c).trans (add_le_add (le_refl _) (Tokens.slack_mono a.1))

namespace Request

lemma exp_lt {r s : Request} : r.badge.exp < s.badge.exp ↔ s.priority < r.priority :=
  expEmbedding.lt_iff_lt

end Request

namespace Tray

variable {T : Tray} {t u : Token}
def part (t : Token) : ℕ := (ofLex ((default : Kit).score t)).2

lemma score_lt :
    T.kit.score t < T.kit.score u ↔
    T.zoom t.addr.lane < T.zoom u.addr.lane ∨
    T.zoom t.addr.lane = T.zoom u.addr.lane ∧
      (t.addr.n < u.addr.n ∨ t.addr.n = u.addr.n ∧
        (t.addr.batch < u.addr.batch ∨ t.addr.batch = u.addr.batch ∧ part t < part u)) := by
  simp only [Prod.Lex.lt_iff,Kit.score,ofLex_toLex,kit,speedKey.lt_iff_lt,speedKey.injective.eq_iff,
    toLex.injective.eq_iff, Prod.mk.injEq, part]
  tauto

lemma lags_core {p i c q p' i' c' q'} (h : T.kit.score t < T.kit.score u) :
    T.lags (Request.core t p i c q).badge (Request.core u p' i' c' q').badge := by
  rcases score_lt.mp h with h|⟨e,h⟩
  · exact .inl h
  · refine .inr ⟨e,Request.exp_lt.mpr ?_⟩
    simp only [Request.priority,Prod.Lex.lt_iff,ofLex_toLex,Nat.add_lt_add_iff_right,
      Nat.add_right_cancel_iff]
    unfold part at h
    tauto

lemma lags_pay (h : T.kit.score t < T.kit.score u) : T.lags t.pay u.pay :=
  lags_core h

lemma lane_token (h : t ∈ T.kit.tokens) : T.lane t.addr.lane := by
  obtain ⟨_,p,h⟩ := mem_biUnion.mp h
  exact ⟨_,p,(Lane.listed h).name.symm⟩

namespace Sync
variable {T' : Tray} (s : T.Sync T') {A B : Tokens}
include s

lemma score (a : t ∈ T.kit.tokens) (b : u ∈ T.kit.tokens) :
    T.kit.score t < T.kit.score u ↔ T'.kit.score t < T'.kit.score u := by
  rw [score_lt,score_lt,s.lt (lane_token a) (lane_token b),s.eq (lane_token a) (lane_token b)]

lemma sub (a : A ⊆ T.kit.tokens) : A ⊆ T'.kit.tokens := s.tokens ▸ a

lemma before (a : A ⊆ T.kit.tokens) (b : B ⊆ T.kit.tokens) (h : T.kit.Before A B) :
    T'.kit.Before A B :=
  fun _ t _ u => (s.score (a t) (b u)).mp (h _ t _ u)

lemma marked (a : A ⊆ T.kit.tokens) {m} (h : T.kit.Marked A m) : T'.kit.Marked A m :=
  ⟨h.subset,s.before (Subset.trans sdiff_subset a) (h.subset.trans a) h.before⟩

lemma box {F R} (a : Box F T.kit R A) : Box F T'.kit R A :=
  {a with valid := s.sub a.valid}

lemma testWord {F R m} (a : TestWord F T.kit R A m) : TestWord F T'.kit R A m :=
  ⟨s.box a.toBox,s.marked a.valid a.marked,a.slots⟩

end Sync
end Tray

lemma Kit.Marked.pay {T : Tray} {A m} (h : T.kit.Marked A m)
    {s} (hs : s ∈ m.slots) :
    m.badge s ∈ A.pay ∧ ∀ b ∈ A.pay, b.slot = s → b ≠ m.badge s → T.lags b (m.badge s) := by
  refine ⟨Tokens.pay_mono h.subset (Marker.badge_mem hs),fun b hb e n => ?_⟩
  obtain ⟨t,a,rfl⟩ := mem_image.mp hb
  refine Tray.lags_pay (h.before _ (mem_sdiff.mpr ⟨a,?_⟩) _ (Marker.token_mem hs))
  intro h
  obtain ⟨s',-,rfl⟩ := Marker.mem_word.mp h
  change s' = s at e
  subst s'
  exact n rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Supply

namespace OAI.NumberTheory.Langlands.UFrame.Epoch

open Filter
variable {I X : Type*} {U : UFrame I} {E : U.Epoch}

lemma Frozen.mem_finset {s : I → Finset X} (h : E.Frozen s)
    {x : I → X} (hx : ∀ᶠ i in U.f, x i ∈ s i) : E.Frozen x := by
  apply E.eventually_iff.mpr
  filter_upwards [h,E.eventually_iff.mp hx,E.fixed] with i f g k
  have : ∃ a : X, ∀ᶠ j in (E.inn i).f, x j = a := by
    by_contra e
    have h : ∀ᶠ j in (E.inn i).f, ∀ a ∈ s i, x j ≠ a := by
      refine (eventually_all_finset _).mpr fun a _ => ?_
      exact Ultrafilter.compl_mem_iff_notMem.mpr fun t => e ⟨a,t⟩
    obtain ⟨_,h,f,g⟩ := (h.and (f.and g)).exists
    exact h _ (f ▸ g) rfl
  obtain ⟨_,a⟩ := this
  filter_upwards [a,k] with j g k
  rw [k,g]
  exact a

lemma Frozen.subset_finset {s : I → Finset X} (h : E.Frozen s)
    {x : I → Finset X} (hx : ∀ᶠ i in U.f, x i ⊆ s i) : E.Frozen x :=
  (h.comp Finset.powerset).mem_finset (hx.mono fun _ => Finset.mem_powerset.mpr)

end OAI.NumberTheory.Langlands.UFrame.Epoch

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Valid
variable {I : Type} {U : UFrame I} {D : Deck U} (v : D.Valid)
include v

open Filter

lemma fixed_tokens : D.epoch.Frozen (fun i => (D.kit i).tokens) :=
  v.sync.mono fun _ h => h.mono fun _ s => s.tokens.symm

lemma freeze {A : I → Tokens} (h : ∀ᶠ i in U.f, A i ⊆ (D.kit i).tokens) :
    D.epoch.Frozen A := v.fixed_tokens.subset_finset h

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Valid
