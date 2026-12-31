module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calendar.Charges
import OAI.NumberTheory.Langlands.LatticeModifications.Calendar
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Calendar
import OAI.NumberTheory.Langlands.Settlement
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Incidence

/-!
# Legacy binary: absolute expenses

Budget equivalence for any lane of a valid deck,
in particular Touchdown.Last.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calendar

open Supply Filter
open scoped Topology

open Touchdown

/-- Width items absolute cost, grain treated as tuple. -/
def chips (Y : Badges) : ℝ := ∑ b ∈ Y, b.q

theorem chip_nonneg (Y) : 0 ≤ chips Y :=
  Finset.sum_nonneg fun _ _ => Rat.cast_nonneg.mpr (Badge.pos _).le

def both (B : Badges) (D : Finset Badges) :=
  chips B + ∑ Y ∈ D, chips Y

def expense (T : Tray) (A : Tokens) :=
  both (T.base A) (T.dust A)

def squares (T : Tray) (A : Tokens) : ℝ :=
  (∑ b ∈ T.base A, (b.q : ℝ)^2) + ∑ Y ∈ T.dust A, chips Y ^ 2

def chipMax (B : Badges) (D : Finset Badges) (r : ℝ) :=
  (∀ b ∈ B, (b.q : ℝ) ≤ r) ∧ ∀ Y ∈ D, chips Y ≤ r

theorem squared {T : Tray} {A r} (h : chipMax (T.base A) (T.dust A) r) :
    0 ≤ squares T A ∧ squares T A ≤ expense T A * r := by
  unfold squares expense both
  refine ⟨add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _), ?_⟩
  rw [add_mul,chips,Finset.sum_mul,Finset.sum_mul]
  simp only [sq]
  exact add_le_add
    (Finset.sum_le_sum fun b x =>
      mul_le_mul_of_nonneg_left (h.1 _ x) (Rat.cast_nonneg.mpr b.pos.le))
    (Finset.sum_le_sum fun _ x => mul_le_mul_of_nonneg_left (h.2 _ x) (chip_nonneg _))

def tokenFee (d : Draft) (t : Token) :=
  both (t.base d) (t.grains d)

open Finset

private theorem breakdown {p : Ticket} {T : Tray} (nm : T.Names) (m : p ∈ T)
    {A : Tokens} (s : A ⊆ p.lane.tokens) :
    T.base A = A.biUnion (fun t => t.base p.draft) ∧
    T.dust A = A.biUnion (fun t => t.grains p.draft) ∧
    expense T A = ∑ t ∈ A, tokenFee p.draft t := by
  have l {t} (x : t ∈ A) : T.lookup t.addr.lane = p := by
    rw [(Lane.listed (s x)).name]
    exact nm.lookup m
  have b : T.base A = _ := biUnion_congr rfl (fun t h =>
    show t.base _ = t.base p.draft from by rw [l h])
  have d : T.dust A = _ := biUnion_congr rfl (fun t h =>
    show t.grains _ = t.grains p.draft from by rw [l h])
  refine ⟨b,d,?_⟩
  unfold expense tokenFee both
  rw [b,d,chips,sum_biUnion,sum_biUnion,← sum_add_distrib]
  · rfl
  · intro _ h _ _ ne
    apply disjoint_left.mpr
    intro Y y z
    obtain ⟨q,f⟩ := Token.grain_nonempty (Lane.listed (s h)) y
    obtain ⟨_,_,_,a⟩ := Token.grain_core y f
    obtain ⟨_,_,_,b⟩ := Token.grain_core z f
    apply ne
    cases Request.badge_injective (a.symm.trans b)
    rfl
  · intro _ _ _ _ ne
    apply disjoint_left.mpr
    intro q y z
    obtain ⟨_,_,a⟩ := Token.base_core y
    obtain ⟨_,_,b⟩ := Token.base_core z
    apply ne
    cases Request.badge_injective (a.symm.trans b)
    rfl

private theorem chip {q : ℚ} (u : 0 < q) (t k i c) :
    (Request.core t k i c q).badge.q = q :=
  ite_eq_left u

private theorem bundle {q : ℚ} (u : 0 < q) (t k i) (F : Face) :
    chips (F.image (fun c => (Request.core t k i c q).badge)) =
      (F.card : ℝ) * q := by
  unfold chips
  rw [sum_image]
  · simp [chip u]
  · intro _ _ _ _ e
    cases Request.badge_injective e
    rfl

private theorem bundle_inj {F : Face} (h : F.Nonempty) (q t) :
    Function.Injective
      (fun i => F.image (fun c => (Request.core t 0 i c q).badge)) := by
  intro i j e
  obtain ⟨c,r⟩ := h
  obtain ⟨_,_,e⟩ := mem_image.mp ((subset_of_eq e) (mem_image_of_mem _ r))
  cases Request.badge_injective e
  rfl

private theorem dust_charge {t : Token} {F : Face}
    (g : t.kind = .dust F) (h : F.Nonempty) (d : Draft) :
    tokenFee d t = (F.card : ℝ) * (d.surplus F.card : ℝ) + F.card := by
  have p := Vacuum.count_pos d F.card
  rw [tokenFee,both,Token.base,Token.grains,g,sum_image (bundle_inj h _ _).injOn]
  rw [bundle (by unfold Draft.surplus; positivity)]
  simp_rw [bundle (show 0 < d.grain F.card by unfold Draft.grain; positivity)]
  rw [sum_const,nsmul_eq_mul,card_range]
  unfold Draft.grain
  push_cast
  field_simp

private theorem dust_count {l : Lane} {t} {F} (a : l.Listed t) (g : t.kind = .dust F) :
    F.card ≤ l.shape.card := by
  rw [(a.dust g).1]
  exact card_le_card (filter_subset ..)

private theorem bounded {p : Ticket} {t} (a : p.lane.Listed t) :
    cost t ≤ tokenFee p.draft t ∧
    tokenFee p.draft t ≤ 2*((p.shape.card : ℝ)+1)*cost t + 1*(thin p.draft.n : ℝ) := by
  have n : t.addr.n = p.draft.n := a.n
  have u := mesh_pos p.draft.n
  have v := thin_pos p.draft.n
  have e : 1 ≤ 2*((p.shape.card : ℝ)+1) := by
    linarith [Nat.cast_nonneg (α := ℝ) p.shape.card]
  unfold cost
  cases g : t.kind with
  | step k =>
    rw [tokenFee,both,Token.base,Token.grains,g,chips]
    simp only [n,sum_singleton,chip u,sum_empty,add_zero]
    exact ⟨le_rfl,(le_mul_of_one_le_left (by positivity) e).trans
      (le_add_of_nonneg_right (by positivity))⟩
  | mark k low =>
    rw [tokenFee,both,Token.base,Token.grains,g,chips]
    simp only [sum_singleton,Token.markBadge,g,Token.mainMark,n,chip v,sum_empty,
      mul_zero,zero_add,add_zero,one_mul]
    exact ⟨by positivity,le_rfl⟩
  | dust F =>
    have h := a.dust_nonempty g
    rw [dust_charge g h]
    have pos : (1:ℝ) ≤ F.card := by exact_mod_cast card_pos.mpr h
    refine ⟨pos.trans (le_add_of_nonneg_left
      (mul_nonneg (by positivity) (Vacuum.β_pos ..).le)),?_⟩
    have q : (F.card : ℝ) ≤ p.shape.card := by exact_mod_cast dust_count a g
    simp only [mul_one]
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    have k : (F.card : ℝ)*(p.draft.surplus F.card : ℝ) ≤ F.card :=
      mul_le_of_le_one_right (by positivity) (Vacuum.β_le ..)
    linarith only [k,q]

def delta (F : Face) (n : ℕ) : ℝ := ((F.card : ℝ)+1)*(mesh n : ℝ)

private theorem small {p : Ticket} {t} (a : p.lane.Listed t)
    (tuned : ∀ k ≤ p.shape.card,
      (p.draft.surplus k : ℝ) ≤ mesh p.draft.n ∧
      (p.draft.grain k : ℝ) ≤ mesh p.draft.n) :
    chipMax (t.base p.draft) (t.grains p.draft) (delta p.shape p.draft.n) := by
  have n : t.addr.n = p.draft.n := a.n
  have u := mesh_pos p.draft.n
  have v := thin_pos p.draft.n
  have d : (mesh p.draft.n : ℝ) ≤ delta p.shape p.draft.n :=
    le_mul_of_one_le_left (by positivity) (by simp)
  unfold chipMax
  constructor
  · unfold Token.base
    cases g : t.kind with
    | step k =>
      simpa only [mem_singleton,forall_eq,n,chip u] using d
    | mark k low =>
      simp only [mem_singleton,forall_eq,Token.markBadge,g,Token.mainMark,n,chip v]
      exact le_trans (by exact_mod_cast thin_small p.draft.n) d
    | dust F =>
      intro b x
      obtain ⟨_,_,rfl⟩ := mem_image.mp x
      rw [chip (by unfold Draft.surplus; positivity)]
      exact (tuned _ (dust_count a g)).1.trans d
  · intro Y y
    obtain ⟨F,i,g,_,rfl⟩ := Token.grains_eq y
    rw [bundle (by
      unfold Draft.grain; have := Vacuum.count_pos p.draft F.card; positivity)]
    have q : (F.card : ℝ) ≤ p.shape.card := by exact_mod_cast dust_count a g
    exact mul_le_mul (le_add_of_le_of_nonneg q zero_le_one)
      (tuned _ (dust_count a g)).2 (Vacuum.crumb_pos ..).le (by positivity)

variable {I : Type} {U : UFrame I} {d : Deck U} {c : Card U}

/-- On every lane of a deck, chip and grain items have size ≤ Δ,
and budget × Δ goes to zero. Total expense comparable to
Touchdown's nominal assessment (up to constant multiplicative
and additive errors). Uniform over inventory. -/
theorem winter (h : d.Valid) (q : c ∈ d) :
    Tendsto (fun i => fund (c.lane i).n * delta c.shape (c.lane i).n) U.f (𝓝 0) ∧
    ∀ᶠ i in U.f, ∀ A ⊆ (c.lane i).tokens,
      chipMax ((d.tray i).base A) ((d.tray i).dust A) (delta c.shape (c.lane i).n) ∧
      fee A ≤ expense (d.tray i) A ∧
      expense (d.tray i) A ≤ 2*((c.shape.card : ℝ)+1)*fee A + 1 := by
  constructor
  · have k : Tendsto (fun n : ℕ => (n:ℝ)^2*(mesh n:ℝ)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_natCast_atTop_atTop.const_div_atTop 1)
        (.of_forall fun n => mul_nonneg (sq_nonneg _) (Rat.cast_nonneg.mpr (mesh_pos n).le))
        ((eventually_ge_atTop 16).mono fun _ n => mesh_small n)
    unfold fund delta
    simp_rw [mul_left_comm _ ((c.shape.card : ℝ)+1)]
    simpa only [Function.comp_apply,mul_zero] using (k.comp (h.growing q)).const_mul ((c.shape.card : ℝ)+1)
  · have k (m : ℕ) := Vacuum.diagonal (h.tempo _ q).design m
      (fun n _ b g => b ≤ mesh n ∧ g ≤ mesh n)
      (fun n _ => ⟨_, Rat.cast_pos.mpr (mesh_pos n),
        fun _ _ x => ⟨_, Rat.cast_pos.mpr (mesh_pos n), fun _ y => ⟨x,y⟩⟩⟩)
    filter_upwards [(eventually_all_finset (range (c.shape.card+1))).mpr (fun m _ => k m),
      h.pool] with i tune pool A s
    have mem : c.ticket i ∈ d.tray i := mem_image_of_mem _ q
    obtain ⟨b,z,e⟩ := breakdown (h.tray_names i) mem s
    rw [b,z,e]
    constructor
    · have u t (x : t ∈ A) := small (p := c.ticket i) (Lane.listed (s x))
        (fun m v => tune m (mem_range.mpr (Nat.lt_succ_of_le v)))
      constructor
      · intro _ r
        obtain ⟨t,x,y⟩ := mem_biUnion.mp r
        exact (u t x).1 _ y
      · intro _ r
        obtain ⟨t,x,y⟩ := mem_biUnion.mp r
        exact (u t x).2 _ y
    · exact compare (s.trans (Lane.history_tokens (pool _ q _ le_rfl))) zero_le_one
        (fun t x => bounded (p := c.ticket i) (Lane.listed (s x)))

variable {A : I → Tokens}

/-- The extra budget requirement, on inventory of a lane,
is exactly the small-oh absolute expense budget. -/
theorem winter_budget (h : d.Valid) (q : c ∈ d)
    (s : ∀ᶠ i in U.f, A i ⊆ (c.lane i).tokens) :
    Budget U c.lane A ↔
      Under U (fun i => (c.lane i).n) (fun i => expense (d.tray i) (A i)) := by
  rw [← under_iff (h.growing q)
    (((winter h q).2.and s).mono fun i ⟨k,z⟩ => (k (A i) z).2)]
  exact ⟨fun v => v.cheap, fun v => ⟨s,v⟩⟩

theorem winter_squares (h : d.Valid) (q : c ∈ d) (a : Budget U c.lane A) :
    Tendsto (fun i => squares (d.tray i) (A i)) U.f (𝓝 0) :=
  ((winter_budget h q a.lane).mp a).squares (h.growing q)
    (winter h q).1 (((winter h q).2.and a.lane).mono fun _ ⟨k,z⟩ => squared (k _ z).1)

end OAI.NumberTheory.Langlands.LatticeModifications.Calendar
