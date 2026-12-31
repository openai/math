module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Pegged
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.DeckStock
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation

/-!
# Deck calendar
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


def era (n : ℕ) := Lane.history (n+1) n

def page (p : Ticket) (s : ℕ) := p.shape.onSlots {s}

/-- Cross-compatibility. A ticket's auxiliary palette has the
ability to adjust widths from all slower designs. -/
structure Calendar (T : Tray) (F : Face) : Prop where
  names : T.Names
  chain : ∀ {p q}, p ∈ T → q ∈ T → p ≤ q ∨ q ≤ p
  covers : ∀ {p}, p ∈ T → F ⊆ p.shape
  agree : ∀ {p q}, p ∈ T → q ∈ T → p.draft.n = q.draft.n → p.draft = q.draft
  history : ∀ {p}, p ∈ T → ∀ {n}, p.draft.n ≤ n → p.lane.tokens ⊆ era n
  count : ∀ {p q}, p ∈ T → q ∈ T → p.draft.n < q.draft.n →
    ∀ s ∈ F.slots, p.draft.count (page p s).card ≤ q.draft.n
  palette : ∀ {p q}, p ∈ T → q ∈ T → p.draft.n ≤ q.draft.n →
    ∀ t ∈ p.lane.tokens, t.allBadges p.draft ⊆ q.draft.palette

variable {I : Type} {U : UFrame I} {D : Deck U} {F : Face}

private def roll (F : Face) (p : Ticket) : ℕ :=
  p.badges.sup Draft.encodeBadge + F.slots.sup fun s => p.draft.count (page p s).card


private lemma roll_lt (v : D.Valid) (F : Face) :
    ∀ᶠ i in U.f, ∀ p ∈ D.tray i, ∀ q ∈ D.tray i,
      p.draft.n < q.draft.n → roll F p < q.draft.n := by
  simp only [Deck.tray, forall_mem_image, eventually_all_finset]
  intro a ha b hb
  rcases v.chain _ ha _ hb with h|h
  · rcases h.1.1 with e|k
    · exact Eventually.of_forall fun i l => False.elim <|
        l.ne (congrArg (fun d : Design U => (d.seq i).n) e)
    · have f : b.tempo.design.lo.Frozen (fun i => roll F (a.ticket i)) :=
        (((v.tempo _ ha).design.frozen.mono k.1).comp fun d =>
          roll F ⟨d,0,a.shape,a.name⟩)
      exact (fresh_above f (v.tempo _ hb).design.fresh).mono fun _ k _ => k
  · filter_upwards [v.focus] with i f
    exact fun k => ((not_lt_of_ge ((f.cmp hb ha).mp h).1) k).elim

lemma calendar (v : D.Valid) (c : D.Covers F) :
    ∀ᶠ i in U.f, Calendar (D.tray i) F := by
  filter_upwards [roll_lt v F,v.focus,v.pool] with i r f pool
  have agree {p q} (hp : p ∈ D.tray i) (hq : q ∈ D.tray i)
      (e : p.draft.n = q.draft.n) : p.draft = q.draft := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    simp [Card.ticket,f.design ha hb e]

  have history {p} (hp : p ∈ D.tray i) {n} (h : p.draft.n ≤ n) :
      p.lane.tokens ⊆ era n := by
    obtain ⟨_,a,rfl⟩ := mem_image.mp hp
    exact fun _ t => Lane.history_of_lt (pool _ a n h) (Lane.listed t)
      (Nat.lt_succ_of_le ((Lane.listed t).batch.trans h))
  refine ⟨v.tray_names _,?_,?_,agree,history,?_,?_⟩
  · intro _ _ hp hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    rw [←f.cmp ha hb,←f.cmp hb ha]
    exact v.chain _ ha _ hb
  · intro _ hp
    obtain ⟨_,a,rfl⟩ := mem_image.mp hp
    exact c _ a
  · intro p _ hp hq h _ hs
    apply le_trans _ (r _ hp _ hq h).le
    exact le_trans (le_sup (f:=fun s => p.draft.count (page p s).card) hs) (Nat.le_add_left ..)
  · intro p q hp hq h t ht x hx
    rcases h.eq_or_lt with e|lt
    · rw [agree hp hq e] at hx
      exact mem_union_left _ (mem_biUnion.mpr ⟨t,history hp h ht,hx⟩)
    · have xb : x ∈ p.badges :=
        mem_union_left _ (mem_biUnion.mpr ⟨t,ht,hx⟩)
      have g : Draft.encodeBadge x < q.draft.n :=
        lt_of_le_of_lt ((le_sup (f:=Draft.encodeBadge) xb).trans (Nat.le_add_right ..))
          (r _ hp _ hq lt)
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_range.mpr g,
        Function.leftInverse_invFun Draft.encodeBadge.injective x⟩)


def limit (d : Draft) (k : ℕ) :=
  d.n + (range k).sup d.count

def β (d : Draft) (k : ℕ) : ℝ := d.surplus k

def crumb (d : Draft) (k : ℕ) : ℝ := d.grain k

lemma β_eq (d : Draft) (k : ℕ) : β d k = (d.fee k + 1 : ℝ)⁻¹ := by simp [β,Draft.surplus]

lemma β_pos (d : Draft) (k : ℕ) : 0 < β d k := by rw [β_eq]; positivity

lemma β_le (d : Draft) (k : ℕ) : β d k ≤ 1 := by
  rw [β_eq]; exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))

lemma crumb_eq (d : Draft) (k : ℕ) : crumb d k = (d.count k : ℝ)⁻¹ := by
  simp [crumb,Draft.grain]

lemma count_pos (d : Draft) (k : ℕ) : 0 < d.count k := Nat.succ_pos _

lemma crumb_pos (d : Draft) (k : ℕ) : 0 < crumb d k := by
  rw [crumb_eq]
  have := count_pos d k
  positivity

lemma count_crumb (d : Draft) (k : ℕ) : (d.count k : ℝ) * crumb d k = 1 := by
  rw [crumb_eq]
  have := count_pos d k
  exact mul_inv_cancel₀ (by positivity)


private lemma tiny {E : U.Epoch} {x : I → ℝ} (e : E.Frozen x) (p : ∀ i, 0 < x i)
    {n : I → ℕ} (g : ∀ᶠ i in U.f, Tendsto n (E.inn i).f atTop) :
    ∀ᶠ i in U.f, (n i + 1 : ℝ)⁻¹ ≤ x i := by
  filter_upwards [fresh_above (e.comp fun y => ⌈y⁻¹⌉₊) g] with i h
  rw [inv_le_comm₀ (by positivity) (p i)]
  exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr h.le).trans (le_add_of_nonneg_right zero_le_one))

/-- Double-diagonal control. -/
lemma diagonal {d : Design U} (v : d.Valid) (k : ℕ)
    (P : ℕ → ℕ → ℝ → ℝ → Prop)
    (p : ∀ n m, ∃ b : ℝ, 0 < b ∧ ∀ x : ℝ, 0 < x → x ≤ b →
       ∃ g : ℝ, 0 < g ∧ ∀ y, y ≤ g → P n m x y) :
    ∀ᶠ i in U.f, P (d.seq i).n (limit (d.seq i) k) (β (d.seq i) k) (crumb (d.seq i) k) := by
  choose b bp bg using p
  have gg (n m) (x : ℝ) : ∃ g : ℝ, 0 < g ∧
      (0 < x → x ≤ b n m → ∀ y, y ≤ g → P n m x y) := by
    by_cases h : 0 < x ∧ x ≤ b n m
    · obtain ⟨g,l,z⟩ := bg n m x h.1 h.2
      exact ⟨g,l,fun _ _ => z⟩
    · exact ⟨1,one_pos,fun l r => (h ⟨l,r⟩).elim⟩

  choose g gp gb using gg
  obtain ⟨e,m,-,-,t⟩ := v.timing
  have n : (e (2*k+1)).Frozen (fun i => (d.seq i).n) :=
    (t 0).1.mono (m (by omega))
  have l : (e (2*k+1)).Frozen (fun i => limit (d.seq i) k) := by
    have f (j) (h : j ∈ range k) : (e (2*k+1)).Frozen (fun i => (d.seq i).count j) := by
      have := mem_range.mp h
      exact ((t (2*j+2)).1.mono (m (by omega))).comp Nat.succ
    filter_upwards [n,(eventually_all_finset (range k)).mpr f] with i n f
    filter_upwards [n,(eventually_all_finset (range k)).mpr f] with i n f
    rw [limit,n,limit,sup_congr rfl f]
  have bF : (e (2*k+1)).Frozen (fun i => b (d.seq i).n (limit (d.seq i) k)) := by
    filter_upwards [n,l] with i n l
    filter_upwards [n,l] with i n l
    rw [n,l]
  have gF : (e (2*k+2)).Frozen (fun i => g (d.seq i).n (limit (d.seq i) k) (β (d.seq i) k)) := by
    have w : e (2*k+1) ≤ e (2*k+2) := m (by omega)
    filter_upwards [n.mono w,l.mono w,(t (2*k+1)).1] with i n l f
    filter_upwards [n,l,f] with i n l f
    simp only [n,l,β_eq,Draft.fee,f]

  filter_upwards [tiny bF (fun _ => bp ..) (t _).2, tiny gF (fun _ => gp ..) (t _).2] with i a z
  apply gb _ _ _ (β_pos ..)
  · rw [β_eq]; exact a
  · simpa only [crumb_eq,Draft.count,Nat.cast_add,Nat.cast_one] using z

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
