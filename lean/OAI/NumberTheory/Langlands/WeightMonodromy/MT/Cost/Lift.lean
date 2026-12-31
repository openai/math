module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Pair

/-!
# Lift along a board extension and height increase
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Set

variable {G : Geo finiteKit} {B : Bank} {A : AL} {X Y : L} {b c : Board}

namespace Cost

variable (m : X → Ω)

/-- Conversion by promotions. -/
def Buy (P Q : Set (Test G)) (d : ℝ → ℝ) : Prop :=
  ∃ f : State G X → State G X,
    (∀ x y, dist (f x) (f y) ≤ dist x y) ∧
    (∀ x, Improves (f x) x) ∧
    ∀ x, LowAll x 0 → Actual x m P →
      Actual (f x) m Q ∧ ∀ δ : ℝ, 0 ≤ δ → cost δ (f x) ≤ cost δ x + d δ

namespace Buy

lemma nil : Buy (G := G) m ∅ ∅ 0 :=
  ⟨id, fun _ _ => le_rfl,Improves.refl,
    fun _ _ h => ⟨h,fun _ _ => by simp⟩⟩

variable {m} {P Q P' Q' : Set (Test G)} {d d' : ℝ → ℝ}

lemma replace (h : Buy m P Q d)
    (hp : ∀ x : State G X, LowAll x 0 → Actual x m P' → Actual x m P) :
    Buy m P' Q d := by
  obtain ⟨f,hf,fi,fs⟩ := h
  exact ⟨f,hf,fi,fun x lx px => fs x lx (hp x lx px)⟩

lemma union (h : Buy m P Q d) (k : Buy m P' Q' d') :
    Buy m (P ∪ P') (Q ∪ Q') (d + d') := by
  obtain ⟨f,hf,fi,fs⟩ := h
  obtain ⟨g,hg,gi,gs⟩ := k
  refine ⟨g ∘ f,fun x y => (hg _ _).trans (hf x y),fun x => (gi _).trans (fi x),?_⟩
  intro x lx px
  obtain ⟨fq,fc⟩ := fs x lx (fun t ht => px t (.inl ht))
  obtain ⟨gq,gc⟩ := gs (f x) ((fi x).low lx)
    (fun t ht => (fi x).sees (px t (.inr ht)))
  refine ⟨fun t ht => ht.elim ((fq.improve (gi _)) t) (gq t), fun δ hd => ?_⟩
  rw [Pi.add_apply,← add_assoc]
  exact (gc δ hd).trans (add_le_add (fc δ hd) le_rfl)

variable (m)

lemma single [FiniteAPI G] [CostBridge G] {r v : Em G A}
    (hr : Em.c G A 0 ≤ r) (hv : r ≤ v) (a : Ω → A) :
    Buy m {test r a} {test v a} (fun δ => cap δ v - cap δ r) := by
  refine ⟨fun x => promote v x (a ∘ m), fun x y => promote_dist ..,
    fun x => promote_improves .., fun x lx px => ⟨?_,?_⟩⟩
  · rintro t (rfl : t = _)
    exact promote_sees v lx _
  · intro δ hd
    exact promote_cost (px (test r a) rfl) hr hv hd

variable [B.OK] [FiniteAPI B.geo] [CostBridge B.geo]

lemma screen {s : Cut} (hs : MeasurableSet s) {h k} (hh : 0 ≤ h) (hk : h ≤ k)
    (a : Ω → A) :
    Buy m {test (B.screen A s h) a} {test (B.screen A s k) a}
      (fun δ => cap δ (B.screen A s k) - cap δ (B.screen A s h)) :=
  single m (B.c_zero_le_screen _ hs hh) (B.screen_mono _ hs hk) a

lemma item (p : Item) {h k} (hh : 0 ≤ h) (hk : h ≤ k) :
    Buy m {t | t ∈ p.2.rear B h} {t | t ∈ p.2.rear B k}
      (fun δ => itemCap B k δ p - itemCap B h δ p) := by
  obtain ⟨A,p⟩ := p
  simp only [itemCap]
  cases p with
  | leaf =>
    simp only [Paid.rear,List.mem_singleton,List.map_singleton,List.sum_singleton]
    exact screen m (measurable_trim _).compl hh hk _
  | frag s _ ps port ne =>
    simp only [Paid.rear, List.mem_cons, List.not_mem_nil, or_false, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_sub_add_comm]
    have hs := measurable_trim s
    let f := (Paid.frag s A ps port ne).eval
    exact (screen m hs.compl hh hk f).union
      (screen (B := B) m hs hh hk (fun ω => port (fun i => (ps i).eval ω) - f ω))

lemma rear_height (b : Board) {h k} (hh : 0 ≤ h) (hk : h ≤ k) :
    Buy m (rear B b h) (rear B b k) (fun δ => base B b k δ - base B b h δ) := by
  induction (bot_le : ⊥ ≤ b) using Board.induction_le with
  | refl =>
    simp only [rear_bot,base_bot,sub_self]
    exact nil m
  | step _ _ p hn _ ih =>
    simp only [rear_add,base_add hn,add_sub_add_comm]
    rw [union_comm, union_comm {t | t ∈ p.2.rear B k}]
    exact ih.union (item m p hh hk)

omit [FiniteAPI B.geo] [CostBridge B.geo] in
private lemma zero_item (p : Item) :
    (∀ x : State B.geo X, LowAll x 0 → Actual x m {t | t ∈ p.2.rear B 0}) ∧
    ∀ δ, itemCap B 0 δ p = 0 := by
  have e : ∀ A s, B.screen A s 0 = Em.c B.geo A 0 := by
    intro A s
    unfold Bank.screen
    rw [show patch s 0 = fun _ => 0 by ext; simp [patch],B.shade_const]
  obtain ⟨A,p⟩ := p
  cases p <;>
    simp [itemCap,Paid.rear,e,test,cap_anchor_zero,Actual,-Em.c_zero]
  · exact fun _ h => sees_low h _ _
  · exact fun _ h => ⟨sees_low h _ _, sees_low h _ _⟩

lemma new_item (p : Item) {k} (hk : 0 ≤ k) :
    Buy m ∅ {t | t ∈ p.2.rear B k} (fun δ => itemCap B k δ p) := by
  obtain ⟨z,zc⟩ := zero_item (B := B) m p
  have h := item (B := B) m p le_rfl hk
  simp only [zc,sub_zero] at h
  exact h.replace fun x hx _ => z x hx

lemma extension (bc : b ≤ c) {h k} (hh : 0 ≤ h) (hk : h ≤ k) :
    Buy m (rear B b h) (rear B c k) (fun δ => base B c k δ - base B b h δ) := by
  induction bc using Board.induction_le with
  | refl => exact rear_height m _ hh hk
  | step _ _ p hn _ ih =>
    simp only [rear_add,base_add hn,add_comm _ (itemCap ..),add_sub_assoc]
    have j := (new_item m p (hh.trans hk)).union ih
    rw [empty_union] at j
    exact j

end Buy

lemma lift [B.OK] [FiniteAPI B.geo] [CostBridge B.geo] [TapAPI B]
    (T : Tape b.slots) (U : Tape c.slots) (hbc : b ≤ c) {h k : ℝ} (hk : h ≤ k) :
    Transfer B b.slots T h 0 U k 0 := by
  have sub := Board.slots_mono hbc
  obtain ⟨V⟩ := Tape.nonempty (c.slots_finite.sdiff (t := b.slots))
  let W : Tape c.slots := T.prod V (union_sdiff_cancel sub).symm disjoint_sdiff_self_right
  have g := transfer_gate (B := B) W U k 0
  rw [push_zero] at g
  refine Transfer.trans ?_ (g.mono sub)
  let i : T.Space B → W.Space B := fun x => x ⊗ₑ (0 : V.Space B)
  have di : ∀ x y, dist (i x) (i y) = dist x y := fun _ _ => dist_tens_tens_right ..
  have ci : ∀ x, Cedes b.slots x T.draw (i x) W.draw := fun _ => T.cedes_left V ..
  by_cases hh : 0 ≤ h
  swap
  · exact ⟨i,fun _ _ => (di ..).le,ci,fun _ hx => (hh hx.nonneg).elim⟩
  obtain ⟨f,df,hf,rf⟩ := Buy.extension (B := B) (X := W.A.lab) W.draw hbc hh hk
  refine ⟨f ∘ i, fun x y => (df ..).trans_eq (di x y),
    fun x => (ci x).trans (fun _ r _ _ => hf _ r _),?_⟩
  intro x hx
  have hi := hx.give (ci x) (low_tens (B := B) hx.low (low_zero _ V.A.lab))
  obtain ⟨a,co⟩ := rf (i x) hi.low hi.actual
  refine ⟨⟨hh.trans hk,(hf _).low hi.low,a⟩,fun δ hd => ?_⟩
  rw [Function.comp_apply,bill_zero,bill_zero]
  have e : cost δ (i x) = cost δ x :=
    (cost_tens δ x (0 : V.Space B)).trans (by rw [cost_zero, add_zero])
  linarith only [co δ hd,e]

end Cost
end OAI.NumberTheory.Langlands.WeightMonodromy.MT
