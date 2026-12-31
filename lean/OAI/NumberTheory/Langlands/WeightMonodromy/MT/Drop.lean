module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceCap
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Pair

/-!
# Retraction along a board extension

Grade one paid slot at a time. Its rear demands pass to the kernel
grade (the port term drops out), which costs at least the corresponding
rear baseline. Keep the quotient grade and iterate.

A variant of the expense bound allows a read-line reference state on
a smaller sub-tape; this is for use in decoupling.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Set

variable {G : Geo finiteKit} {B : Bank} {A : AL} {X Y : L} {b c : Board}

open MeasureTheory Analysis.Langlands.Square

lemma cap_compl (B : Bank) [B.OK] (A : AL) {s : Cut} (hs : MeasurableSet s) (h δ : ℝ) :
    cap δ (B.screen A sᶜ h) + cap δ (B.screen A s h) = cap δ (Em.c B.geo A h) := by
  rw [B.cap_screen A hs.compl, B.cap_screen A hs, ← B.shade_const A h,
    B.cap_shade A (reg_const h), integral_const, smul_eq_mul,
    ← mul_add, ← add_mul, measureReal_compl hs]
  rw [sub_add_cancel]

lemma sees_compl [B.OK] [ShadeJoinAPI B] {s : Cut} (hs : MeasurableSet s) {h}
    (hh : 0 ≤ h) {x : State B.geo X} {f}
    (ht : Sees (B.screen A sᶜ h) x f) (hu : Sees (B.screen A s h) x f) :
    Sees (Em.c B.geo A h) x f := by
  have e : patch sᶜ h ⊔ patch s h = fun _ => h := by
    ext a; by_cases ha : a ∈ s <;> simp [patch,ha,hh]
  rw [← B.shade_const, ← e]
  exact ShadeJoinAPI.sees_sup (reg_patch hs.compl _) (reg_patch hs _) ht hu

section

variable [FiniteAPI G] {r : Em G A} {x : State G (X.prod A.lab)}

lemma kernel_sees_self {g} (h : Sees r x g) (he : ∀ a, g a = a.2) :
    Sees r (grade x).2 id := by
  rw [funext he] at h
  exact sees_iff.mpr (le_antisymm ((miss_snd r x id).trans_eq h.zero) (miss_nonneg ..))

lemma kernel_sees_diff {g} (low : LowAll x 0) (h : Sees r x g)
    (f : X → A) (he : ∀ a, g a = f a.1 - a.2) :
    Sees r (grade x).2 id := by
  have k : Sees r x (fun a => - f a.1 + a.2) := by
    have e : (fun a => - g a) = fun a => - f a.1 + a.2 := by
      ext a
      rw [he,neg_sub,sub_eq_neg_add]
    rw [← e]
    exact h.neg
  exact sees_iff.mpr (le_antisymm ((miss_snd_add r low (fun a => -f a) id).trans_eq k.zero)
    (miss_nonneg ..))

end

namespace Cost

variable [B.OK] [FiniteAPI B.geo] [ShadeJoinAPI B]

lemma drop_kernel (p : Paid A) (hq : p.parents ⊆ b.items)
    (draw : X.prod A.lab → Ω) (self : ∀ a, p.eval (draw a) = a.2)
    (m : X → Ω) (matchDraw : ∀ a i, i ∈ b.slots → draw a i = m a.1 i)
    (x : State B.geo (X.prod A.lab)) {h} (hh : 0 ≤ h) (low : LowAll x 0)
    (hx : ∀ t ∈ p.rear B h, Sees t.r x (t.f ∘ draw))
    {δ} (hd : 0 ≤ δ) :
    itemCap B h δ ⟨A,p⟩ ≤ cost δ (grade x).2 := by
  simp only [itemCap]
  cases p with
  | leaf i s =>
    rw [Paid.rear] at hx ⊢
    rw [List.map_singleton,List.sum_singleton]
    exact fresh_le (kernel_sees_self (hx _ List.mem_cons_self) self)
      (B.c_zero_le_screen _ (measurable_trim s).compl hh) hd
  | frag s _ ps port ne =>
    rw [Paid.rear] at hx ⊢
    rw [List.map_cons,List.map_singleton,List.sum_cons,List.sum_singleton]
    change cap δ (B.screen A (trim s)ᶜ h) + cap δ (B.screen A (trim s) h) ≤ _
    have hs := measurable_trim s
    rw [cap_compl B A hs]
    apply fresh_le _ (emit_anchor _ _ _ hh) hd
    have h2 := hx _ (List.mem_cons.mpr (Or.inr List.mem_cons_self))
    refine sees_compl hs hh (kernel_sees_self (hx _ List.mem_cons_self) self) ?_
    let f := fun ω => port (fun i => (ps i).eval ω)
    refine kernel_sees_diff low h2 (f ∘ m) ?_
    intro a
    change f (draw a) - (Paid.frag s A ps port ne).eval (draw a) = f (m a.1) - a.2
    rw [self]
    exact congrArg (· - a.2) ((Board.port_read hq).dependsOn (matchDraw a))

variable [CostBridge B.geo]

lemma drop_add (T : Tape b.slots) (p : Item) (hn : p ∉ b.items)
    (hq : p.2.parents ⊆ b.items)
    (hu : (b.add p hq).slots = b.slots ∪ {p.slot})
    (ds : Disjoint b.slots {p.slot})
    (h : ℝ) (z : T.Space B) :
    Transfer B b.slots (T.prod (Tape.single p.slot rfl) hu ds)
      h (z ⊗ₑ (0 : State B.geo p.1.lab)) T h z := by
  let S := Tape.single p.slot rfl
  refine ⟨fun x => (grade (A := T.A.lab) (B := p.1.lab) x).1,
    dist_grade_fst (G := B.geo) (X := T.A.lab) (Y := p.1.lab),
    T.cedes_fst S hu ds, ?_⟩
  let draw : T.A.lab.prod p.1.lab → Ω := (T.prod S hu ds).draw
  have self : ∀ a, p.2.eval (draw a) = a.2 :=
    fun a => (T.prod_draw_right S hu ds a p.slot rfl).trans (Tape.single_draw ..)
  intro (x : State B.geo (T.A.lab.prod p.1.lab)) hx
  have hy := (hx.shrink (b.le_add p hq)).give
    (T.cedes_fst S hu ds x) (low_grade_fst hx.low)
  refine ⟨hy,fun δ hd => ?_⟩
  have h1 : itemCap B h δ p ≤ cost δ (grade x).2 :=
    drop_kernel p.2 hq draw self T.draw (T.prod_draw_left S hu ds)
      x hx.nonneg hx.low
      (fun t ht => hx.actual t ⟨p,mem_insert _ _,ht⟩) hd
  have h2 := bill_grade x z 0 hd
  rw [bill_zero] at h2
  rw [base_add hn]
  rw [add_comm (base _ _ _ _), ← sub_sub]
  exact sub_le_sub (le_sub_iff_add_le.mpr ((add_le_add le_rfl h1).trans h2)) le_rfl

lemma drop_exists {s} (R : Tape s) (T : Tape b.slots)
    (hs : s ⊆ b.slots) {q} (pr : R.Projects T q)
    (h t : ℝ) (bc : b ≤ c) :
    ∃ (U : Tape c.slots), ∃ r, R.Projects U r ∧
      Transfer B b.slots U h (readLine B.geo r t) T h (readLine B.geo q t) := by
  induction bc using Board.induction_le with
  | refl => exact ⟨T,q,pr,.refl⟩
  | step a ha p hn hq ih =>
    obtain ⟨U,r,ur,hr⟩ := ih
    have hu : (a.add p hq).slots = a.slots ∪ {p.slot} := by
      rw [Board.slots_add,union_comm,singleton_union]
    have ds : Disjoint a.slots {p.slot} :=
      disjoint_singleton_right.mpr (Board.mem_slots.not.mpr hn)
    let S := Tape.single p.slot rfl
    have sub := Board.slots_mono ha
    have proj := ur.trans (U.projects_left S hu ds) (hs.trans sub)
    refine ⟨_,_,proj,Transfer.trans ?_ hr⟩
    have e := readLine_comp B.geo r (.fst _ S.A.lab) t
    change _ = push (.refl _) _ at e
    erw [push_refl] at e
    rw [e]
    exact (drop_add U p hn hq hu ds h _).mono sub

lemma drop_project {s} (R : Tape s) (T : Tape b.slots)
    (hs : s ⊆ b.slots) {q} (pr : R.Projects T q)
    (U : Tape c.slots) (h t : ℝ) (bc : b ≤ c) :
    ∃ r, R.Projects U r ∧
      Transfer B b.slots U h (readLine B.geo r t) T h (readLine B.geo q t) := by
  obtain ⟨V,r,vr,hr⟩ := drop_exists (B := B) R T hs pr h t bc
  have sub := Board.slots_mono bc
  refine ⟨_,vr.pull U (hs.trans sub),Transfer.trans ?_ hr⟩
  refine Transfer.mono ?_ sub
  have g := transfer_gate U V h (readLine B.geo (r.pull (U.gate V)) t)
  rw [readLine_pull] at g ⊢
  simpa using g

lemma retract (T : Tape b.slots) (U : Tape c.slots) (bc : b ≤ c) (h : ℝ) :
    Transfer B b.slots U h 0 T h 0 := by
  obtain ⟨_,_,hr⟩ := drop_project (B := B) T T Subset.rfl T.projects_all U h 0 bc
  simpa only [readLine_zero] using hr

end Cost
end OAI.NumberTheory.Langlands.WeightMonodromy.MT
