module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Sec

/-!
# Placements and section notation calculus

Elementary formulas independent of kernel axioms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {G : Type} [TopologicalSpace G] [MeasurableSpace G] {t : VTape R G}
variable {x y z : Ctx R.Bundle} {ι κ : Type} {S : Finset ι} {u : ℝ}

namespace Seat

@[simp] lemma pos_blank : (blank : t.Seat x).pos = none := rfl
@[simp] lemma pos_put (hu : 0 ≤ u) (e : (t.leaf u).Emb x) :
    (put hu e).pos = some (e ()) := rfl
@[simp] lemma map_blank (f : x.Emb y) : (blank : t.Seat x).map f = blank := rfl
@[simp] lemma map_put (f : x.Emb y) (hu : 0 ≤ u) (e : (t.leaf u).Emb x) :
    (put hu e).map f = put hu (e.trans f) := rfl

variable (q : t.Seat x)

@[simp] lemma map_refl : q.map (.refl x) = q := by cases q <;> rfl

lemma map_trans (e : x.Emb y) (f : y.Emb z) :
    q.map (e.trans f) = (q.map e).map f := by cases q <;> rfl

@[simp] lemma pos_map (e : x.Emb y) : (q.map e).pos = q.pos.map e := by cases q <;> rfl

end Seat

@[simp] lemma pos_last (hu : 0 ≤ u) :
    (t.last hu x).pos = some (.inr ()) := rfl

variable {p : ι → t.Seat x} {w : ι → ℝ}

@[simp] lemma snoc_same (i : ι) (hu : 0 ≤ u) :
    t.snoc p i hu i = t.last hu x := ite_eq_left rfl

lemma snoc_ne {i j : ι} (hu : 0 ≤ u) (h : j ≠ i) :
    t.snoc p i hu j = (p j).map (.inl ..) := ite_eq_right h

lemma snoc_mem {i j : ι} (hi : i ∉ S) (hj : j ∈ S) (hu : 0 ≤ u) :
    t.snoc p i hu j = (p j).map (.inl ..) :=
  snoc_ne hu (ne_of_mem_of_not_mem hj hi)

namespace Whole

lemma empty (p : ι → t.Seat .one) : t.Whole ∅ p w where
  at_eq := by simp
  inj := by simp
  onto j := Empty.elim j

variable (h : t.Whole S p w)
include h

lemma nonneg (i : ι) (hi : i ∈ S) : 0 ≤ w i := (h.at_eq i hi).choose

lemma reindex {U : Finset κ} {f : κ → ι} (hf : Set.BijOn f U S)
    {q : κ → t.Seat x} {v : κ → ℝ}
    (hq : ∀ i ∈ U, q i = p (f i)) (hv : ∀ i ∈ U, v i = w (f i)) : t.Whole U q v where
  at_eq i hi := by rw [hq i hi, hv i hi]; exact h.at_eq _ (hf.1 hi)
  inj := by
    intro i hi j hj hij
    apply hf.2.1 hi hj
    apply h.inj (hf.1 hi) (hf.1 hj)
    simpa [hq i hi, hq j hj] using hij
  onto j := by
    obtain ⟨i,hi,hi'⟩ := h.onto j
    obtain ⟨k,hk,rfl⟩ := hf.2.2 hi
    exact ⟨k,hk,(hq k hk) ▸ hi'⟩

lemma congr {v : ι → ℝ} (hv : ∀ i ∈ S, v i = w i) : t.Whole S p v :=
  h.reindex (Set.bijOn_id _) (fun _ _ => rfl) hv

lemma snoc [DecidableEq ι] {i : ι} (hi : i ∉ S) (hw : 0 ≤ w i) :
    t.Whole (insert i S) (t.snoc p i hw) w where
  at_eq j hj := by
    rcases Finset.mem_insert.mp hj with (rfl|hj)
    · exact ⟨hw,_, snoc_same j hw⟩
    · obtain ⟨h₁,e,he⟩ := h.at_eq j hj
      rw [snoc_mem hi hj, he]
      exact ⟨h₁,_,rfl⟩
  inj := by
    have hmix : ∀ j ∈ S, (t.snoc p i hw j).pos ≠ (t.snoc p i hw i).pos := by
      intro j hj
      rw [snoc_same, snoc_mem hi hj, Seat.pos_map, pos_last]
      cases (p j).pos <;> intro he <;> cases he
    intro j hj₀ k hk hjk
    dsimp only at hjk
    rcases Finset.mem_insert.mp hj₀ with (rfl|hj) <;>
      rcases Finset.mem_insert.mp hk with (rfl|hk)
    · rfl
    · exact (hmix _ hk hjk.symm).elim
    · exact (hmix _ hj hjk).elim
    rw [snoc_mem hi hj, snoc_mem hi hk, Seat.pos_map, Seat.pos_map] at hjk
    exact h.inj hj hk (Option.map_injective (Ctx.Emb.injective _) hjk)
  onto := by
    rintro (j | ⟨⟩)
    · obtain ⟨k,hk,hkj⟩ := h.onto j
      refine ⟨k, Finset.mem_insert_of_mem hk, ?_⟩
      rw [snoc_mem hi hk, Seat.pos_map, hkj]
      rfl
    · exact ⟨i,Finset.mem_insert_self ..,by simp⟩

lemma positions : ∃ e : ↥S ≃ x.pos, ∀ i : ↥S, (p i).pos = some (e i) ∧
    x.lab (e i) = t.k.T (w i) := by
  have : ∀ i : ↥S, ∃ j : x.pos, (p i).pos = some j ∧ x.lab j = t.k.T (w i) := by
    intro i
    obtain ⟨_,f,hf⟩ := h.at_eq i i.2
    rw [hf]
    exact ⟨f (),rfl,f.lab ()⟩
  choose j hj using this
  have hinj : Function.Injective j := fun i k he => Subtype.ext <| h.inj i.2 k.2
    ((hj i).1.trans ((congrArg some he).trans (hj k).1.symm))
  have hon : Function.Surjective j := fun k =>
    let ⟨i,hi,he⟩ := h.onto k
    ⟨⟨i,hi⟩, Option.some.inj ((hj ⟨i,hi⟩).1.symm.trans he)⟩
  exact ⟨Equiv.ofBijective _ ⟨hinj,hon⟩, hj⟩

lemma iso {q : ι → t.Seat y} (hq : t.Whole S q w) :
    ∃ e : x.Iso y, ∀ i ∈ S, (p i).map e.emb = q i := by
  obtain ⟨u,hu⟩ := h.positions
  obtain ⟨v,hv⟩ := hq.positions
  let e : x.Iso y := ⟨u.symm.trans v, by
    rintro j
    obtain ⟨i,rfl⟩ := u.surjective j
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, (hv i).2, (hu i).2]⟩
  refine ⟨e,fun i hi => ?_⟩
  have he : ((p i).map e.emb).pos = (q i).pos := by
    rw [Seat.pos_map, show (p i).pos = _ from (hu ⟨i,hi⟩).1,
      show (q i).pos = _ from (hv ⟨i,hi⟩).1]
    change some (v (u.symm (u _))) = _
    rw [Equiv.symm_apply_apply]
  obtain ⟨hw,l,hl⟩ := h.at_eq i hi
  obtain ⟨_,r,hr⟩ := hq.at_eq i hi
  rw [hl, hr, Seat.map_put] at he ⊢
  have hr' : l.trans e.emb = r := Ctx.Emb.ext (by rintro ⟨⟩; exact Option.some.inj he)
  rw [hr']

end Whole

variable (t)

lemma exists_whole (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∃ x : Ctx R.Bundle, ∃ p : ι → t.Seat x, t.Whole S p w := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨.one, (fun _ => .blank), Whole.empty _⟩
  | @insert i S hi ih =>
    obtain ⟨_,_,h⟩ := ih fun j hj => hw _ (Finset.mem_insert_of_mem hj)
    exact ⟨_,_,h.snoc hi (hw i (Finset.mem_insert_self ..))⟩

variable [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [Arith.Coherent R]
variable (P : ι → ι → LProfile G) (A : ι → LProfile G)

section
variable (r d : t.Seat x) (F : LProfile G)

@[simp] lemma edge_blank : t.edge .blank d F = ⊤ := by cases d <;> rfl
@[simp] lemma edge_blank_right : t.edge r .blank F = ⊤ := by cases r <;> rfl
@[simp] lemma edge_self : t.edge r r F = ⊤ := by
  cases r with
  | blank => rfl
  | put hu e =>
    have h : ¬ e.Disjoint e := fun h => h () () rfl
    simp only [edge, h, ↓reduceDIte]

variable (g : x.Emb y)

lemma insert_test :
    g.insertA (fun A => A) (t.test r F) = t.test (r.map g) F := by
  cases r <;> simp [test, Ctx.Emb.insertA_trans]

lemma insert_edge :
    g.insertA (fun A => A) (t.edge r d F) = t.edge (r.map g) (d.map g) F := by
  cases r with
  | blank => simp
  | put hu e =>
    cases d with
    | blank => simp
    | put hv f =>
      simp only [Seat.map_put, edge]
      by_cases h : f.Disjoint e
      · have h' := h.trans g
        rw [dite_eq_left h, dite_eq_left h', ← Ctx.Emb.insertA_trans]
        have ht : (f.join e h).trans g = (f.trans g).join (e.trans g) h' :=
          Ctx.Emb.ext (by rintro (_|_) <;> rfl)
        rw [ht]
      · have h' : ¬ (f.trans g).Disjoint (e.trans g) :=
          fun k => h fun i j he => k i j (congrArg g he)
        rw [dite_eq_right h, dite_eq_right h', Ctx.Emb.insertA_top]

end

variable {t} {P A}

lemma insert_tests (g : x.Emb y) :
    g.insertA (fun A => A) (t.tests S p A) = t.tests S (fun i => (p i).map g) A := by
  simp only [tests, Ctx.Emb.insertA_finset_inf, insert_test]

lemma insert_sec (g : x.Emb y) :
    g.insertA (fun A => A) (t.sec S p P) = t.sec S (fun i => (p i).map g) P := by
  simp only [sec, Ctx.Emb.insertA_finset_inf, insert_edge]

variable {U : Finset κ} {f : κ → ι} {q : κ → t.Seat x}

lemma inf_reindex {α : Type*} [SemilatticeInf α] [OrderTop α]
    (hf : Set.BijOn f U S) {b : κ → α} {c : ι → α} (h : ∀ i ∈ U, b i = c (f i)) :
    U.inf b = S.inf c := by
  classical
  have : U.image f = S := Finset.coe_inj.mp ((Finset.coe_image ..).trans hf.image_eq)
  rw [← this, Finset.inf_image]
  exact Finset.inf_congr rfl h

lemma sec_reindex (hf : Set.BijOn f U S) (hq : ∀ i ∈ U, q i = p (f i))
    {Q : κ → κ → LProfile G} (hQ : ∀ i ∈ U, ∀ j ∈ U, Q i j = P (f i) (f j)) :
    t.sec U q Q = t.sec S p P := by
  unfold sec
  exact inf_reindex hf fun i hi => inf_reindex hf fun j hj => by
    rw [hq i hi, hq j hj, hQ i hi j hj]

lemma tests_reindex (hf : Set.BijOn f U S) (hq : ∀ i ∈ U, q i = p (f i))
    {B : κ → LProfile G} (hB : ∀ i ∈ U, B i = A (f i)) :
    t.tests U q B = t.tests S p A := by
  unfold tests
  exact inf_reindex hf fun i hi => by rw [hq i hi, hB i hi]

variable {p' : ι → t.Seat x}

lemma sec_congr (hp : ∀ i ∈ S, p i = p' i)
    {Q : ι → ι → LProfile G} (hP : ∀ i ∈ S, ∀ j ∈ S, P i j = Q i j) :
    t.sec S p P = t.sec S p' Q :=
  sec_reindex (Set.bijOn_id _) hp hP

lemma tests_congr (hp : ∀ i ∈ S, p i = p' i)
    {B : ι → LProfile G} (hA : ∀ i ∈ S, A i = B i) :
    t.tests S p A = t.tests S p' B :=
  tests_reindex (Set.bijOn_id _) hp hA

variable {X : x.space.Cut}

lemma le_tests : X ≤ t.tests S p A ↔ ∀ i ∈ S, X ≤ t.test (p i) (A i) :=
  Finset.le_inf_iff

lemma le_sec :
    X ≤ t.sec S p P ↔ ∀ i ∈ S, ∀ j ∈ S, X ≤ t.edge (p i) (p j) (P i j) := by
  simp only [sec, Finset.le_inf_iff]

lemma tests_le {i} (hi : i ∈ S) : t.tests S p A ≤ t.test (p i) (A i) :=
  le_tests.mp le_rfl i hi

lemma sec_le {i j} (hi : i ∈ S) (hj : j ∈ S) :
    t.sec S p P ≤ t.edge (p i) (p j) (P i j) :=
  le_sec.mp le_rfl i hi j hj

omit [Arith.Coherent R] in
lemma rk_insert_iso (X : x.space.Cut) (e : x.Iso y) :
    rk (e.emb.insertA (fun A => A) X) = rk X := by
  rw [Ctx.Emb.insertA_iso, Sb.rk_eq, Sb.rk_eq, Length.sb_push_monic _ (IsoA.hom_monic _)]

lemma Whole.rank_eq (hp : t.Whole S p w) (P : ι → ι → LProfile G) :
    t.rank S w P = rk (t.sec S p P) / t.k.mult ^ S.card := by
  unfold rank
  split
  next h =>
    obtain ⟨y,r,hr,hr'⟩ := h.choose_spec
    obtain ⟨e,he⟩ := hr.iso hp
    rw [← hr', ← rk_insert_iso (t.sec S r P) e, insert_sec, sec_congr he (fun _ _ _ _ => rfl)]
  next h => exact (h ⟨_,x,p,hp,rfl⟩).elim

lemma rank_zero (h : ¬ ∀ i ∈ S, 0 ≤ w i) : t.rank S w P = 0 := by
  unfold rank
  rw [dite_eq_right]
  rintro ⟨_,_,_,hp,_⟩
  exact h hp.nonneg

lemma card_reindex (hf : Set.BijOn f U S) : U.card = S.card :=
  Finset.card_bij (fun i _ => f i) (fun _ hi => hf.1 hi)
    (fun _ hi _ hj => hf.2.1 hi hj) (by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := hf.2.2 hi
      exact ⟨k,hk,rfl⟩)

lemma rank_reindex (hf : Set.BijOn f U S)
    {v : κ → ℝ} (hv : ∀ i ∈ U, v i = w (f i))
    {Q : κ → κ → LProfile G} (hQ : ∀ i ∈ U, ∀ j ∈ U, Q i j = P (f i) (f j)) :
    t.rank U v Q = t.rank S w P := by
  by_cases hw : ∀ i ∈ S, 0 ≤ w i
  · obtain ⟨x,p,hp⟩ := t.exists_whole hw
    have hq : t.Whole U (fun i => p (f i)) v := hp.reindex hf (fun _ _ => rfl) hv
    rw [hp.rank_eq, hq.rank_eq, sec_reindex hf (p := p) (fun _ _ => rfl) hQ, card_reindex hf]
  · have : ¬ ∀ i ∈ U, 0 ≤ v i := by
      refine fun h => hw fun i hi => ?_
      obtain ⟨j,hj,rfl⟩ := hf.2.2 hi
      rw [← hv j hj]
      exact h j hj
    rw [rank_zero hw, rank_zero this]

lemma rank_congr {v : ι → ℝ} (hv : ∀ i ∈ S, v i = w i)
    {Q : ι → ι → LProfile G} (hQ : ∀ i ∈ S, ∀ j ∈ S, Q i j = P i j) :
    t.rank S v Q = t.rank S w P :=
  rank_reindex (Set.bijOn_id _) hv hQ

lemma sum_reindex {α : Type*} [AddCommMonoid α]
    (hf : Set.BijOn f U S) {b : κ → α} {c : ι → α} (h : ∀ i ∈ U, b i = c (f i)) :
    ∑ i ∈ U, b i = ∑ j ∈ S, c j := by
  refine Finset.sum_bij (fun i _ => f i) (fun _ hi => hf.1 hi)
    (fun _ hi _ hj => hf.2.1 hi hj) ?_ h
  intro i hi
  obtain ⟨k,hk,rfl⟩ := hf.2.2 hi
  exact ⟨k,hk,rfl⟩

lemma cost_reindex (hf : Set.BijOn f U S)
    {Q : κ → κ → LProfile G} (hQ : ∀ i ∈ U, ∀ j ∈ U, Q i j = P (f i) (f j)) :
    ∀ i ∈ U, cost U Q i = cost S P (f i) := by
  intro i hi
  unfold cost
  exact sum_reindex hf fun j hj => by rw [hQ i hi j hj]

lemma vol_reindex (hf : Set.BijOn f U S)
    {v : κ → ℝ} (hv : ∀ i ∈ U, v i = w (f i))
    {Q : κ → κ → LProfile G} (hQ : ∀ i ∈ U, ∀ j ∈ U, Q i j = P (f i) (f j)) :
    t.vol U v Q = t.vol S w P :=
  rank_reindex hf (fun i hi => congrArg₂ _ (hv i hi) (cost_reindex hf hQ i hi)) hQ

lemma vol_congr {v : ι → ℝ} (hv : ∀ i ∈ S, v i = w i)
    {Q : ι → ι → LProfile G} (hQ : ∀ i ∈ S, ∀ j ∈ S, Q i j = P i j) :
    t.vol S v Q = t.vol S w P :=
  vol_reindex (Set.bijOn_id _) hv hQ

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape
