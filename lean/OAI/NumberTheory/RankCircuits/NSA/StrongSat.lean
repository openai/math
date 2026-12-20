module
public import OAI.NumberTheory.RankCircuits.NSA.ShelfQueue
public import OAI.NumberTheory.RankCircuits.NSA.Saturation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Filter

/-- Root of horizon. -/
def tinyHorizon : ℕˢ := ★[i := idx](rootCount i)

theorem le_tinyHorizon (n : ℕˢ) (h : ★[i := idx, H := horizonN](n^(i+1) ≤ H)) :
    n ≤ tinyHorizon := by
  unfold horizonN at h
  unfold tinyHorizon
  standardize with h; exact le_rootCount h

theorem tinyHorizon_le : tinyHorizon ≤ horizonN := by
  unfold horizonN tinyHorizon
  standardize
  exact le_trans (Nat.le_self_pow (by omega : _ + 1 ≠ (0 : ℕ)) _) (root_pow _)

private theorem repr_root : Rep .first tinyHorizon (fun s => rootCount s.idx) := by
  have r := repr_idx
  unfold tinyHorizon; transfer_rep

private theorem sat_nat (P : Requests → Hy (Set ℕ)) (h : ∀ a : Finset Requests,
    ∃ x : ℕˢ, x < tinyHorizon ∧ ∀ k ∈ a, ★[p := P k](x ∈ p)) :
    ∃ x : ℕˢ, x < tinyHorizon ∧ ∀ k, ★[p := P k](x ∈ p) := by
  classical
  choose J A rep using fun k => exists_rep_hy (P k)
  let cond (w : World) k := A k (trim (J k) w)
  obtain ⟨i,hi⟩ := source.after fun k => (J k).coord
  have cond_eq (s) (x y : Outer) (e : ∀ j < i, x j = y j) :
      cond ⟨s,x⟩ = cond ⟨s,y⟩ :=
    funext fun k => congrArg _ (trim_congr (J k) _ _ _ fun j hj => e j (hj.trans_lt (hi k)))
  let Sat (n : ℕ) (C : Requests → Set ℕ) (a : Finset Requests) (v : ℕ) :=
    v < rootCount n ∧ ∀ k ∈ a, v ∈ C k
  let pick (n C a) : ℕ := if e : ∃ v, Sat n C a v then e.choose else 0
  let z (w : World) := pick w.idx (cond w) (w.outer i)
  have sz (w) : z w < rootCount w.idx := by
    unfold z pick
    split
    · rename_i e; exact e.choose_spec.1
    · exact rootCount_pos _
  let j : Stage :=
    ⟨.first,z,i,fun _ => 1,fun w => by simpa using sz w, fun s x y e => by
      change pick s.idx _ (x i) = pick s.idx _ (y i)
      rw [cond_eq s x y (fun _ h => e _ h.le), e i le_rfl]⟩
  refine ⟨germ j Sample.z, ?_, fun k => ?_⟩
  · have := (test₂ (rep_germ j Sample.z) repr_root (· < ·)).mpr (.of_forall sz)
    standardize with this; exact this
  · have win : ∀ᶠ w in full, ∃ v, Sat w.idx (cond w) (w.outer i) v := by
      refine source.fresh i (fun a x => ∀ᶠ s in Plane.full, ∃ v, Sat s.idx (cond ⟨s,x⟩) a v)
        ?_ ∅ ?_
      · intro a x y e
        simp only [fun s => cond_eq s x y e]
      intro a _
      change ∀ᶠ w in full, ∃ v, Sat w.idx (cond w) a v
      obtain ⟨x,l,u⟩ := h a
      obtain ⟨jx,b,r⟩ := exists_rep_hy x
      have conc : ∀ᶠ w in full, ∀ k' ∈ a, b (trim jx w) ∈ cond w k' := by
        refine (eventually_all_finite a.finite_toSet).mpr fun k' g => ?_
        apply (test₂ r (rep k') (· ∈ ·)).mp
        have z' := u k' g
        standardize with z'; exact z'
      filter_upwards [(test₂ r repr_root (· < ·)).mp (by standardize with l; exact l), conc]
      exact fun w h g => ⟨_,h,g⟩
    have sees : ∀ᶠ w in full, k ∈ w.outer i :=
      source.fresh i (fun a _ => ∀ᶠ _ in Plane.full, k ∈ a) (fun _ _ _ _ => .rfl)
        {k} (fun _ g => .of_forall fun _ => .of_forall fun _ => g (Finset.mem_singleton_self _))
    have := (test₂ (rep_germ j Sample.z) (rep k) (· ∈ ·)).mpr (by
      filter_upwards [win,sees] with w e g
      change z w ∈ cond w k
      simp only [z,pick,dite_eq_left e]; exact e.choose_spec.2 k g)
    standardize with this; exact this

@[internal] private def memSet (p : Hy (Set ℕ)) (x : ℕˢ) : Prop := ★(x ∈ p)

/-- Saturation at continuum-many internal predicates on small domains.
Use a coordinate later than those used in the predicates for choosing
a finite list of indices; take a joint solution on that list
(see `sat_nat`). This doesn't assume a small continuum or CH. -/
theorem strong_sat {I : Obj} (hf : HFinite I) (hc : hcard I ≤ tinyHorizon)
    (P : (ℕ → ℕ) → IPred I) (h : ∀ a : Finset (ℕ → ℕ), ∃ i, ∀ k ∈ a, i ∈ P k) :
    ∃ i, ∀ k, i ∈ P k := by
  obtain ⟨i₀,-⟩ := h ∅
  obtain ⟨f,hf⟩ : ∃ f : fixed ℕ ⟶ᵢ I, ∀ i, ∃ n < tinyHorizon, f n = i := by
    revert i₀
    standardize with hf hc
    intro i
    let := Fintype.ofFinite I
    rw [Nat.card_eq_fintype_card] at hc
    let e := (Fintype.equivFin I).symm
    exact ⟨fun n => if h : n < _ then e ⟨n,h⟩ else i,
      fun j => ⟨_,(e.symm j).isLt.trans_le hc, by simp⟩⟩
  let Q k : Hy (Set ℕ) := ★[p := P k]({n | p (f n)})
  have e k x : memSet (Q k) x ↔ f x ∈ P k := by
    unfold Q; standardize; rfl
  obtain ⟨n,_,hn⟩ := sat_nat Q (fun a => by
    obtain ⟨i,hi⟩ := h a
    obtain ⟨n,l,rfl⟩ := hf i
    exact ⟨n,l,fun k g => (e _ _).mpr (hi k g)⟩)
  exact ⟨_,fun k => (e _ _).mp (hn k)⟩

theorem testable_of_tiny {I : Obj} (hf : HFinite I) (hc : hcard I ≤ tinyHorizon) : Testable I := by
  refine ⟨hf,1,?_⟩
  have h := hc.trans tinyHorizon_le
  standardize with h; simpa

abbrev ShelfGrid := HFin horizonN ×ᵢ HFin horizonN

theorem shelf_cover : ∃ f : (ℕ → ℕ) → ShelfGrid ⟶ᵢ fixed Letter, ∀ x, ∃ k i, f k i = x := by
  suffices aux : ∀ k : Plane.Stage, ∃ f : ShelfGrid ⟶ᵢ fixed Letter,
      ∀ x : Hy Letter, ★[l := queue k](x ∈ l.flatten) → ∃ i, f i = x by
    choose f h using aux
    exact ⟨f, fun x => let ⟨k,g⟩ := queue_hits x; ⟨k,h k x g⟩⟩
  intro k
  have g : capacity ≤ idx := by
    have h := capacity_small id
    standardize with h; exact h
  have c : capacity ≤ horizonN := g.trans (by unfold horizonN; standardize; exact le_max_left ..)
  have h := queue_short k
  have b := queue_bound k
  generalize queue k = q at *
  standardize with h b c
  let default : Letter := ⟨0,(0 : ℕ)⟩
  refine ⟨fun p => (((q[p.1.val]?).getD [])[p.2.val]?).getD default, fun x hx => ?_⟩
  obtain ⟨m,hm,hx⟩ := List.mem_flatten.mp hx
  obtain ⟨i,hi,ri⟩ := List.getElem_of_mem hm
  obtain ⟨j,hj,rj⟩ := List.getElem_of_mem hx
  exact ⟨⟨⟨i,hi.trans_le (h.trans c)⟩,⟨j,hj.trans_le (b m hm)⟩⟩,
    by simp [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,ri,rj]⟩

universe u v

private theorem partial_choose {I : Obj.{u}} [Testable I] {J : Obj.{v}} [Testable J]
    (x : J) (p : I → J → Prop) (hp : Legal p) :
    ∃ f : I ⟶ᵢ J, ∀ i j, p i j → p i (f i) := by
  let L i := ppred (p i)
  have : Legal L := by unfold L; legal
  obtain ⟨F,e⟩ := this.internal
  have e' i j : p i j ↔ j ∈ F i := by
    rw [← congrFun e i]
    exact (mem_ppred (by legal) j).symm
  simp only [e']
  revert x
  standardize
  classical
  intro x
  exact ⟨fun i => if h : ∃ j, F i j then h.choose else x, fun i j g => by
    dsimp; rw [dite_eq_left (show ∃ j, F i j from ⟨j,g⟩)]
    exact Exists.choose_spec _⟩

/-- The target type is not too big: internally it injects into a fixed Letter space. -/
def LetterSized (J : Obj) := ★(Nonempty (J ↪ Letter))

theorem letterSized_of_finite {J : Obj} (h : HFinite J) : LetterSized J := by
  unfold LetterSized
  standardize with h
  let := Fintype.ofFinite J
  let e := Fintype.equivFin J
  refine ⟨fun j => ⟨0,(e j).val⟩, fun j k g => e.injective (Fin.ext ?_)⟩
  exact eq_of_heq (Sigma.mk.inj g).2

/-- Selection principle using strong saturation and queue coverage together. -/
theorem squeeze {I : Obj.{u}} (hf : HFinite I) (hc : hcard I ≤ tinyHorizon)
    {J : Obj.{v}} (hj : LetterSized J) (p : I → J → Prop)
    (hp : Legal p) (h : ∀ i, ∃ j, p i j) :
    ∃ f : I ⟶ᵢ J, ∀ i, p i (f i) := by
  classical
  cases isEmpty_or_nonempty I
  · rename_i he
    have hn : ¬Nonempty I := not_nonempty_iff.mpr he
    obtain ⟨f⟩ : Nonempty (I ⟶ᵢ J) := by standardize with hn; exact ⟨fun i => (hn ⟨i⟩).elim⟩
    exact ⟨f,isEmptyElim⟩
  obtain ⟨x,-⟩ := h Classical.ofNonempty
  obtain ⟨r,surj⟩ : ∃ r : fixed Letter ⟶ᵢ J, ∀ y, ∃ x, r x = y := by
    unfold LetterSized at hj
    revert x
    standardize with hj
    exact fun x => let ⟨e⟩ := hj; letI : Nonempty J := ⟨x⟩
                   ⟨_,(Function.leftInverse_invFun e.injective).surjective⟩
  have := testable_of_tiny hf hc
  obtain ⟨book,cov⟩ := shelf_cover
  obtain ⟨base⟩ : Nonempty ShelfGrid := by
    have g := horizonN_gt 0
    standardize with g
    exact ⟨⟨0,g⟩,⟨0,g⟩⟩
  have tryOne k : ∃ f : I ⟶ᵢ J, ∀ i j, p i (r (book k j)) → p i (f i) := by
    obtain ⟨f,g⟩ := partial_choose base (fun i j => p i (r (book k j))) (by legal)
    obtain ⟨b,e⟩ := (show Legal (fun i => r (book k (f i))) by legal).internal
    exact ⟨b,fun i j h => (congrFun e i) ▸ g i j h⟩
  choose get G using tryOne
  have more (a : Finset (ℕ → ℕ)) :
      ∃ f : I ⟶ᵢ J, ∀ i k, k ∈ a → p i (get k i) → p i (f i) := by
    induction a using Finset.induction_on with
    | empty => exact ⟨get id, by simp⟩
    | insert k _ _ ih =>
      obtain ⟨f,g⟩ := ih
      obtain ⟨b,e⟩ := (show Legal (fun i => if p i (get k i) then get k i else f i) by legal).internal
      refine ⟨b,fun i z m a => ?_⟩
      rw [← congrFun e i]
      split
      · assumption
      · rcases Finset.mem_insert.mp m with rfl|q
        · contradiction
        exact g _ _ q a
  by_contra! fail
  let P k := ppred fun i => ¬ p i (get k i)
  have e k i : i ∈ P k ↔ ¬ p i (get k i) := mem_ppred (by legal) i
  obtain ⟨i,g⟩ := strong_sat hf hc P (fun a => by
    obtain ⟨f,w⟩ := more a
    obtain ⟨i,no⟩ := fail f
    exact ⟨i, fun k m => (e k i).mpr (no ∘ w i k m)⟩)
  obtain ⟨j,hj⟩ := h i
  obtain ⟨x,rfl⟩ := surj j
  obtain ⟨k,y,rfl⟩ := cov x
  exact (e k i).mp (g k) (G k i y hj)

/-- Each standard datum in one short book (for briefs). -/
theorem standard_book {α : Type u} [Nonempty α] (e : α ↪ Letter) :
    ∃ l : Hy (List α), ★[c := capacity](l.length ≤ c) ∧
      ∀ x : α, ★(x ∈ l) := by
  let decode (b : Scroll) :=
    Function.invFun e (b.head?.getD (e Classical.ofNonempty))
  let j := Stage.bare Plane.Stage.first.next
  let l (s : Sample) := s.head.tape.flatten.map decode
  refine ⟨germ j l, ?_, ?_⟩
  · have := (test₂ (rep_germ j l) repr_capacity (fun l c => l.length ≤ c)).mpr
      (by
        filter_upwards [plane Plane.short] with w h
        simp only [l,List.length_map]
        exact (Plane.trim_prefix _ w.head).length_le.trans h)
    standardize with this; exact this
  intro x
  have := (test₂ (rep_germ j l) repr_capacity (fun l _ => x ∈ l)).mpr
    (by
      filter_upwards [plane (Plane.capture .first (fun _ => [e x]))] with w g
      exact List.mem_map.mpr ⟨_,g,Function.leftInverse_invFun e.injective x⟩)
  standardize with this; exact this

end OAI.NumberTheory.RankCircuits.NSA
