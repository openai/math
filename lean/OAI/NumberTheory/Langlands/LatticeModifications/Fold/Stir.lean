module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fold.Reach
import Mathlib.Data.List.Perm.Basic

@[expose] public section
noncomputable section

/-! # Segregating the two blocks by exchange and rotation

If one color class has limiting tag p and a balanced cyclic cut, and the
other can be recut and sorted to the absolute order using distinct-tag
exchanges and rotations, the two operations are compatible.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fold

variable {Leg : Type} (J : Leg → Bool) (f g : Fold Leg)

/-- Concatenate the active part of `f` and the passive part of `g`. -/
def meld : Fold Leg where
  turn i := if J i then f.turn i else g.turn i
  order := f.order.filter J ++ g.order.filter (fun i => !(J i))
  nodup := by
    rw [List.nodup_append']
    refine ⟨f.nodup.filter _,g.nodup.filter _,fun i h k => ?_⟩
    simp [(List.mem_filter.mp h).2] at k
  mem i := by simp [f.mem,g.mem]

namespace Reach

variable {J f g}

/-- Single exchange. -/
lemma swap {l r : List Leg} {i j : Leg} (h : f.order = l ++ i :: j :: r)
    (hne : limiting J f i ≠ limiting J f j) :
    ∃ g, Reach J f g ∧ g.turn = f.turn ∧ g.order = l ++ j :: i :: r := by
  have hp : f.order.Perm (l ++ j :: i :: r) := h ▸ (List.Perm.swap j i r).append_left l
  exact ⟨⟨_,_,hp.nodup f.nodup,fun i => hp.mem_iff.mp (f.mem i)⟩,
    pass ⟨rfl,l,i,j,r,h,rfl,hne⟩,rfl,rfl⟩

lemma slide {l s r : List Leg} {i : Leg} (h : f.order = l ++ i :: (s ++ r))
    (hne : ∀ j ∈ s, J i ≠ J j) :
    ∃ g, Reach J f g ∧ g.turn = f.turn ∧ g.order = l ++ s ++ i :: r := by
  induction s generalizing l f with
  | nil => exact ⟨_,refl _ _,rfl, by simpa using h⟩
  | cons j s ih =>
    obtain ⟨g,hg,e,w⟩ := swap (J:=J) (r:=s++r) h (by
      have := hne j List.mem_cons_self
      cases a : J i <;> cases b : J j <;> simp_all [limiting])
    obtain ⟨_,h',e',w'⟩ := ih (f:=g) (l:=l++[j]) (by simp [w])
      (fun _ hj => hne _ (List.mem_cons_of_mem _ hj))
    exact ⟨_,hg.trans h',e'.trans e, by simpa using w'⟩

lemma segregate {l r : List Leg} (h : f.order = l ++ r) :
    ∃ g, Reach J f g ∧ g.turn = f.turn ∧
      g.order = l ++ (r.filter J ++ r.filter (fun i => !(J i))) := by
  induction r generalizing l with
  | nil => exact ⟨_,refl _ _,rfl,h⟩
  | cons i r ih =>
    obtain ⟨g,hg,e,w⟩ := ih (l:=l++[i]) (by simp [h])
    simp only [List.append_assoc,List.cons_append,List.nil_append] at w
    cases a : J i
    · obtain ⟨_,h',e',w'⟩ := slide w (J:=J) (fun _ hj => by rw [a,(List.mem_filter.mp hj).2];decide)
      exact ⟨_,hg.trans h',e'.trans e, by simp [w',a]⟩
    · exact ⟨_,hg,e,by simp [w,a]⟩

theorem sort (J : Leg → Bool) (f : Fold Leg) : Reach J f (meld J f f) := by
  obtain ⟨g,hg,e,w⟩ := segregate (J:=J) (f:=f) (l:=[]) (r:=f.order) rfl
  have : g = meld J f f := Fold.ext
      (by funext i; simp [meld,e]) w
  exact this ▸ hg

theorem shuffle
    (h : f.turn = g.turn) (hp : f.order.filter J = g.order.filter J)
    (hn : f.order.filter (fun i => !(J i)) = g.order.filter (fun i => !(J i))) :
    Reach J f g := by
  have e : meld J f f = meld J g g := by
    apply Fold.ext <;> simp [meld,h,hp,hn]
  exact (sort J f).trans (e.symm ▸ (sort J g).symm)

lemma pull {l : List Leg} {i} (h : f.order = l ++ [i]) :
    ∃ g, Reach J f g ∧ g.order = i :: l ∧ g.turn i = f.turn i + 1 ∧
      ∀ j, j ≠ i → g.turn j = f.turn j := by
  classical
  have hp : f.order.Perm (i :: l) := by rw [h]; exact List.perm_append_comm
  let g : Fold Leg := ⟨fun j => if j = i then f.turn i + 1 else f.turn j,_,
    hp.nodup f.nodup,fun j => hp.mem_iff.mp (f.mem j)⟩
  have e : g.turn i = f.turn i + 1 := ite_eq_left rfl
  exact ⟨g,rotate ⟨l,i,h,rfl,e,fun _ hi => ite_eq_right hi⟩,rfl,e,fun _ hi => ite_eq_right hi⟩

lemma meld_turn {f' : Fold Leg}
    (h : f.Rotate f') : Reach J (meld J g f) (meld J g f') := by
  obtain ⟨l,i,w,w',e,e'⟩ := h
  let out j := !(J j)
  have hne j (h : j ≠ i) : (meld J g f).turn j = (meld J g f').turn j := by simp [meld,e' j h]
  cases hi : J i
  · have q : (meld J g f).order = (g.order.filter J ++ l.filter out) ++ [i] := by
      simp [meld,w,out,hi]
    obtain ⟨k,hk,a,b,c⟩ := pull (J:=J) q
    obtain ⟨z,hz,d,r⟩ := slide (J:=J) (l:=[]) a (fun _ hj => by simp [hi,(List.mem_filter.mp hj).2])
    have eq : z = meld J g f' := by
      apply Fold.ext
      · rw [d]; funext j
        by_cases h : j = i
        · rw [h,b];simp [meld,hi,e]
        · exact (c j h).trans (hne j h)
      · simp [r,meld,w',hi,out]
    exact eq ▸ hk.trans hz
  · have eq : meld J g f = meld J g f' := by
      apply Fold.ext
      · funext j; by_cases h : j = i
        · simp [meld,h,hi]
        · exact hne j h
      · simp [meld,w,w',hi]
    rw [eq]; exact refl _ _

lemma meld_pass {f' : Fold Leg} (h : Pass (fun _ => false) f f') :
    Reach J (meld J g f) (meld J g f') := by
  obtain ⟨e,l,i,j,r,w,w',ne⟩ := h
  have et : (meld J g f).turn = (meld J g f').turn := by simp [meld,e]
  let out k := !(J k)
  by_cases hi : J i = false ∧ J j = false
  · exact pass ⟨et,g.order.filter J ++ l.filter out,i,j,r.filter out,
      by simp [meld,w,hi,out],by simp [meld,w',hi,out],by simpa [limiting,meld,hi] using ne⟩
  · have eq : meld J g f = meld J g f' := by
      apply Fold.ext et
      cases ai : J i <;> cases aj : J j <;> simp [meld,w,w',ai,aj] at hi ⊢
    rw [eq]; exact refl _ _

theorem project {f' : Fold Leg} (h : Reach (fun _ => false) f f') :
    Reach J (meld J g f) (meld J g f') := by
  induction h with
  | refl => exact refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i k => exact i.trans k
  | rel _ _ r => exact r.elim meld_turn meld_pass

theorem addTurns (h : Reach J f g) (k : Leg → ℤ) (hk : ∀ i, J i = false → k i = 0) :
    Reach J (f.addTurns k) (g.addTurns k) := by
  have keep (f : Fold Leg) i : limiting J (f.addTurns k) i = limiting J f i := by
    unfold limiting
    cases a : J i
    · simp [Fold.addTurns,hk i a]
    · rfl
  induction h with
  | refl => exact refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j
  | rel _ _ r =>
    rcases r with ⟨l,i,w,w',e,e'⟩ | ⟨e,l,i,j,r,w,w',ne⟩
    · exact rotate ⟨l,i,w,w',by simp [Fold.addTurns,e,add_right_comm],
        fun j h => by simp [Fold.addTurns,e' j h]⟩
    · exact pass ⟨by simp [Fold.addTurns,e],l,i,j,r,w,w',by rw [keep,keep];exact ne⟩

open Classical in
theorem rotate_head {l r : List Leg} (h : f.order = l ++ r) :
    ∃ g, Reach J f g ∧ g.order = r ++ l ∧
      ∀ i, g.turn i = if i ∈ l then f.turn i - 1 else f.turn i := by
  induction l generalizing r f with
  | nil => exact ⟨_,refl _ _,by simp [h],by simp⟩
  | cons i l ih =>
    have hp : f.order.Perm ((l ++ r) ++ [i]) := by
      rw [h]; change ([i] ++ (l ++ r)).Perm _;exact List.perm_append_comm
    let k : Fold Leg := ⟨fun j => if j = i then f.turn j - 1 else f.turn j,_,
      hp.nodup f.nodup, fun j => hp.mem_iff.mp (f.mem j)⟩
    have hk : Reach J k f := rotate ⟨l++r,i,rfl,h,by simp [k],fun _ hj => by simp [k,hj]⟩
    obtain ⟨g,hg,e,t⟩ := ih (f:=k) (show k.order = l ++ (r ++ [i]) from List.append_assoc ..)
    refine ⟨_,hk.symm.trans hg,by simp [e],fun j => ?_⟩
    rw [t]
    by_cases hj : j = i
    · have hi : i ∉ l := by
        have := f.nodup
        rw [h,List.cons_append,List.nodup_cons] at this
        exact fun hi => this.1 (List.mem_append_left _ hi)
      simp [k,hj,hi]
    · simp [k,hj]

open Classical in
/-- Final segregated order after a balanced recut on the front block. -/
theorem via_meld {l r : List Leg} (h : Reach J f (meld J f g))
    (e : f.order.filter J = l ++ r) :
    ∃ z, Reach J f z ∧
      z.order = (r ++ l) ++ g.order.filter (fun i => !(J i)) ∧
      (∀ i ∈ r, z.turn i = f.turn i) ∧
      (∀ i ∈ l, z.turn i = f.turn i - 1) ∧
      (∀ i, J i = false → z.turn i = g.turn i) := by
  let s := g.order.filter (fun i => !(J i))
  have w : (meld J f g).order = l ++ (r ++ s) := by simp [meld,e,s]
  have hl : ∀ i ∈ l, J i = true := fun i hi =>
    (List.mem_filter.mp (e.symm ▸ List.mem_append_left _ hi)).2
  have hr : ∀ i ∈ r, J i = true := fun i hi =>
    (List.mem_filter.mp (e.symm ▸ List.mem_append_right _ hi)).2
  have hs : ∀ i ∈ s, J i = false := by simp [s,g.mem]
  have hd : List.Disjoint l r := List.disjoint_of_nodup_append
    (e ▸ f.nodup.filter J)
  obtain ⟨k,hk,ek,tk⟩ := rotate_head (J:=J) w
  let z := meld J k k
  have et : z.turn = k.turn := by ext; simp [z,meld]
  have ez : z.order = (r ++ l) ++ s := by
    change (_ ++ _) = _
    rw [ek]
    simp only [List.filter_append,List.filter_eq_self.mpr hl,List.filter_eq_self.mpr hr]
    rw [List.filter_eq_nil_iff.mpr (by simpa using hs),
        List.filter_eq_nil_iff.mpr (by simpa using hr),
        List.filter_eq_self.mpr (by simpa using hs),
        List.filter_eq_nil_iff.mpr (by simpa using hl)]
    simp
  refine ⟨z,h.trans (hk.trans (sort _ _)),ez,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · have : i ∉ l := fun hi' => hd hi' hi
    simp [et,tk,this,meld,hr i hi]
  · simp [et,tk,hi,meld,hl i hi]
  · have : i ∉ l := fun hi' => Bool.false_ne_true (hi.symm.trans (hl i hi'))
    simp [et,tk,this,meld,hi]

end Reach
end OAI.NumberTheory.Langlands.LatticeModifications.Fold
