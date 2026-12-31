module

public import OAI.NumberTheory.Langlands.Tensor.Price.WeakPack
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-! # Endpoint fork witnesses -/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {K X A V : Type} [Field K] {p : Price X K} {s : Finset X}

public theorem fork_copy (hs : s.Nonempty) {x : Sheet X A} (hx : x.support ⊆ s)
    (f g : A → V) :
    Sheet.fork s (x.map f) (x.map g) =
      (x.map fun v (b : Bool) => bif b then g v else f v).pack (.diag s hs) := by
  induction x using Sheet.inductionOn with
  | @mk α _ a v =>
    have ha := Sheet.mk_on hx
    simp only [Sheet.map_mk, Sheet.pack_mk]
    rw [Sheet.fork_mk hs (Sheet.mk_on' ha) (Sheet.mk_on' ha)]
    let e : α ⊕ α ≃ α × Bool :=
      ⟨Sum.elim (fun i => (i,false)) (fun i => (i,true)),
        fun ib => bif ib.2 then .inr ib.1 else .inl ib.1,
        by rintro (_|_) <;> rfl, by rintro ⟨_,_|_⟩ <;> rfl⟩
    apply Sheet.reindex e
    · rintro z (_|_) (_|_) <;> simp [e]
      all_goals exact fun h => ha h _ _
    · rintro (_|_) <;> exact add_zero _
    · rintro (_|_) <;> rfl

namespace Law

variable [AddCommGroup V] [Module K V]
variable [SheetAPI] {τ} (hp : p.Law τ)
include hp
variable {x y : Sheet X V}

public theorem weak_fork_zero (hs : s.Nonempty) (hx : x.support ⊆ s)
    (hy : y.support ⊆ s) (dy : ∀ v ∈ y.values, v = 0) :
    p.Weak s x (.fork s x y) 0 ∧ p.Weak s (.fork s x y) x 0 := by
  induction x using Sheet.inductionOn
  induction y using Sheet.inductionOn
  rw [Sheet.values_mk] at dy
  rw [Sheet.fork_mk hs hx hy]
  refine hp.weak_pad (SFormat.on_sum ..) Sum.inl ?_ (fun _ => rfl)
  constructor
  · simp
  · exact fun _ => rfl
  · rintro (i|j) h
    · exact (h ⟨i,rfl⟩).elim
    · exact dy _ ⟨j,rfl⟩

variable (hz : τ.side = 0)
include hz

public theorem weak_fork (hs : s.Nonempty) (hx : x.support ⊆ s) (hy : y.support ⊆ s) :
    p.Weak s x (.fork s x y) 0 := by
  have ky : (y.map fun _ => (0 : V)).support ⊆ s := by simpa
  apply (hp.weak_fork_zero hs hx ky (by simp)).1.left
  rw [Sheet.fork_comm hs hx ky, Sheet.fork_comm hs hx hy]
  exact (hp.weak_kill hz hs hy).fork hs hx

public theorem weak_fork_add (hs : s.Nonempty) {w : Sheet X A} (hw : w.support ⊆ s)
    (f g : A → V) :
    p.Weak s (w.map fun v => f v + g v) (.fork s (w.map f) (w.map g)) 0 := by
  have ht := hs.choose_spec
  rw [fork_copy hs hw]
  apply Weak.right _ (hp.weak_diag hz hs (fun _ => id) ht (by simpa)).1
  simpa [Sheet.map_map,add_comm] using
    hp.weak_collapse hz ht (x := w.map fun v (b : Bool) => bif b then g v else f v) (by simpa)

public theorem weak_fork_copy (hs : s.Nonempty) (hx : x.support ⊆ s) :
    p.Weak s (.fork s x x) x (p.width τ s * Real.log 2) := by
  obtain ⟨_,ht⟩ := hs
  have hs : s.Nonempty := ⟨_,ht⟩
  have e := fork_copy hs hx id id
  simp at e
  rw [e]
  have h := (hp.weak_diag hz hs (fun _ => id) ht
    (x := x.map fun v (_ : Bool) => v) (by simpa)).2
  norm_num [Nat.card_eq_fintype_card] at h
  apply h.right
  simpa using hp.weak_broadcast hz ht hx (fun _ : Bool => 1) (by simp [Tariff.abs_eq_abv])

private def frame (t : Finset X) (x y : Sheet X V) : Sheet X (Bool → V) :=
  .fork t (x.map fun v b => bif b then 0 else v) (y.map fun v b => bif b then v else 0)

omit hz in
private theorem weak_repack {t u tag : Finset X} [DecidableEq X]
    (ht : t.Nonempty) (hg : tag.Nonempty) (eu : u = t ∪ tag) (hu : u ⊆ s)
    (hx : x.support ⊆ t) (hy : y.support ⊆ t) :
    p.Weak s (.fork u x y) ((frame t x y).pack (.diag tag hg)) 0 ∧
    p.Weak s ((frame t x y).pack (.diag tag hg)) (.fork u x y) 0 := by
  subst u
  induction x using Sheet.inductionOn
  induction y using Sheet.inductionOn
  rw [Sheet.fork_mk (ht.mono Finset.subset_union_left)
    (hx.trans Finset.subset_union_left) (hy.trans Finset.subset_union_left)]
  rw [frame, Sheet.map_mk, Sheet.map_mk, Sheet.fork_mk ht
    (Sheet.mk_on' (Sheet.mk_on hx)) (Sheet.mk_on' (Sheet.mk_on hy)), Sheet.pack_mk]
  refine hp.weak_pad ?_ (fun i => (i,Sum.elim (fun _ => false) (fun _ => true) i)) ?_ ?_
  · exact ((SFormat.on_sum ..).mono (Finset.subset_union_left.trans hu)).prod
      ((Format.on_diag hg).mono (Finset.subset_union_right.trans hu))
  · constructor
    · rintro _ (_|_) (_|_) <;> simp
    · rintro (_|_) <;> rfl
    · rintro ⟨_|_,_|_⟩ h
      · exact (h ⟨_,rfl⟩).elim
      · rfl
      · rfl
      · exact (h ⟨_,rfl⟩).elim
  · rintro (_|_) <;> exact (add_zero _).symm

public theorem weak_retag {t : Finset X} (ht : t.Nonempty) (h : t ⊆ s)
    (hx : x.support ⊆ t) (hy : y.support ⊆ t) :
    p.Weak s (.fork t x y) (.fork s x y) 0 ∧
    p.Weak s (.fork s x y) (.fork t x y) (p.width τ s * Real.log 2) := by
  classical
  let z := ht.choose
  have hh : z ∈ t := ht.choose_spec
  have H : (frame t x y).support ⊆ s := by
    unfold frame
    exact (Sheet.support_fork ht (by simpa) (by simpa)).trans h
  obtain ⟨a,b⟩ := hp.weak_repack ht (Finset.singleton_nonempty z)
    (by simp [hh]) h hx hy
  obtain ⟨c,d⟩ := hp.weak_repack ht (ht.mono h)
    (Finset.union_eq_right.mpr h).symm (Finset.Subset.refl _) hx hy
  obtain ⟨e,f⟩ := hp.weak_diag hz (ht.mono h) (fun _ => id) (h hh) H
  norm_num [Nat.card_eq_fintype_card] at f
  exact ⟨a.left (e.left d), c.left (f.right b)⟩

end Law
end OAI.NumberTheory.Langlands.Tensor.Price
