/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.Marker.Score

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

namespace Sync

/-- Starting sparsity and precision scale. -/
@[trop_unfold] abbrev outer := Q 490

/-- Intermediate sparsity and precision scale. -/
@[trop_unfold] abbrev inner := Q 483

abbrev Heap := HFin horizonN

structure Regular (k : ℕˢ) (f : ScoreVec → ℝˢ) : Prop where
  approx : ∀ t : Heap ⟶ᵢ ScoreVec, ∃ g : Heap ⟶ᵢ ℝˢ,
    ∀ i, ScoreOK k outer (t i) → g i =ₐ[outer] f (t i)
  zero : f 0 =ₐ[outer] 0
  perm : ∀ r : HPerm Marker, (∀ i, i ∉ pool k → r i = i) →
    ∀ x, ScoreOK k outer x → f (reshuffle r x) =ₐ[outer] f x
  size : ∀ x, ScoreOK k outer x → (f x)^2 ≼ₐ[Q 466] 1 + voice x

/-- Combine disjoint scores. -/
def Push (k : ℕˢ) (a : ℝˢ) (f : ScoreVec → ℝˢ) : Prop :=
  ∀ x y, ScoreOK k a x → ScoreOK k a y → Apart x y → voice x + voice y ≤ a →
    f x + f y ≤ₐ[a] max (f (x+y)) (f (x-y))

variable {k : ℕˢ} {a : ℝˢ} {f : ScoreVec → ℝˢ}


private def heap {V : Type} (v : V) (l r : V → V) : ℕ → V
  | 0 => v
  | i+1 => (if i%2 = 0 then l else r) (heap v l r (i/2))

private theorem tree {V : Type} (v : V) (P : V → Prop) (R : V → V → V → Prop)
    (N : ℕ) (p : 0 < N) (h : ∀ x, P x → ∃ a b, R x a b) :
    ∃ t : Fin N → V, (∃ i, (i.val : ℝ) = 0 ∧ t i = v) ∧
      ∀ i, P (t i) → 2*(i.val : ℝ)+2 < N →
        ∃ j k, ((j.val : ℝ) ≤ 2*i.val+2 ∧ (k.val : ℝ) ≤ 2*i.val+2) ∧
          R (t i) (t j) (t k) := by
  classical
  let : Nonempty V := ⟨v⟩
  choose! l r H using h
  refine ⟨fun i => heap v l r i.val, ⟨⟨0,p⟩,by simp,by simp [heap]⟩, ?_⟩
  rintro ⟨i,_⟩ x b
  have b' : 2*i+2 < N := by exact_mod_cast b
  refine ⟨⟨2*i+1,by omega⟩,⟨2*i+1+1,b'⟩,⟨?_,?_⟩, ?_⟩
  · dsimp; push_cast; linarith
  · dsimp; push_cast; linarith
  dsimp
  rw [heap.eq_2 _ _ _ (2*i), heap.eq_2 _ _ _ (2*i+1), ite_eq_left (by omega), ite_eq_right (by omega),
    show 2*i/2 = i from by omega, show (2*i+1)/2 = i from by omega]
  exact H _ x

@[internal] private def toll (x : ScoreVec) (i : Heap) (δ : ℝˢ) : ℝˢ :=
  δ * (voice x + hval i)

private theorem get_peak (t : Heap ⟶ᵢ ScoreVec) (g : Heap ⟶ᵢ ℝˢ) (δ : ℝˢ)
    {i : Heap} (s : ScoreOK k a (t i)) :
    ∃ i, ScoreOK k a (t i) ∧ ∀ j, ScoreOK k a (t j) →
      g j - toll (t j) j δ ≤ g i - toll (t i) i δ := by
  standardize with s
  exact aux _ _ s
where
  aux {I : Type} [Fintype I] {i : I} (P : I → Prop) (v : I → ℝ) (h : P i) :
      ∃ i, P i ∧ ∀ j, P j → v j ≤ v i :=
    Set.exists_max_image {i | P i} v (Set.toFinite _) ⟨i,h⟩

@[internal] private def ripens (k : ℕˢ) (a : ℝˢ) (x : ScoreVec) : Prop :=
  ScoreOK k a x ∧ voice x + voice x ≤ a

@[internal] private def splitRel (k : ℕˢ) (x y z : ScoreVec) : Prop :=
  ∃ r : HPerm Marker, (∀ i, i ∉ pool k → r i = i) ∧ Apart x (reshuffle r x) ∧
    y = x+reshuffle r x ∧ z = x-reshuffle r x

private theorem castTree (z : ScoreVec) (hk : RetireOK k) (cap : a ≤ outer) :
    ∃ t : Heap ⟶ᵢ ScoreVec, (∃ i, (hval i : ℝˢ) = 0 ∧ t i = z) ∧
      ∀ i, ripens k a (t i) → 2*(hval i : ℝˢ)+2 < horizonN →
        ∃ j l, ((hval j : ℝˢ) ≤ 2*hval i+2 ∧ (hval l : ℝˢ) ≤ 2*hval i+2) ∧
          splitRel k (t i) (t j) (t l) := by
  have h : ∀ x, ripens k a x → ∃ y z, splitRel k x y z := fun x g =>
    let ⟨r,o,u⟩ := exists_apart_reshuffle x hk g.1 (g.2.trans (cap.trans (by trop)))
    ⟨_,_,r,o,u,rfl,rfl⟩
  have p : 0 < (horizonN : ℝˢ) := by change 0 < horizonH; trop
  standardize with h p
  exact tree _ _ _ _ (by exact_mod_cast p) h

set_option maxHeartbeats 800000 in
/-- Spend a sparsity margin to drive upper error down to tiny. -/
theorem amplify (hk : RetireOK k) (reg : Regular k f)
    (ha : 0 ≤ a) (cap : a ≤ outer) (h : Push k a f)
    (b : ℝˢ) (hb : Q 466 ≤ b)
    (δ : ℝˢ) (δ0 : 0 ≤ δ) (small : δ ≺ₐ[b] 1) (gap : 1 ≺ₐ[δ⁻¹] a)
    (δne : δ ≠ 0) :
    ∀ z, ScoreOK k b z → f z ≤ₐ[b] 0 := by
  intro z hz
  obtain ⟨t,⟨n,tn,rfl⟩,tree⟩ := castTree z hk cap
  obtain ⟨g,good⟩ := reg.approx t
  have ba : b ≤ a := by trop
  have hz' := hz.mono ba
  obtain ⟨i,hx,m⟩ := get_peak t g δ hz'
  have mx j (hj : ScoreOK k a (t j)) :
      f (t j) - toll (t j) j δ ≤ₐ[outer] f (t i) - toll (t i) i δ := by
    trop only [m j hj,good j (hj.mono cap),good i (hx.mono cap)]
  have peak : f (t n) ≤ₐ[b] f (t i) - toll (t i) i δ := by
    have v := mx n hz'
    unfold toll at *
    trop only [v,tn,hz.1,hb,ba,cap,small]
  have room : voice (t i)+voice (t i) ≤ a ∧ 2*(hval i : ℝˢ)+2 < horizonN := by
    unfold toll at peak
    change _ ∧ _ < horizonH
    trop only [peak,reg.size _ (hx.mono cap),reg.size _ (hz'.mono cap), hz.1,
      δ0,δne,small,gap,hb,ha,cap]
  obtain ⟨j,l,⟨j',l'⟩,r,off,apart,e1,e2⟩ := tree i ⟨hx,room.1⟩ room.2
  have yy := hx.reshuffle r off
  have size : voice (t i) + voice (reshuffle r (t i)) ≤ a := by simpa using room.1
  have capx (k' : Heap) (hk' : (hval k' : ℝˢ) ≤ 2*hval i+2)
      (hu : ScoreOK k a (t k')) (le : voice (t k') ≤ voice (t i) + voice (reshuffle r (t i))) :
      f (t k') ≤ₐ[b] f (t i) + toll (t i) i δ := by
    rw [voice_reshuffle] at le
    have du : toll (t k') k' δ ≤ toll (t i) i δ + toll (t i) i δ + 2*δ := by
      unfold toll
      linarith [mul_le_mul_of_nonneg_left (add_le_add le hk') δ0]
    trop only [mx k' hu,du,hb,ba,cap,small]
  have s := h _ _ hx yy apart size
  rw [← e1, ← e2] at s
  trop only [s,reg.perm r off _ (hx.mono cap),peak,hb,ba,cap,
    capx j j' (e1.symm ▸ hx.add yy apart size) (by rw [e1]; exact voice_add ..),
    capx l l' (e2.symm ▸ hx.sub yy apart size) (by rw [e2]; exact voice_sub ..)]

/-- A pure displacement deficit a, and a cross residual f.
We only need a on a single midpoint state, even to solve a generally
asymmetric cross problem. -/
structure PairTest (k : ℕˢ) (a f : ScoreVec → ℝˢ) : Prop where
  regA : Regular k a
  regF : Regular k f
  quadA : ∀ x y, ScoreOK k outer x → ScoreOK k outer y → Apart x y →
    voice x + voice y ≤ outer →
    2*(a x + a y) ≤ₐ[outer] a (x+y) + a (x-y)
  quadF : ∀ x y, ScoreOK k outer x → ScoreOK k outer y → Apart x y →
    voice x + voice y ≤ outer →
    2*f x ≤ₐ[outer] f (x+y) + f (x-y)
  even : ∀ x, ScoreOK k outer x →
    0 ≤ₐ[outer] f x + f (-x) ∧ f x + f (-x) ≤ₐ[outer] 4 * a x

theorem pair_tiny (hk : RetireOK k) {A : ScoreVec → ℝˢ}
    (h : PairTest k A f) (z : ScoreVec) (hz : ScoreOK k scoreBudget z) :
    f z =ₐ[scoreBudget] 0 := by
  have Ap : Push k outer A := fun x y hx hy d s => by
    trop [h.quadA x y hx hy d s]
  have Asmall := amplify hk h.regA (by trop) le_rfl Ap inner (by trop)
    (Q 485)⁻¹ (by trop) (by trop) (by trop) (by trop)
  have cap : inner ≤ outer := by trop
  have Fp : Push k inner f := by
    intro x y hx hy d s
    have both := hx.sub hy d s
    have odd := (h.even _ (both.mono cap)).2
    rw [neg_sub] at odd
    have u := h.quadF x y (hx.mono cap) (hy.mono cap) d (s.trans cap)
    have v := h.quadF y x (hy.mono cap) (hx.mono cap) d.symm (by rw [add_comm]; exact s.trans cap)
    rw [add_comm y x] at v
    trop only [u,v,odd,Asmall _ both]
  have Fsmall := amplify hk h.regF (by trop) cap Fp scoreBudget (by trop)
    (Q 478)⁻¹ (by trop) (by trop) (by trop) (by trop)
  trop only [Fsmall z hz,Fsmall (-z) hz.neg, (h.even z (hz.mono (by trop))).1]

end Sync
end OAI.NumberTheory.RankCircuits.Igneous
