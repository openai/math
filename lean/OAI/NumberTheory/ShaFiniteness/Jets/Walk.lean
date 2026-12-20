module
public import OAI.NumberTheory.ShaFiniteness.Activation.Filler
public import OAI.NumberTheory.ShaFiniteness.Jets.Drive

/-!
## Combining path comparisons for the individual transfers

Change terms starting at the right. We can move the term currently
being changed to the front: those still before it are center transfers
and so commute with it. Thus we need only multiply the valued comparison
on the right by a triangular operator, not conjugate it or incur costs
for inverse transfers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets
open OAI.NumberTheory.RankCircuits EC NSA Pas Classical

section
variable {S : Obj.{0}} [HIdx S] {K : Type} [Field K] [NumberField K] {n : ℕˢ}
    [Fits S n] {ε : ℝ} {X Y : Op S K Gate}

lemma Low.mul_right (h : Low n ε X) (g : Y.Rat n) : Low n ε (X * Y) := by
  obtain ⟨L,F,R,a,b,c,p,q,rfl⟩ := h
  exact ⟨L,F,R*Y,a,b,c.mul g,p,q,mul_assoc ..⟩

lemma Low.mul_left (h : Low n ε X) (g : Y.Rat n) : Low n ε (Y * X) := by
  obtain ⟨L,F,R,a,b,c,p,q,rfl⟩ := h
  exact ⟨Y*L,F,R,g.mul a,b,c,p,q,by simp [mul_assoc]⟩

end

variable {E : Geo} {u : Param} {M : Type} {D : ActData E u} {s : ℝ}
    {W : Workshop D s} {J : ArchKit D.arena} {l : Layout u M} {S : Switch D.arena M}

lemma Overflow.mul_right {X Y : D.script.R} (h : Overflow W X) (g : Tri W Y) :
    Overflow W (X * Y) := by
  intro x y a ha
  obtain ⟨_,_,_,h₁,h₂⟩ := via ha
  exact (h _ _ _ h₁).trans (by gcongr; exact g _ _ _ h₂)

lemma Step.mul_right {X Y Z : D.script.R} (h : Step W J l S X Y)
    (r : Z.Rat D.n) (t : Tri W Z) :
    Step W J l S (X*Z) (Y*Z) := by
  rcases h with ⟨i,P,Q,p,q,h⟩|⟨Q,o,p,q,a,b,h⟩
  · exact .inl ⟨i,P,Q,p,q,by rw [← mul_assoc, ← sub_mul]; exact h.mul_right r⟩
  · exact .inr ⟨Q,o,p,q,a,b,by rw [← mul_assoc, ← sub_mul]; exact h.mul_right t⟩

namespace Workshop

lemma close (σ : D.script.Br) (P : u.Index → Pt) (a : u.Index → Option (Arc E D.K))
    (hp : ∀ i, (S.fixture i).Site (P i))
    (hs : ∀ i, Step W J l S (W.term l S i (P i) none) (W.term l S i (P i) (a i))) :
    Close W J l S (W.ride l S σ P (fun _ => none)) (W.ride l S σ P a) := by
  let L := wheel u
  let f i := W.term l S i (P i) none
  let g i := W.term l S i (P i) (a i)
  let q := (perm D l σ)⁻¹
  let p (A B : List u.Index) := run A f * (run B g * Op.gate q)
  have tri A B : Tri W (p A B) :=
    (run_closed Tri.one Tri.mul (fun i => W.term_tri l S i _ (hp i))).mul
      ((run_closed Tri.one Tri.mul (fun i => W.term_tri l S i _ (hp i))).mul (Tri.gate _))
  have rat A B : (p A B).Rat D.n :=
    (run_closed Op.rat_one Op.Rat.mul (fun i => W.term_rat l S i (hp i) _)).mul
      ((run_closed Op.rat_one Op.Rat.mul (fun i => W.term_rat l S i (hp i) _)).mul (Op.rat_gate _))
  have nd : L.Nodup := wheel_nd u
  have len : L.length = u.cap + 1 := wheel_length u
  refine ⟨W.eligible l S hp σ a, fun n =>
    p (L.take (L.length - n)) (L.drop (L.length - n)), ?_, ?_, fun n => ⟨?_,tri _ _⟩, ?_⟩
  · simp [p]; rfl
  · rw [← len]; simp [p]; rfl
  · let k := L.length - n
    let b i := if i ∈ L.drop k then a i else none
    have e : p (L.take k) (L.drop k) = W.ride l S σ P b := by
      have disj := List.nodup_append.mp (show (L.take k ++ L.drop k).Nodup from by simpa)
      change _ = run L _ * _
      conv => rhs; rw [← List.take_append_drop k L, run_append,mul_assoc]
      refine congrArg₂ (· * ·) (run_congr (fun i hi => ?_))
        (congrArg₂ (· * ·) (run_congr (fun i hi => ?_)) rfl)
      · rw [show b i = none from ite_eq_right (fun h => disj.2.2 _ hi _ h rfl)]
      · rw [show b i = a i from ite_eq_left hi]
    change Eligible _ _ (p (L.take k) (L.drop k))
    rw [e]
    exact W.eligible l S hp σ b
  · intro n hn
    let k := L.length - (n+1)
    have hk : k < L.length := by omega
    dsimp only
    rw [show L.length - n = k+1 by omega,
      List.take_succ_eq_append_getElem hk,List.drop_eq_getElem_cons hk]
    let A := L.take k
    let i := L[k]
    let B := L.drop (k+1)
    have hi : i ∉ A :=
      fun h => (List.nodup_append.mp (show (A ++ i :: B).Nodup by
        rw [show i :: B = L.drop k from (List.drop_eq_getElem_cons hk).symm]
        unfold A; simpa)).2.2 i h i (List.mem_cons_self) rfl
    have c d : Commute (run A f) (W.term l S i (P i) d) :=
      (run_commute (fun j hj =>
        (W.center_term l S (by rintro rfl; exact hi hj) (hp j) _ _).symm)).symm
    change Step _ _ _ _ (p (A ++ [i]) B) (p A (i :: B))
    unfold p; rw [run_append,run_cons,run_nil,mul_one, run_cons,
      (show Commute (run A f) (f i) from c _).eq,mul_assoc,mul_assoc,
      (show Commute (run A f) (g i) from c _).left_comm]
    exact (hs i).mul_right (rat A B) (tri A B)

end Workshop
end OAI.NumberTheory.ShaFiniteness.Jets
