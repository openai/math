module

public import OAI.NumberTheory.ShaAV.SF.Jets.Legs
public import OAI.NumberTheory.ShaFiniteness.Jets.Walk

/- Modified from ShaFiniteness.Jets.Walk; see also credits in ShaFiniteness. -/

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

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    {W : WorkshopV D s} {F : Raw.Factory D.arena} {J : ArchKitV D.arena}
    {l : LayoutV u M} {S : SwitchV D.arena M}

lemma OverflowV.mul_right {X Y : D.script.R} (h : OverflowV W X) (g : TriV W Y) :
    OverflowV W (X * Y) := by
  intro x y a ha
  obtain ⟨_,_,_,h₁,h₂⟩ := via ha
  exact (h _ _ _ h₁).trans (by gcongr; exact g _ _ _ h₂)

lemma StepV.mul_right {X Y Z : D.script.R} (h : StepV W J l S X Y)
    (r : Z.Rat D.n) (t : TriV W Z) :
    StepV W J l S (X*Z) (Y*Z) := by
  rcases h with ⟨i,e,P,Q,p,q,h⟩|⟨Q,o,p,q,a,b,h⟩
  · exact .inl ⟨i,e,P,Q,p,q,by rw [← mul_assoc, ← sub_mul]; exact h.mul_right r⟩
  · exact .inr ⟨Q,o,p,q,a,b,by rw [← mul_assoc, ← sub_mul]; exact h.mul_right t⟩

section
variable {α : Type} {r : α → α → Prop}

private def Via (r : α → α → Prop) (n : ℕ) (x y : α) : Prop :=
  ∃ f : ℕ → α, f 0 = x ∧ f n = y ∧ ∀ i < n, r (f i) (f (i+1))

private lemma Via.append {n m : ℕ} {x y z : α} (h : Via r n x y) (g : Via r m y z) :
    Via r (n+m) x z := by
  obtain ⟨a,ha,ea,h⟩ := h
  obtain ⟨b,hb,eb,g⟩ := g
  let f i := if i < n then a i else b (i-n)
  have left i (hi : i ≤ n) : f i = a i := by
    rcases hi.eq_or_lt with rfl|lt
    · simp [f,hb,ea]
    exact if_pos lt
  have right i (hi : n ≤ i) : f i = b (i-n) := if_neg (not_lt.mpr hi)
  refine ⟨f,(left 0 (by omega)).trans ha,by simp [f,eb],fun i hi => ?_⟩
  rcases lt_or_ge i n with hlt|hle
  · rw [left i hlt.le,left _ hlt]
    exact h i hlt
  · rw [right i hle,right _ (by omega),show i+1-n = (i-n)+1 by omega]
    exact g _ (by omega)

end

namespace WorkshopV
variable (W F l S)
    (σ : D.script.Br) (P : u.Index → D.arena.Zone)
    (hp : ∀ i, (F.table i).Site (P i))

include hp

open Function

private lemma change_one {A B : List u.Index} {i} (he : wheelV u = A ++ i :: B)
    {b : F.Paths} (hq : ∀ j ∉ i :: B, b j = F.quiet j) {x y}
    (h : StepV W F.arch l S (W.term F l S i (P i) x) (W.term F l S i (P i) y)) :
    StepV W F.arch l S (W.ride F l S σ P (update b i x)) (W.ride F l S σ P (update b i y)) := by
  let f j z := W.term F l S j (P j) z
  let Z := run (A ++ B) (fun j => f j (b j)) * Op.gate ((permV D l σ)⁻¹)
  have e z : W.ride F l S σ P (update b i z) = f i z * Z := by
    obtain ⟨_,nd,disj⟩ := List.nodup_append.mp (he ▸ wheel_ndV u)
    have left j (hj : j ∈ A) : j ∉ i :: B := fun h => disj j hj j h rfl
    have ne j (hj : j ∈ A) : j ≠ i := fun h => left j hj (List.mem_cons.mpr (.inl h))
    have c : Commute (run A (fun j => f j (b j))) (f i z) := by
      refine (run_commute (fun j hj => ?_)).symm
      rw [hq j (left j hj)]
      exact (W.center_term F l S (ne j hj) (hp j) _ _).symm
    have run_eq (L) (h : ∀ j ∈ L, j ≠ i) :
        run L (fun j => f j (update b i z j)) = run L (fun j => f j (b j)) :=
      run_congr fun j hj => congrArg _ (update_of_ne (h j hj) ..)
    unfold Z
    change run (wheelV u) (fun j => f j (update b i z j)) * _ = _
    rw [he,run_append,run_cons,run_eq _ ne,run_eq B,update_self,
      run_append,c.left_comm,mul_assoc]
    exact fun j hj he => (List.nodup_cons.mp nd).1 (he ▸ hj)
  rw [e,e]
  refine h.mul_right ?_ ?_
  · exact (run_closed Op.rat_one Op.Rat.mul
      (fun j => W.term_rat F l S j (hp j) _)).mul (Op.rat_gate _)
  · exact (run_closed TriV.one TriV.mul
      (fun j => W.term_tri F l S j _ (hp j))).mul (TriV.gate _)

private lemma sequence {A B : List u.Index} (he : wheelV u = A ++ B)
    {b : F.Paths} (hq : ∀ j ∉ B, b j = F.quiet j) :
    Via (fun x y => StepV W F.arch l S (W.ride F l S σ P x) (W.ride F l S σ P y))
      (2*u.dim*B.length) F.quiet b := by
  induction B generalizing A b with
  | nil =>
    rw [List.length_nil,mul_zero]
    exact ⟨fun _ => b,funext fun j => hq j (by simp),rfl,by simp⟩
  | cons i B ih =>
    rw [List.length_cons,mul_add,mul_one]
    apply Via.append (y := update b i (F.quiet i))
    · refine ih (A := A ++ [i]) (by simpa using he) (fun j hj => ?_)
      by_cases h : j = i
      · subst j
        exact update_self ..
      rw [update_of_ne h]
      exact hq j (by simp [h,hj])
    · obtain ⟨a,h₀,hf,h⟩ := W.leg F l S i (hp i) (b i)
      exact ⟨fun n => update b i (a n),congrArg _ h₀,by simp [hf],
        fun n hn => W.change_one F l S σ P hp he hq (h n hn)⟩

lemma close (b : F.Paths) :
    CloseV W F.arch l S (W.ride F l S σ P F.quiet) (W.ride F l S σ P b) := by
  have h := W.sequence F l S σ P hp (A := []) (B := wheelV u) rfl (b := b) (by
    intro j hj
    exfalso
    exact hj (by cases j <;> simp [wheelV]))
  rw [wheel_lengthV] at h
  obtain ⟨f,h₀,hf,h⟩ := h
  refine ⟨W.eligible F l S hp σ b,fun n => W.ride F l S σ P (f n),
    congrArg _ h₀,congrArg _ hf,fun n => ⟨W.eligible F l S hp σ _,?_⟩,h⟩
  exact (run_closed TriV.one TriV.mul (fun j => W.term_tri F l S j _ (hp j))).mul (TriV.gate _)

end WorkshopV
end OAI.NumberTheory.ShaFiniteness.Jets
