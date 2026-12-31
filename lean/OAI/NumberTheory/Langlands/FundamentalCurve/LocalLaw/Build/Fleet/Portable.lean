module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Fleet
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.PL.Pl

/-!
# Portable readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Set UL Filter Topology

variable {D : Type} {B : Book D}

namespace Fleet

variable {m n : ℕ} {F : Fleet B m} {G : Fleet B n}

/-- An old-flank position encoding f in any wired chart which also
realizes the old actor readings. -/
def Portable (F : Fleet B m) (o : F.Pos) (w : B.K → B.space → ℝ)
    (x : F.Pos) (f : B.space → ℝ) :=
  ∀ {n : ℕ} {G : Fleet B n} (W : Wire F G)
    (C : G.Port (W.apply o)),
    (∀ t : Tag B m, Reads C (G.action (W.apply o) (t.cast W.le)) (t.val w)) →
    Names C (W.apply x) f

variable {o : F.Pos} {w : B.K → B.space → ℝ}

theorem Portable.names {x f} (h : F.Portable o w x f) {C : F.Port o}
    (r : ∀ t, Reads C (F.action o t) (t.val w)) :
    Names C x f :=
  h (.refl F) C r

private def reachable (F : Fleet B m) (o : F.Pos) (w : B.K → B.space → ℝ)
    (f : B.space → ℝ) :=
  ∀ (c : ℝ) {x g}, F.Portable o w x g →
    ∃ y, F.Portable o w y (g + c • f)

namespace reachable

variable {f k : B.space → ℝ}

private theorem const (d : ℝ) : reachable F o w (fun _ => d) := by
  intro c x g h
  refine ⟨fun i => roll (c*d) (x i), ?_⟩
  intro _ _ W C r
  rw [W.roll]
  exact (h W C r).shift _

private theorem mul (hf : reachable F o w f) (c : ℝ) : reachable F o w (c • f) :=
  fun d _ _ h => mul_smul d c f ▸ hf (d*c) h


private theorem add (hf : reachable F o w f) (hk : reachable F o w k) :
    reachable F o w (f+k) := by
  intro c x g h
  rw [smul_add,← add_assoc]
  exact hk _ (hf c h).choose_spec

private theorem sup (hf : reachable F o w f) (hk : reachable F o w k) :
    reachable F o w (f ⊔ k) := by
  intro c x g h
  obtain ⟨p,hp⟩ := hf c h
  obtain ⟨q,hq⟩ := hk c h
  rcases le_total 0 c with hc|hc
  · refine ⟨p ⊔ q, ?_⟩
    intro _ _ W C r
    have e : g + c • (f ⊔ k) = (g + c • f) ⊔ (g + c • k) := by
      ext
      simp only [Pi.sup_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        mul_max_of_nonneg _ _ hc,add_max]
    rw [e,show W.apply (p ⊔ q) = _ from funext (fun i => (W.pad i).sup ..)]
    exact (hp W C r).sup (hq W C r)
  · refine ⟨p ⊓ q, ?_⟩
    intro _ _ W C r
    have e : g + c • (f ⊔ k) = (g + c • f) ⊓ (g + c • k) := by
      ext s
      have h : Antitone (fun t => g s + c * t) :=
        fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonpos_left h hc)
      exact h.map_max
    rw [e,show W.apply (p ⊓ q) = _ from funext (fun i => (W.pad i).inf ..)]
    exact (hp W C r).inf (hq W C r)


private theorem inf (hf : reachable F o w f) (hk : reachable F o w k) :
    reachable F o w (f ⊓ k) := by
  have h := mul (sup (mul hf (-1)) (mul hk (-1))) (-1)
  rw [neg_one_smul,neg_one_smul,neg_one_smul] at h
  have e : -(-f ⊔ -k) = f ⊓ k := by
    ext x
    change -(-_ ⊔ -_) = f x ⊓ k x
    rw [neg_sup,neg_neg,neg_neg]
  rw [e] at h
  exact h

private theorem keep {x y : F.Pos} {C : F.Port o} (h : Names C y f) (e : x = y) :
    Names C x f := e.symm ▸ h

private theorem tag {k} (hk : (B.stage k).val < m) (c : Continuous (w k)) :
    reachable F o w (w k) := by
  intro d x g h
  rcases le_total 0 d with hd|hd
  · let t : Tag B m := ⟨k,d,hk,hd⟩
    obtain ⟨b,hb⟩ := (isCompact_range (c.const_mul d)).bddAbove
    refine ⟨fun i => (F.act i t).pre (x i) (roll b (x i)), ?_⟩
    intro _ G W C r
    refine keep ((h W C r).add (r t) (fun z => hb (mem_range_self z))) ?_
    funext i
    exact ((W.links i t).pre ..).trans (congrArg _ ((W.pad i).rolls ..))
  · let t : Tag B m := ⟨k,-d,hk,neg_nonneg.mpr hd⟩
    obtain ⟨b,hb⟩ := (isCompact_range (c.const_mul (-d))).bddAbove
    refine ⟨fun i => (F.act i t).img (x i) (roll (-b) (x i)), ?_⟩
    intro _ G W C r
    rw [show g + d • w k = g - t.val w by simp [Tag.val,t]]

    refine keep ((h W C r).sub (r t) (fun z => hb (mem_range_self z))) ?_
    funext i
    exact ((W.links i t).img ..).trans (congrArg _ ((W.pad i).rolls ..))

end reachable

theorem price [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    {E : Experiments D} (T : Tape E B) (F : Fleet B m) (o : F.Pos)
    (s) (i : Fin B.n) (hi : i.val ≤ m) {f} (pf : PL (T.price s i) f) :
    ∃ x, F.Portable o (T.reading s) x f := by
  have p : reachable F o (T.reading s) (T.price s i) := by
    refine T.derive (fun v => reachable F o (T.reading s) (v s)) i
      (fun _ _ => .const _) (fun _ _ h k => h.add k) (fun _ _ h => h.mul _) ?_
    intro k hk _
    refine reachable.tag (lt_of_lt_of_le hk hi) ?_
    rw [← T.early s (Nat.lt_succ_self _) T.lo]
    exact T.ce _ _ _ T.lo
  have a : reachable F o (T.reading s) f := by
    induction pf with
    | price => exact p
    | const _ => exact .const _
    | add _ _ h k => exact h.add k
    | smul _ _ h => exact h.mul _
    | sup _ _ h k => exact h.sup k
    | inf _ _ h k => exact h.inf k

  have z : F.Portable o (T.reading s) o 0 := by
    intro _ _ W C _
    exact .zero C
  simpa using a 1 z

end Fleet
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
