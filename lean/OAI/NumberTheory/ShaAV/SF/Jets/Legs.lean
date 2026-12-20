module

public import OAI.NumberTheory.ShaAV.SF.Jets.Extras
public import OAI.NumberTheory.ShaAV.SF.Activation.Filler

/- Modified from ShaFiniteness.Jets.Legs; see also credits in ShaFiniteness. -/

/-!
## Comparing paths to centers

Each nontrivial ordinary step costs one formal test and a rank loss.
The distinguished (Fekete) term costs an upper triangular
substitution (preserving total degree filtration), up to overflow.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical Filter

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena) (J : ArchKitV D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) {P : D.arena.Zone}

@[internal] private def HTotal (B : LeafOp D s none) : Prop :=
  ★(∀ x y, B x y ≠ 0 → y.1.2.2.val + x.2.val ≤ x.1.2.2.val + y.2.val)

@[internal] private def spill (B : LeafOp D s none) : Prop :=
  ★[j := u.j D.n s none](∀ x y, B x y ≠ 0 → j + x.2.val ≤ x.1.2.2.val + y.2.val)

lemma fl_apply (x : D.S) : W.fl x = isnd (isnd (W.station none x)) := by
  unfold fl
  standardize; rfl

lemma step_fek (hp : (F.table none).Site P) (a : F.Path none) :
    StepV W J l S (W.term F l S none P (F.quiet none)) (W.term F l S none P a) := by
  obtain ⟨c,h⟩ := (F.table none).overlap rfl hp a
  obtain ⟨B,b₁,b₂,b₃,b₄⟩ :
      ∃ B : LeafOp D s none, HTag B (((u.j D.n s none : ℝˢ) + u.k D.n s) * std c) ∧
        sided B ∧ HTotal B ∧ spill (rawMat F none P a - B * rawMat F none P (F.quiet none)) := by
    have hj := W.late none h
    standardize with hj
    obtain ⟨B,htag,htot,herr⟩ := hj _
    exact ⟨B,htag,fun x y k => (htot x y k).1,fun x y k => (htot x y k).2,herr⟩
  right
  refine ⟨mount D.script (W.both none) B, W.both_on .., mount_pure,
    b₁.rat (W.coarse none c) _, W.sided_tri none b₂, ?_, ?_⟩
  · intro x y g h
    have k := W.both_ne none h
    rw [fl_apply,fl_apply]
    standardize with b₃ k
    exact b₃ _ _ k
  · rw [← turn_raw, ← turn_raw, ← W.sided_turn l S none b₂, ← map_mul, ← map_sub]
    apply turn_overflow
    rw [raw_mount, raw_mount, ← map_mul, ← map_sub]
    intro x y g k
    have ne := W.both_ne none k
    rw [fl_apply]
    standardize with b₄ ne
    exact b₄ _ _ ne

variable (i : Fin u.cap)

@[internal] private def OM (c : ℝ) (B : LeafOp D s (some i)) : Prop :=
  ★[j := u.j D.n s (some i), k := u.k D.n s](Raw.Trim (((j:ℝ) + k) * c) B)

private lemma om_side {c B} (hb : OM (D := D) (s := s) i c B) :
    SideV W (mount D.script (W.both (some i)) B) ∧
      W.turn l S (some i) (mount D.script (W.both (some i)) B) =
        mount D.script (W.both (some i)) B := by
  have hs : sided B := by
    standardize with hb; exact hb.edge
  have hp : Plain D.n (W.both (some i)) (mount D.script (W.both (some i)) B) := by
    refine mount_plain ?_ ?_ (W.coarse (some i) c)
    · standardize with hb; exact hb.tag
    · standardize with hb; exact hb.unit
  exact ⟨⟨⟨W.both_on ..,hp.pure,hp.rat,hp.unit⟩, W.sided_tri (some i) hs,
    fun _ _ _ h => Op.diag_inflate (W.orth_fl_both i) h⟩, W.sided_turn l S (some i) hs⟩

@[internal] private def OMat (e : Fin u.dim) : LeafOp D s (some i) :=
  ★[j := u.j D.n s (some i), k := u.k D.n s](J.formal (u.lvl (some i)) j k e)

lemma step_ord (hp : (F.table (some i)).Site P)
    {a b : F.Path (some i)} {e : Fin u.dim} {c : ℝ}
    (h : ∀ᶠ j in atTop, (F.table (some i)).Link J P a b e c j) :
    StepV W J l S (W.term F l S (some i) P a) (W.term F l S (some i) P b) := by
  obtain ⟨L,R,hL,hR,h⟩ :
      ∃ L R : LeafOp D s (some i), OM i c L ∧ OM i c R ∧
        short (tinyV u) (rawMat F (some i) P b -
          L * OMat J i e * R * rawMat F (some i) P a) := by
    have hj := W.late (some i) h
    standardize with hj
    exact hj _
  obtain ⟨sl,tl⟩ := om_side W l S i hL
  obtain ⟨sr,tr⟩ := om_side W l S i hR
  left
  refine ⟨i,e,_,_,sl,sr,?_⟩
  rw [← tl, ← tr, ← W.turn_testO _ l S i e, ← turn_raw, ← turn_raw, ← map_mul,
    ← map_mul, ← map_mul, ← map_sub]
  have rf := (W.frameO_valid J i e).good.rat
  have r := (W.raw_rat F (some i) hp b).sub
    (((sl.rat.mul rf).mul sr.rat).mul (W.raw_rat F (some i) hp a))
  rw [show (W.frameO J i e).raw =
    mount D.script (W.both (some i)) (OMat J i e) by
      rw [mount_apply]; change Op.inflate _ (ArchKitV.formalOp ..) = _
      refine congrArg (Op.inflate _) ?_
      standardize; rfl,
    raw_mount,raw_mount,← map_mul,← map_mul,← map_mul,← map_sub] at r ⊢
  exact W.turn_low l S (some i) h r

lemma leg (i) (hp : (F.table i).Site P) (a : F.Path i) :
    ∃ b : ℕ → F.Path i, b 0 = F.quiet i ∧ b (2*u.dim) = a ∧
      ∀ n < 2*u.dim, StepV W F.arch l S
        (W.term F l S i P (b n)) (W.term F l S i P (b (n+1))) := by
  cases i with
  | none =>
    refine ⟨fun n => if n = 0 then F.quiet none else a, if_pos rfl,
      if_neg (by have := u.dim_pos; omega), ?_⟩
    rintro (_|n) _
    · exact W.step_fek F _ l S hp a
    · exact .refl
  | some i =>
    obtain ⟨b,h₀,hf,h⟩ := (F.table (some i)).walk rfl (F.calibrated _) hp a
    refine ⟨b,h₀,hf,fun n hn => ?_⟩
    rcases h n hn with e|⟨_,_,h⟩
    · rw [e]; exact .refl
    · exact W.step_ord F _ l S i hp h

end OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
