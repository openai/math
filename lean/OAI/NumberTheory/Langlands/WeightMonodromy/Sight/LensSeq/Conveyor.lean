module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Lens.Finite
public import OAI.NumberTheory.Langlands.GradeSeq.Flow.Carries

/-!
# Conveyor

Macroscopically the `Ferry` property of a flow says passive
decorations of marker routes arrive **exactly**, under
the condition that the unmarked decorations are conveyed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.Filter

variable {I : Type} {U : UFrame I} {X S : GradeSeq.{0,0} U}
  {G : I → Type} {H : I → ℝ} {B C : Batch.{0,0} U}
  {w v : I → PosReal}

namespace WeightMonodromy.Sight.LensSeq

variable (L : LensSeq X S G H)

/-- Images of passive decorations. -/
abbrev image (M : Route G H B) (w : I → PosReal)
    (f : B.Path → (X.win w).Flags) : (S.win w).Flags :=
  (L.patch M).assembleFlag w ((X.win w).roll B f)

section images
variable [CutRepAPI] [U.CI] {M : Route G H B} {f : B.Path → (X.win w).Flags}

theorem image_cuts (h : L.Full M w)
    {x : (i : I) → B.shares i → Score2 ((X.win w).L i)}
    (hx : ∀ j, (X.win w).Rep (fun i => x i (j i)) (f j)) :
    (S.win w).Cuts (fun i t => (L.lens i).paint (M i) fun j => (x i j).ge t)
      (L.image M w f) :=
  (L.patch M).assembleFlag_cuts h.full ((X.win w).roll_rep B hx).cuts

theorem image_const (h : L.Full M w) (z : (X.win w).Flags) :
    L.image M w (fun _ => z) = L.plain.copyFlag w z := by
  rw [image, CutSeq.roll_const, (L.patch M).assembleFlag_repeat h.full]

theorem internal_image {A : I → Type*}
    {Ms : (i : I) → A i → Line (G i) (H i) (B.shares i)}
    (hw : ∀ c : ∀ i, A i, L.Full (fun i => Ms i (c i)) w)
    {f : (∀ i, A i) → B.Path → (X.win w).Flags}
    {x : (i : I) → A i → B.shares i → Score2 ((X.win w).L i)}
    (hx : ∀ c j, (X.win w).Rep (fun i => x i (c i) (j i)) (f c j)) :
    (S.win w).Internal (fun c => L.image (fun i => Ms i (c i)) w (f c)) :=
  GradeSeq.Patch.internal_assembleFlag_family _ (fun c => (hw c).full)
    (fun i s => ((L.lens i).patch (Ms i s)).assemble (w i))
    (fun _ => .of_forall fun _ _ => rfl)
    ((X.win w).internal_roll_of_rep B hx)

end images

namespace Ferry

variable {L} {F : S.Flow w v C}
  {Ms : (i : I) → C.shares i → Line (G i) (H i) (B.shares i)} {Mt : Route G H B}
  (h : L.Ferry F Ms Mt)

include h

theorem map_lim
    (x : (i : I) → C.shares i → B.shares i → (X.win w).L i)
    (y : (i : I) → B.shares i → (X.win v).L i)
    (hc : ∀ᶠ i in U.f, ∀ hi, ∀ j,
      (F.atIndex i hi).map ((C.shares i).vec fun s =>
        (L.lens i).plain.copy (w i) (x i s j)) =
      (L.lens i).plain.copy (v i) (y i j)) :
    F.map (((S.win w).power C).lim (fun i =>
      (C.shares i).vec fun s => (L.lens i).paint (Ms i s) (x i s))) =
      (S.win v).lim (fun i => (L.lens i).paint (Mt i) (y i)) := by
  obtain ⟨ε, hε, hg⟩ := h.gap_le
  have hb := B.tendsto_total
  have hmiss := h.full_tgt.full
  unfold GradeSeq.Patch.Full at hmiss
  have ht := ((hb.mul hε).const_mul 2).add (hmiss.add (hb.sub_const 1))
  rw [mul_zero, mul_zero, sub_self, add_zero, add_zero] at ht
  refine F.map_lim_approx ht ?_
  filter_upwards [hc, hg, h.full_tgt.safe] with i hc' hg' hs hi
  exact (L.lens i).convey _ _ _ hs _ (hg' hi) _ _ (hc' hi)

variable [CutRepAPI] [U.CI]

/-- The conveyor. -/
theorem carries {f : C.Path → B.Path → (X.win w).Flags}
    {g : B.Path → (X.win v).Flags}
    (x : (i : I) → C.shares i → B.shares i → Score2 ((X.win w).L i))
    (y : (i : I) → B.shares i → Score2 ((X.win v).L i))
    (hx : ∀ c j, (X.win w).Rep (fun i => x i (c i) (j i)) (f c j))
    (hy : ∀ j, (X.win v).Rep (fun i => y i (j i)) (g j))
    (hc : ∀ᶠ i in U.f, ∀ hi j a,
      (F.atIndex i hi).map ((C.shares i).vec fun s =>
        (L.lens i).plain.copy (w i) ((x i s j).ge a)) =
      (L.lens i).plain.copy (v i) ((y i j).ge a)) :
    F.Carries (fun c => L.image (fun i => Ms i (c i)) w (f c)) (L.image Mt v g) := by
  have hf := L.internal_image h.full_src hx
  refine ⟨hf, ?_⟩
  have hs := (S.win w).roll_cuts C hf
    (fun i s a => (L.lens i).paint (Ms i s) (fun j => (x i s j).ge a))
    (fun c => L.image_cuts (h.full_src c) (x := fun i => x i (c i)) (hx c))
  exact hs.map_eq F.cutMap (L.image_cuts h.full_tgt hy)
    (fun a => h.map_lim (fun i s j => (x i s j).ge a) _
      (hc.mono fun i h' hi j => h' hi j a))

/-- Static passive flags by marker (micro cuts rectangular). -/
theorem static {f : B.Path → (X.win w).Flags} {g : B.Path → (X.win v).Flags}
    (x : (i : I) → B.shares i → (r : PosReal) → Score2 ((X.sys i).win r))
    (hx : ∀ j, (X.win w).Rep (fun i => x i (j i) (w i)) (f j))
    (hy : ∀ j, (X.win v).Rep (fun i => x i (j i) (v i)) (g j))
    (hr : ∀ᶠ i in U.f, ∀ j a, (X.sys i).Rect (fun r => (x i j r).ge a)) :
    F.Carries (fun c => L.image (fun i => Ms i (c i)) w f) (L.image Mt v g) := by
  refine h.carries (fun i _ j => x i j (w i)) (fun i j => x i j (v i)) (fun _ => hx) hy ?_
  exact hr.mono fun i hr' hi j a => (L.lens i).rect _ (hr' j a)

end Ferry
end WeightMonodromy.Sight.LensSeq
end OAI.NumberTheory.Langlands
