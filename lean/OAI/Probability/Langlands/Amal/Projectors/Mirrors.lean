module

public import OAI.Probability.Langlands.Amal.Projectors.Twins
public import OAI.Probability.Langlands.Amal.Projectors.Tap
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Mirror matching

Pair up operators and labels stably when adding positions. The row
matches the pin, other positions treated as coefficients match along j.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal.Projectors

open NumberTheory.Langlands

open Meter Port Bridge
open scoped Ac

section

variable {A : Ac.{0}} [Tensor A] {X Y Z : A}

abbrev alongside (X : A) (p : Port Y Z) : Port (X ⊗ₒ Y) (X ⊗ₒ Z) :=
  (Port.refl _).tensor p

@[local simp] theorem alongside_refl : alongside X (.refl Y) = .refl _ :=
  refl_tensor ..

theorem alongside_trans {D : A} (p : Port Y Z) (q : Port Z D) :
    (alongside X p).trans (alongside X q) = alongside X (p.trans q) := by
  rw [alongside, alongside, tensor_trans_tensor, refl_trans]

theorem alongside_insert (p : Port Y Z) (g : Mor Y Y) :
    (alongside X p).insert (X ◁ₐ g) = X ◁ₐ p.insert g := by
  rw [alongside, insert_tensor, insert_aid]

private theorem alongside_split {E : A} (f : IsoA (Y ⊗ₒ E) Z) (p : Mor (X ⊗ₒ Y) (X ⊗ₒ Y)) :
    (alongside X (mk _ f)).insert p = atSplit p f.symm := by
  have hp : alongside X (mk _ f) =
      mk _ ((tAssoc X Y E).trans ((IsoA.refl X).tensor f)) := by
    rw [alongside, Port.refl, ofIso, tensor_mk]
    exact mk_eq_mk.mpr ⟨tLUnit E, by unfold tInterchange; strings⟩
  rw [hp, insert_mk, atSplit]
  simp only [IsoA.trans_hom, IsoA.trans_inv, IsoA.tensor_hom, IsoA.tensor_inv,
    IsoA.refl_hom,IsoA.refl_inv,IsoA.symm_hom,IsoA.symm_inv,Mor.seq_assoc]

end

variable {A B : Ac.{0}}
  [Tensor A] [Abel A] [Measured A]
  [Tensor B] [Abel B] [Measured B]
  {j : TFun A B} {prob : List (ℕ × ℕ) → ℝ}
  (b : Bridge j prob)
  {W X : A} {Y : B}

/-- Matching as operators after all further placement of W. -/
def MatchOp (s : Mor (b.row ⊗ₒ W) (b.row ⊗ₒ W)) (t : Mor (b.pin ⊗ₒ j W) (b.pin ⊗ₒ j W)) :
    Prop :=
  ∀ {X : A} (p : Port W X),
    b.rel X ((alongside _ p).insert s) ((alongside _ (p.map j)).insert t)

/-- Matching even after correcting for a change of coordinates d on the
target placement in B. -/
theorem MatchOp.link {b : Bridge j prob}
    {s : Mor (b.row ⊗ₒ W) (b.row ⊗ₒ W)} {t : Mor (b.pin ⊗ₒ j W) (b.pin ⊗ₒ j W)}
    (h : MatchOp b s t)
    {p : Port W X} {q : Port (j W) Y} {d : IsoA Y (j X)}
    (hd : q.trans (ofIso d) = p.map j) :
    Link b d ((alongside _ p).insert s) ((alongside _ q).insert t) := by
  rw [Link, ← insert_trans,
    show placeIso b d = alongside b.pin (ofIso d) from rfl, alongside_trans,hd]
  exact h _

theorem match_ext (s : Mor W W) : MatchOp b (b.row ◁ₐ s) (b.pin ◁ₐ j.map s) := by
  intro X p
  rw [alongside_insert,alongside_insert,insert_map]
  exact b.rel_ext _

theorem match_cell (p : Port b.col W) :
    MatchOp b ((alongside _ p).insert b.p) ((alongside _ (p.map j)).insert b.q) := by
  intro X q
  rw [← insert_trans,alongside_trans,← insert_trans,alongside_trans,← map_trans]
  obtain ⟨E,f,h⟩ := (p.trans q).exists_mk
  rw [h, map_mk, alongside_split, alongside_split]
  exact b.rel_proj f.symm


theorem MatchOp.localLink {b : Bridge j prob}
    {s : Mor (b.row ⊗ₒ W) (b.row ⊗ₒ W)} {t : Mor (b.pin ⊗ₒ j W) (b.pin ⊗ₒ j W)}
    (h : MatchOp b s t) :
    Link b (.refl (j W)) s t := by
  simpa only [alongside_refl, insert_refl] using
    h.link (p := Port.refl W) (q := Port.refl (j W)) (d := .refl (j W)) (by simp)

variable [TensorMeasured A] [TensorMeasured B]
variable {G H : Type} [MeasurableSpace G] [MeasurableSpace H]

/-- Labels matching even after all further placements of W. -/
def Mirror (m : Stamp (b.row ⊗ₒ W) G) (n : Stamp (b.pin ⊗ₒ j W) G) : Prop :=
  ∀ {X : A} {Y : B}
    (p : Port W X) (q : Port (j W) Y) (d : IsoA Y (j X)),
    q.trans (ofIso d) = p.map j →
    Twins b d (tap (alongside _ p) m) (tap (alongside _ q) n)

theorem mirror_lift [LengthComplete B] {I J : Type}
    (m : Stamp (b.row ⊗ₒ W) (Bulbs I J))
    (z : I × J → Mor (b.pin ⊗ₒ j W) (b.pin ⊗ₒ j W))
    (h : ∀ t, MatchOp b (glow m t) (z t)) :
    ∃ n, Mirror b m n ∧ ∀ t, glow n t = z t := by
  have hl (t) := MatchOp.localLink (h t)
  obtain ⟨n,hn⟩ := exists_glow z
    (fun t => (((hl t).seq (hl t)).matching (hl t)).mp (Meter.proj_idem ..))
    (fun s t =>
      (((hl s).seq (hl t)).matching ((hl t).seq (hl s))).mp (m.commute_self.proj ..))
  refine ⟨n, ?_, hn⟩
  intro X Y p q d hd
  apply Twins.generate lit_gen
  rintro _ ⟨t,rfl⟩
  rw [prism_tap,prism_tap]
  apply MatchOp.link _ hd
  change MatchOp b (glow m t) (glow n t)
  rw [hn]
  exact h t

theorem twins_pair (hj : j.toAF.Scales 1)
    (m : Stamp (W ⊗ₒ X) G) :
    Twins b (j.mul W X) (m.lcyl b.row) ((mapPair j hj m).lcyl b.pin) := by
  intro D
  let e := j.mul W X
  rw [prism_lcyl,prism_lcyl,Link,
    show placeIso b (j.mul W X) = alongside b.pin (ofIso e) from rfl, alongside_insert]
  change b.rel _ _ (b.pin ◁ₐ (ofIso e).insert (prism ((send j hj m).iso e.symm) D))
  rw [prism_iso, prism_send, insert_ofIso]
  rw [IsoA.symm_inv,IsoA.symm_hom,Mor.seq_assoc,IsoA.inv_hom_seq,
    Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]
  exact b.rel_ext _

variable {b} {m : Stamp (b.row ⊗ₒ W) G} {n : Stamp (b.pin ⊗ₒ j W) G}

theorem Mirror.map (h : Mirror b m n) (f : G → H) (hf : Measurable f) :
    Mirror b (m.map f hf) (n.map f hf) := by
  intro X Y p q d hd
  rw [tap, tap, push_map, push_map]
  exact (h _ _ _ hd).map f hf

theorem Mirror.twelve (h : Mirror b m n) (X : A) :
    Twins b (j.mul W X) (m.cyl12 X) (n.cyl12 (j X)) := by
  rw [← tap_12,← tap_12]
  refine h _ _ _ ?_
  rw [inl_ofIso, inl, map_mk]
  exact congrArg (mk _) (by strings [j])

theorem Mirror.thirteen (h : Mirror b m n) (X : A) :
    Twins b (j.mul X W) (m.cyl13 X) (n.cyl13 (j X)) := by
  rw [← tap_13,← tap_13]
  refine h _ _ _ ?_
  rw [inr, trans_mk_ofIso, inr, map_mk]
  exact congrArg (mk _) (by strings [j])

theorem Mirror.agree (h : Mirror b m n) (hj : j.toAF.Scales 1)
    (v : Stamp (X ⊗ₒ W) G) :
    Agree m v ↔ Agree n (mapPair j hj v) :=
  (h.thirteen X).matching (twins_pair b hj v)

end OAI.Probability.Langlands.Amal.Projectors
