module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Split.WildLaw
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Tree.Contacts
import OAI.NumberTheory.Langlands.BTBasic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

/-!
# Contact tree for addition of label jets

This is the tree induction of MS07 wild-contact
(proof of two:a:collision), in an abstract ranked space with the split
identities `Split.Law`. At each split we get an intersection term bounded
by the cross-pair bill. At sufficient depth we simultaneously get exact
equality and a retention property in each child, letting us get both
properties for the parent.

As in two:a:retain we retain the part of the jet (here through h)
under a translated gauge. We don't introduce the recursive allowance
L(U), using the final D+E formula directly. Thus `Deep` means
a nonnegative translation t with
`t + (w/S) max_i (D_i(U)+E_i(U)) ≤ h`.
We retain at all such translations; also we allow any smaller
nonnegative contact parameter on the gauge.
-/

namespace Tree

open Packet Chamber Real

variable {G X : Type} [Lattice X] [Ranked X] [BT X]

/-- Claim of the induction, on jet J and image of addition I. -/
structure Claim (P : PhaseData G) (w h : ℝ) (o : X) (J I : Stack G → X)
    (z : Stack G → ℝ → X) (U : Stack G) : Prop where
  le : I U ≤ J U
  bound : area o (J U) - area o (I U) ≤ bill P U w
  deep {t} : Deep P U w h t →
    area o (J U) - area o (I U) = bill P U w ∧
    ∀ c, Split.Bound P U c → J U ⊓ shift (z U c) t ≤ I U

variable {P : PhaseData G} {B w h : ℝ} {o : X} {J I : Stack G → X}
  {z : Stack G → ℝ → X} {U V W : Stack G} {c : ℝ}
  (law : Split.Law P B w h o J z)
  (hw : 0 ≤ w) (vp : P.Valid)
  (vu : U.Valid P P.L) (bu : U.total w ≤ B)

theorem sub_mass (hw : 0 ≤ w) (s : U.Sub V) : V.total w ≤ U.total w := by
  unfold Stack.total Stack.card
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card s.labels) hw

section

include law hw vu bu

/-- Pay for the gauge comparison in the left child using one sibling cost. -/
private theorem retain (s : U.Split P c V W) (hb : Split.Bound P U c)
    (iv : Claim P w h o J I z V) {t} (dp : Deep P U w h t) :
    area o (J V) - area o (I V) = bill P V w ∧ J V ⊓ shift (z U c) t ≤ I V := by
  obtain ⟨e, keep⟩ := iv.deep (deep_left s hw hb.1 dp)
  have hc : Split.Bound P V c :=
    ⟨hb.1, fun a ha j hj => hb.2 a (s.left.labels ha) j (s.left.labels hj)⟩
  refine ⟨e, (inf_le_inf_left _ ?_).trans (keep c hc)⟩
  simpa using shift_mono_left t (law.pay vu bu s.left s.left_nonempty hb le_rfl)

private theorem split_loss (s : U.Split P c V W) (ij : I U = I V ⊔ I W) :
    area o (J U) - area o (I U) =
      (area o (J V) - area o (I V)) + (area o (J W) - area o (I W)) + area o (I V ⊓ I W) := by
  have e : area o (J U) = area o (J V) + area o (J W) := by
    rw [law.size vu bu,
      law.size (s.valid_left vu) ((sub_mass hw s.left).trans bu),
      law.size (s.valid_right vu) ((sub_mass hw s.right).trans bu),
      s.left.r, s.left.l, s.right.r, s.right.l, s.total, add_mul, mul_add]
  rw [ij, e]
  linarith only [area_mod o (I V) (I W)]

include vp

private theorem step (s : U.Split P c V W) (hb : Split.Bound P U c)
    (iv : Claim P w h o J I z V) (iw : Claim P w h o J I z W)
    (ij : I U = I V ⊔ I W) :
    Claim P w h o J I z U := by
  have both := inf_le_inf iv.le iw.le
  constructor
  · rw [ij]
    exact sup_le (iv.le.trans (law.mono vu bu s.left)) (iw.le.trans (law.mono vu bu s.right))
  · rw [split_loss law hw vu bu s ij, split_bill s vp]
    exact add_le_add (add_le_add iv.bound iw.bound)
      ((area_mono o both).trans (law.loss vu bu s))
  intro t dp
  obtain ⟨ev, kv⟩ := retain law hw vu bu s hb iv dp
  obtain ⟨ew, kw⟩ := retain law hw vu bu (swap s vp) hb iw dp
  obtain ⟨span, overlap, cost⟩ := law.span vu bu s hb dp.1 (room s vp hw hb.2 dp)
  constructor
  · -- We have retained the full jet overlap.
    have eq : I V ⊓ I W = J V ⊓ J W :=
      both.antisymm (le_inf
        ((le_inf inf_le_left overlap).trans kv)
        ((le_inf inf_le_right overlap).trans kw))
    rw [split_loss law hw vu bu s ij, split_bill s vp, ev, ew, eq, cost]
  · -- Parent retention first at c, then at any lower contact.
    have keep : J U ⊓ shift (z U c) t ≤ I U := by
      rw [span, ij]
      exact sup_le_sup kv kw
    intro d hd
    obtain ⟨a, ha, b, hb', ne, e⟩ := cross s
    have dc : d ≤ c := (hd.2 a ha b hb' ne).trans_eq e
    have self : U.Sub U := ⟨rfl, rfl, le_rfl⟩
    have le : z U d ≤ z U c := by simpa using law.pay vu bu self vu.labels hd dc
    exact (inf_le_inf_left _ (shift_mono_left t le)).trans keep

end

include law hw vp

theorem loss_tree (hu : P.Ultrametric)
    (leaf : ∀ S a, S.labels = {a} → I S = J S)
    (fork : ∀ {S Y Z c}, S.Split P c Y Z → I S = I Y ⊔ I Z)
    (valid : U.Valid P P.L) (cap : U.total w ≤ B) :
    Claim P w h o J I z U := by
  induction n : U.labels.card using Nat.strong_induction_on generalizing U with
  | h k ih =>
    rcases leaf_or_split vp hu valid.labels with ⟨a, ha⟩ | ⟨c, V, W, s, hb⟩
    · have e : area o (J U) - area o (I U) = bill P U w := by
        simp [leaf U a ha, bill, d, ha, vp.contact_self]
      refine ⟨(leaf U a ha).le, e.le, fun _ => ⟨e, fun _ _ => ?_⟩⟩
      rw [leaf U a ha]
      exact inf_le_left
    · refine step law hw vp valid cap s hb ?_ ?_ (fork s)
      · exact ih _ ((smaller s).trans_eq n) (s.valid_left valid)
          ((sub_mass hw s.left).trans cap) rfl
      · exact ih _ ((smaller (swap s vp)).trans_eq n) (s.valid_right valid)
          ((sub_mass hw s.right).trans cap) rfl

end Tree
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
