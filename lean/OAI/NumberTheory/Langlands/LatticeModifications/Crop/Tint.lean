module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Moves
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Snapshot
import OAI.NumberTheory.Langlands.Jensen.MarkMotion
import OAI.NumberTheory.Langlands.LMS.Cross
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.Rack.Law
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.BLine.HarmMax

/-!
# Analytic and affine profiles on a pool
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open Rack Jensen BLine ArithmeticIntersections.Reel Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
  {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {P : Pool}
  {A B : Row C}

structure ArcData (P : Pool) (T : Theater K S) (x : K → P.X) : Prop where
  valid : T.Valid
  filmed : T.Filmed
  active {z} : pt z ∈ T.U → P.active (x z)
  height : HarmOn T.U (fun z => P.H (x z))

/-- Arcs to check on a pool of positions. -/
structure Season (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    (S : LMS C) (P : Pool) where
  arc : Theater K S → (K → P.X) → Prop
  data {T x} : arc T x → ArcData P T x

def Still (T : Theater K S) {α : Type} (u : K → α) :=
  ∀ z, pt z ∈ T.U → ∀ᶠ w in 𝓝 z, u w = u z

/-- Profile of a signed surrogate: constancy, signed analytic,
and signed interpolation bound. -/
structure Tint (v : Season K S P) (s : Side) (u : P.X → S A) : Prop where
  same {x y} : P.same x y → u y = u x
  bends {x} : P.path x → ∀ {i j a t}, Chord i j a t →
    s.LE (u (x a)) (interp (u (x i)) (u (x j)) t)
  signed {T x} : v.arc T x → SignedOn S T.U (T.gens T.U) s (fun z => u (x z))
  still {T x} : v.arc T x → Still T (fun z => u (x z))

omit [IsAlgClosed K] in
lemma harm_still (T : Theater K S) {f} (hf : HarmOn T.U f) : Still T f :=
  fun _ hz => (hf _ hz).constant_pt

section
omit [IsAlgClosed K]
variable {T : Theater K S} {α β γ : Type} {f f' : K → α} {g : K → β}

lemma Still.map (h : Still T f) (F : α → β) : Still T (fun z => F (f z)) :=
  fun z hz => (h z hz).mono (fun _ e => congrArg F e)

lemma Still.map₂ (h : Still T f) (k : Still T g) (F : α → β → γ) :
    Still T (fun z => F (f z) (g z)) := by
  intro z hz
  filter_upwards [h z hz,k z hz] with y e e'
  rw [e,e']

lemma Still.congr (h : Still T f) (hT : IsOpen T.U) (e : ∀ z, pt z ∈ T.U → f z = f' z) :
    Still T f' := by
  intro z hz
  filter_upwards [h z hz, continuous_pt.continuousAt (hT.mem_nhds hz)] with y k hy
  rwa [← e y hy, ← e z hz]

end

variable {v : Season K S P} {s : Side} {u u' : P.X → S A}

lemma Tint.congr (h : Tint v s u) (e : ∀ x, P.active x → u x = u' x) : Tint v s u' where
  same hxy := by rw [← e _ (P.same_level hxy).1, ← e _ (P.same_level hxy).2.1, h.same hxy]
  bends hx _ _ _ _ c := by
    rw [← e _ (P.path_active hx c.left), ← e _ (P.path_active hx c.right),
      ← e _ (P.path_active hx c.center)]
    exact h.bends hx c
  signed a := (h.signed a).congr (v.data a).valid.isOpen fun _ hz => e _ ((v.data a).active hz)
  still a := (h.still a).congr (v.data a).valid.isOpen fun _ hz => e _ ((v.data a).active hz)

lemma Tint.act (h : Tint v s u) (e : A.Iso B) : Tint v s (fun x => S.act e (u x)) where
  same hxy := by rw [h.same hxy]
  bends hx _ _ _ _ c := by
    rw [← S.act_interp]
    cases s <;> exact S.act_mono _ (h.bends hx c)
  signed a := (h.signed a).act _
  still a := (h.still a).map _

lemma Tint.mul (h : Tint v s u) {w : P.X → S B} (k : Tint v s w) :
    Tint v s (fun x => S.mul (u x) (w x)) where
  same hxy := by rw [h.same hxy,k.same hxy]
  bends hx _ _ _ _ c := by
    rw [← S.mul_interp]
    cases s <;> exact S.mul_mono (h.bends hx c) (k.bends hx c)
  signed a := (h.signed a).mul (k.signed a)
  still a := (h.still a).map₂ (k.still a) _

lemma tint_H (s : Side) (f : ℝ → S A)
    (h : ∀ T x, v.arc T x →
      MarkOn S T.U (T.gens T.U) (fun z => f (P.H (x z)))) :
    Tint v s (fun x => f (P.H x)) where
  same hxy := by rw [(P.same_level hxy).2.2]
  bends hx _ _ _ _ c := by
    rw [P.path_level hx _ c.left,P.path_level hx _ c.right,P.path_level hx _ c.center,
      interp_self]
    cases s <;> exact le_rfl
  signed a := (h _ _ a).signed _
  still a := (harm_still _ (v.data a).height).map _

lemma Tint.shiftH (h : Tint v s u) (f : ℝ → ℝ)
    (hf : ∀ T x, v.arc T x → HarmOn T.U (fun z => f (P.H (x z)))) :
    Tint v s (fun x => shift (u x) (f (P.H x))) where
  same hxy := by rw [(P.same_level hxy).2.2,h.same hxy]
  bends {x} hx i j a t c := by
    let := BTMetric.rankCC (S A)
    rw [BT.interp_shift_shift _ _ c.parameter.1 c.parameter.2,P.path_level hx _ c.left,
      P.path_level hx _ c.right,P.path_level hx _ c.center,
      show (1-t)*f (P.H (x 0)) + t*f (P.H (x 0)) = f (P.H (x 0)) by ring]
    cases s <;> exact BT.shift_mono (h.bends hx c) le_rfl
  signed a := (h.signed a).shift (hf _ _ a)
  still a := (h.still a).map₂ (harm_still _ (hf _ _ a)) _

/-- Interpolation lemma with internal cutouts filled in. -/
lemma mark_interp {U : Set (BLine K)} {g : Gens S K} {x y : K → S A} {t : K → ℝ}
    (hx : MarkOn S U g x) (hy : MarkOn S U g y) (ht : HarmOn U t)
    (hb : ∀ z, pt z ∈ U → t z ∈ Set.Icc 0 1)
    (hd : HarmOn U (fun z => dist (x z) (y z) ^ 2)) :
    MarkOn S U g (fun z => interp (x z) (y z) (t z)) := by
  let := natTransferWorks.{0,0}
  let := transferAPI.{0,0}
  exact hx.interp hy ht hb hd

def fraction (P : Pool) (h : ℝ) := (P.top)⁻¹ * h

lemma fraction_range {x} (hx : P.active x) : fraction P (P.H x) ∈ Set.Icc 0 1 := by
  unfold fraction
  rw [← div_eq_inv_mul]
  exact ⟨div_nonneg (P.pos hx).le P.top_pos.le,(div_le_one P.top_pos).mpr (P.bound hx)⟩

variable {T : Theater K S} {x : K → P.X}

lemma ArcData.mark_level (a : ArcData P T x) (b : S A) :
    MarkOn S T.U (T.gens T.U) (fun z => interp 0 b (fraction P (P.H (x z)))) :=
  mark_interp (.const _) (.const _) (a.height.const_mul _)
    (fun _ hz => fraction_range (a.active hz)) (harmOn_const _)

/-- Endpoint for a bounded padding reference. -/
structure Pad (S : LMS C) where
  row : Row C
  fill : S row
  bound : IsScalarBound 0 fill

namespace Pad

def point (q : Pad S) (P : Pool) (h : ℝ) :=
  interp 0 q.fill (fraction P h)

@[instance_reducible] def empty (S : LMS C) : Pad S := ⟨1, 0, 0, by simp⟩

@[instance_reducible] def pair (q r : Pad S) : Pad S :=
  ⟨_, S.mul q.fill r.fill, by
    obtain ⟨b,lo,hi⟩ := q.bound
    obtain ⟨c,lo',hi'⟩ := r.bound
    refine ⟨b+c, ?_⟩
    rw [← S.mul_zero_zero q.row r.row, neg_add, ← S.shift_mul_shift, ← S.shift_mul_shift]
    exact ⟨S.mul_mono lo lo',S.mul_mono hi hi'⟩⟩

lemma point_pair (q r : Pad S) (P : Pool) (h : ℝ) :
    (q.pair r).point P h = S.mul (q.point P h) (r.point P h) := by
  unfold point
  rw [S.mul_interp,S.mul_zero_zero]
  rfl

lemma bounded (q : Pad S) :
    ∃ d, ∀ P h, Theater.Between (q.point P h) d := by
  let := BTMetric.rankCC (S q.row)
  obtain ⟨b,lo,hi⟩ := q.bound
  refine ⟨|b|, fun P h => ⟨?_,?_⟩⟩
  · exact (interp_self ..).ge.trans (BT.interp_mono (shift_le _ (by simp))
      ((shift_mono_right _ (neg_le_neg (le_abs_self _))).trans lo) _)
  · exact (BT.interp_mono (le_shift _ (by simp))
      (hi.trans (shift_mono_right _ (le_abs_self _))) _).trans (interp_self ..).le

lemma tint (q : Pad S) :
    Tint v s (fun x => q.point P (P.H x)) :=
  tint_H _ (q.point P) (fun _ _ a => (v.data a).mark_level _)

end Pad

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
