module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Cross
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Shunting

import OAI.NumberTheory.Langlands.LatticeModifications.Trace
import OAI.NumberTheory.Langlands.LatticeModifications.Step.Reverse
import OAI.NumberTheory.Langlands.LatticeModifications.Step.PitchShift
import OAI.NumberTheory.Langlands.LatticeModifications.TagsColumns

/-!
# Shunting through rotations

Roll one leg. The new spur just prepends one stroke—the old rotated-from
leg when rolling forward, the reverse new leg when rolling backward.
Thus the port (including its cost and length controls) doesn't change.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale
open _root_.OAI.NumberTheory.Langlands.Witt

variable {p : Nat.Primes} {D : Type}

section Stroke
variable {E : Type} {n : ℕ} (τ : E ≃ E) (k : ℤ)
  {P r : ℝ} {X : Sheet p} {f : X.Pt → D} {a : Stroke p n E D}

namespace Stroke

private def roll (a : Stroke p n E D) : Stroke p n E D :=
  ⟨a.step.map τ,a.tag.F k, fun d => (a.src d).merF τ k,fun d => (a.dst d).merF τ k,
    fun d => Gauge.merF τ k (a.mer d)⟩

private def rev (a : Stroke p n E D) : Stroke p n E D :=
  ⟨a.step.rev,a.tag,a.dst,a.src,fun d => a.mer d * a.step.diag a.tag.merZ⟩

private lemma Good.roll (h : a.Good P) : (a.roll τ k).Good ((p.val : ℝ)^k * P) :=
  ⟨fun d => (h.modifies d).merF ..,fun d => (h.clean d).merF ..,fun d => (h.renders d).merF ..⟩

private lemma Good.rev (h : a.Good P) : a.rev.Good P :=
  ⟨fun d => (h.modifies d).rev,fun d => (add_zero P ▸ (h.clean d).mul (Gauge.clean_diag ..)),
    fun d => (h.renders d).rev⟩

private def Any (a : Stroke p n E D) (X : Sheet p) P r f :=
  ∃ v, a.Trace X P r f v

private lemma any_of (g : X.Pt → Mer p n E) (hg : X.Analytic g)
    (h : ∀ z, (g z).Clean P ∧ a.step.Renders a.tag (g z) (a.src (f z)) (a.dst (f z)) ∧
      a.step.Twin a.tag (a.mer (f z)) (g z) r) :
    a.Any X P r f :=
  ⟨fun z => a.step.voltage a.tag (g z) - a.voltage (f z), g,hg,
    fun z => ⟨(h z).1,(h z).2.1,(h z).2.2,(add_sub_cancel ..).symm⟩⟩

private lemma Any.mono {Q r'} (h : a.Any X P r f) (hp : P ≤ Q) (hr : r ≤ r') :
    a.Any X Q r' f := Exists.imp (fun _ hv => hv.mono hp hr) h

private lemma Any.rev (h : a.Any X P r f) : a.rev.Any X P r f := by
  obtain ⟨_,g,hg,e⟩ := h
  refine any_of _ (hg.product (Sheet.constMic (a.step.diag a.tag.merZ))) (fun z =>
    ⟨?_,(e z).2.1.rev,(e z).2.2.1.rev⟩)
  simpa using (e z).1.mul (Gauge.clean_diag a.step a.tag)

private lemma Any.roll (h : a.Any X P r f) :
    (a.roll τ k).Any X ((p.val : ℝ)^k * P) ((p.val : ℝ)^k * r) f := by
  obtain ⟨_,g,⟨m,hm⟩,e⟩ := h
  refine any_of (fun z => Gauge.merF τ k (g z)) ⟨Gauge.merF τ k m,fun z => ?_⟩ ?_
  · beta_reduce; rw [← hm]; exact Gauge.map_merF ..
  · exact fun z => ⟨(e z).1.merF ..,(e z).2.1.merF ..,(e z).2.2.1.merF ..⟩

end Stroke
end Stroke

namespace Transit
open FieldSetup.Scope.Quake Canopy Exchange

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {q q' : l.Quake} {s t : Bool}
  {x : D → q.String s} {y : D → q'.String t} {i : S.Leg}

private abbrev endpt (x : D → q.String s) d := (x d).lat (Fin.last _)

/-- Coordinates of a roll expressed uniformly (forward or backward). -/
private structure Motion (i : S.Leg) (τ : S.Emb ≃ S.Emb) (k : ℤ)
    (x : D → q.String s) (y : D → q'.String t) : Prop where
  small : (p.val : ℝ)^k ≤ p.val
  step : q'.shape.step i = (q.shape.step i).map τ
  tag : q'.tag (.inl i) = (q.tag (.inl i)).F k
  src d : inlet (y d) i = (inlet (x d) i).merF τ k
  dst d : outlet (y d) i = (outlet (x d) i).merF τ k
  rest (j) : j ≠ i → q'.shape.step j = q.shape.step j ∧
    q'.tag (.inl j) = q.tag (.inl j) ∧
    (∀ d, inlet (y d) j = inlet (x d) j) ∧ (∀ d, outlet (y d) j = outlet (x d) j)
  aux d j : (y d).aux j = (x d).aux j
  aux_tag j : q'.tag (.inr j) = q.tag (.inr j)
  tip :
    (∀ d, inlet (x d) i = endpt y d ∧ outlet (x d) i = endpt x d) ∨
    (∀ d, inlet (y d) i = endpt x d ∧ outlet (y d) i = endpt y d)

private lemma roll_shunt (u : ℝ) {τ : S.Emb ≃ S.Emb} {k : ℤ}
    (h : Motion i τ k x y) :
    Shunt x y p.val u := by
  intro P hp n c hc
  let Q := (p.val : ℝ) * max P u
  have hp1 : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
  have g : P ≤ Q :=
    (le_max_left ..).trans (le_mul_of_one_le_left (by positivity) hp1)
  have g' : (p.val : ℝ)^k * P ≤ Q :=
    mul_le_mul h.small (le_max_left ..) hp (by positivity)

  let ready (a : Stroke p S.n S.Emb D) :=
    a.Good Q ∧ ∀ (X : Sheet p) (r : ℝ), 0 ≤ r → ∀ N f ξ, c.Accent X P r N f ξ →
      a.Any X Q (p.val * r) f
  have rOld j : ready (c.ray j) :=
    ⟨(hc.ray j).mono g,fun _ _ hr _ _ _ hx =>
      ⟨_,(hx.ray j).mono g (le_mul_of_one_le_left hr hp1)⟩⟩
  have rNew : ready ((c.ray i).roll τ k) := by
    refine ⟨((hc.ray i).roll τ k).mono g', ?_⟩
    intro X r hr N f ξ hx
    have hh : (c.ray i).Any X P r f := ⟨_,hx.ray i⟩
    exact (hh.roll τ k).mono g' (mul_le_mul_of_nonneg_right h.small hr)
  have legs j : ∃ m, ready (beam y j m) := by
    by_cases e : j = i
    · subst j
      refine ⟨((c.ray i).roll τ k).mer,?_⟩
      unfold beam
      rw [h.step,h.tag,funext h.src,funext h.dst]
      exact rNew
    · obtain ⟨a,b,d,e⟩ := h.rest j e
      refine ⟨(c.ray j).mer,?_⟩
      unfold beam
      rw [a,b,funext d,funext e]
      exact rOld j
  choose m hm using legs
  have stem : ∃ a, ready a ∧ a.src = endpt y ∧ a.dst = endpt x := by
    rcases h.tip with t | t
    · exact ⟨_,rOld i,funext (fun d => (t d).1),funext (fun d => (t d).2)⟩
    · refine ⟨(beam y i (m i)).rev, ⟨(hm i).1.rev,?_⟩,
        funext (fun d => (t d).2),funext (fun d => (t d).1)⟩
      exact fun _ _ hr _ _ _ hx => ((hm i).2 _ _ hr _ _ _ hx).rev
  obtain ⟨a,ha,h₁,h₂⟩ := stem
  obtain ⟨b,ray,aux,spur,port⟩ := c.repack m h.aux h.aux_tag (a::c.spur)
  have rm j : ready (b.ray j) := (ray j).symm ▸ hm j
  refine ⟨b,⟨faces_good (fun j => (rm j).1) (fun j => ?_),?_,?_,?_⟩,?_⟩
  · rw [aux]; exact (hc.face _).mono g
  · rw [spur,List.forall_mem_cons]; exact ⟨ha.1,fun _ hd => (hc.spur _ hd).mono g⟩
  · rw [spur,port,Walk,h₂]
    exact ⟨h₁.symm,hc.walk⟩
  · rw [spur,List.length_cons]
    exact add_le_add hc.bound p.property.one_lt.le
  intro X r hr N f ξ hx
  have lr := le_mul_of_one_le_left hr.1 hp1
  refine exists_accent (fun j => (rm j).2 _ _ hr.1 _ _ _ hx) (fun j => ?_) ?_ ?_
  · rw [aux]
    exact ⟨_,(hx.face _).mono g lr⟩
  · rw [spur,List.forall_mem_cons]
    exact ⟨ha.2 _ _ hr.1 _ _ _ hx, fun _ hd => (hx.spur _ hd).imp (fun _ ht => ht.mono g lr)⟩
  · rw [port]; exact hx.arrival.mono lr le_rfl

private lemma twist_roll (q : l.Quake) (s) (L) :
    (q.tags s).twist L = L.merF l.perm 1 ∧
      ((q.tags s).twist L).merF l.perm.symm (-1) = L := by
  induction L using Coset.inductionOn with | mk z =>
    rw [Tags.twist_mk,Coset.merF_mk,Coset.merF_mk]
    constructor
    · rw [Gauge.intF,zpow_one]; rfl
    · have h := Gauge.wind_unwind l.perm Frame.frob 1 z
      rw [Gauge.wind_one,Gauge.wind,zpow_neg,zpow_one] at h
      exact congrArg (Coset.mk _) h

lemma shunt_rotation (u : ℝ) (h : Rotate i q s q' t)
    (e : ∀ d, Rolls i (x d) (y d)) :
    Shunt x y p.val u ∧ Shunt y x p.val u := by
  have tip d : inlet (x d) i = endpt y d ∧ outlet (x d) i = endpt x d :=
    ⟨h.tip (e d),by rw [outlet,h.coords.1]⟩
  constructor
  · apply roll_shunt (i := i) (τ := l.perm) (k := 1) u
    exact ⟨by simp, h.shape.step_i,h.tag_i,
      fun d => (e d).prev_i.trans (twist_roll ..).1,
      fun d => (e d).post_i.trans (twist_roll ..).1,
      fun j hj => ⟨h.shape.step_leg j hj,h.tag_leg j hj,
        fun d => (e d).prev_leg j hj,fun d => (e d).post_leg j hj⟩,
      fun d => (e d).aux, h.tag_aux,.inl tip⟩
  · apply roll_shunt (i := i) (τ := l.perm.symm) (k := -1) u
    refine ⟨?_,?_,?_,fun d => ?_,fun d => ?_,
      fun j hj => ⟨(h.shape.step_leg j hj).symm,(h.tag_leg j hj).symm,
        fun d => ((e d).prev_leg j hj).symm,fun d => ((e d).post_leg j hj).symm⟩,
      fun d j => ((e d).aux j).symm, fun j => (h.tag_aux j).symm,.inr tip⟩
    · have hp : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
      rw [zpow_neg,zpow_one]
      exact (inv_le_one_of_one_le₀ hp).trans hp
    · rw [h.shape.step_i]
      ext <;> simp
    · rw [h.tag_i,← Tag.F_add,neg_add_cancel,Tag.F_zero]
    · rw [(e d).prev_i]
      exact (twist_roll ..).2.symm
    · rw [(e d).post_i]
      exact (twist_roll ..).2.symm

variable [SwapAPI]

lemma across {u : ℝ} (h : q.Cross u) (hc : q.Complete) (t : Bool) :
    Shunt x (fun d => hc.through s t (x d)) 5 u := by
  have hu : 0 ≤ u := by
    obtain ⟨_,_,_,b,_,hb⟩ := h
    exact (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) b.property)).trans hb
  let z d := hc.unify s (x d)
  have hx : lines z s = x := funext fun _ => hc.unify_string ..
  change Shunt x (lines z t) _ _
  rw [← hx]
  rcases show t = s ∨ t = (!s) by cases s <;> cases t <;> simp with rfl|rfl
  · exact (Shunt.refl ..).mono (by decide) le_rfl
  exact (relay ⟨hu,.inr h⟩ z).shunt

theorem prove_shunting : ShuntingAPI := by
  refine shunting_of_strand ?_
  intro F _ _ S p l
  refine ⟨p.val + 5,?_⟩
  intro c q r s t f hf D x
  cases hf with
  | same h =>
    exact ((Echo.same h (fun d => h.ident_equiv (x d))).relay c).shunt.mono (by omega) le_rfl
  | forward h =>
    exact (shunt_rotation c h (fun d => h.rolls_equiv (x d))).1.mono (by omega) le_rfl
  | backward h =>
    exact (shunt_rotation c h (x := fun d => h.equiv.symm (x d)) (y := x) (fun d => by
      simpa using h.rolls_equiv (h.equiv.symm (x d)))).2.mono (by omega) le_rfl
  | cross h hc =>
    exact (across h hc t).mono (by omega) le_rfl

end Transit
end OAI.NumberTheory.Langlands.LatticeModifications.Gale
