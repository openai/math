module

public import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.API
import OAI.NumberTheory.Langlands.FlagTransfer
import OAI.NumberTheory.Langlands.EN.DispAlg
import OAI.NumberTheory.Langlands.CapMetric

/-!
# Sensors as barriers

The state is sandwiched (emission order) between two sensor states, a
longitude shift `b` apart. We split off each row marginal, meant in
flag grading (the row label is taken as a **quotient**). This gives a
splitting candidate, a tensor of row states that the full state emits
to, with the same sandwich. Bound their distance by the longitude loss
(`rift`). This applies in particular to motion from a sensor
(`motion`).
-/

open OAI.NumberTheory.Langlands Lab EN

namespace OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.Rift

set_option autoImplicit false

variable {H : Geo finiteKit} {I : Type} [inst : Fintype I] {A : ALab finiteKit}
  {D : I → ALab finiteKit} {p : Parts A.lab (labels D)}

variable (hp : Parts.IsAdd A D p)
include hp

private lemma zip {x y : ∀ i, State H (D i).lab} (h : ∀ i, Emits (D i) (x i) (y i)) :
    Emits A (tensPi p x) (tensPi p y) := by
  classical
  induction I, inst using pivot_induction generalizing A with
  | empty =>
    rw [state_unique p.subsingleton (tensPi p x) 0, state_unique p.subsingleton (tensPi p y) 0]
    exact emits_zero ..
  | pivot I i ih =>
    obtain ⟨C,q,e,r,hq,add⟩ := hp.pivot i
    unfold Emits
    rw [← disp_eq_zero, ← disp_transport _ _ _ (.id _) e e (fun a b => add b a)]
    erw [r.tens, r.tens]
    exact ((h i).prod (ih hq (x := fun j => x j) (y := fun j => y j) (fun j => h j))).disp_zero

private lemma fan {L : Lab finiteKit} {z : State H L} (f : Map L A.lab)
    {x : ∀ i, State H (D i).lab}
    (h : ∀ i, Emit (D i) ⟨_, (p.isMap i).comp f.isMap⟩ z (x i)) :
    Emit A f z (tensPi p x) := by
  classical
  induction I, inst using pivot_induction generalizing A with
  | empty =>
    rw [show f = .const L A.lab (0 : A) from Map.ext (fun _ => p.subsingleton.elim ..)]
    exact emit_zero ..
  | pivot I i ih =>
    obtain ⟨C,q,e,r,hq,add⟩ := hp.pivot i
    let g := Map.mk _ ((p.isMap i).comp f.isMap)
    let k := (Map.snd (D i).lab C.lab).comp (e.toMap.comp f)
    have t (a : L) (b : A) : e (b + (f a : A)) = @Add.add ((D i).prod C) _ (e b) (g.pair k a) := by
      rw [add, show g.pair k a = e (f a) from Prod.ext (r.fst _).symm rfl]
    rw [← disp_eq_zero, ← disp_transport _ ((D i).prod C) _ _ (.refl _) e t, push_refl]
    erw [r.tens]
    refine ((h i).column (ih hq k (x := fun j => x j) (fun j => ?_))).disp_zero
    convert h j using 1
    exact Map.ext (fun _ => r.tail j _)

variable [Control H] [Split H] {l u : I → ℝ} {z : State H A.lab}
variable (cl : Capped A (sensor H p l)) (cu : Capped A (sensor H p u)) (cz : Capped A z)
  (hl : Emits A z (sensor H p l)) (hu : Emits A (sensor H p u) z) (he : Emits A z z)

include cl cu cz hl hu he in
private lemma marginal (i : I) (lu : l i ≤ u i) :
    ∃ y : State H (D i).lab,
      Caps (D i) y (l i) (u i) ∧ Emits (D i) y y ∧ Emit (D i) ⟨_, p.isMap i⟩ z y ∧
      ∀ k, dist (anchor H _ (k i)) y ≤ dist (sensor H p k) z := by
  classical
  obtain ⟨C,q,e,r,-,add⟩ := hp.pivot i
  let B := (D i).prod C
  let F := ALab.Flag.split (D i) C
  have clip (k) : F.quot (push e (sensor H p k)) = anchor H _ (k i) := by
    unfold sensor F
    erw [r.tens]
    rw [ALab.Flag.split_quot, grade_tens]
  have tr {x y : State H A.lab} (m : Emits A x y) : Emits B (push e x) (push e y) :=
    m.transport B _ e e (fun a b => add b a)
  have cz' := cz.push_add B e add
  refine ⟨F.quot (push e z), ⟨lu, ?_, ?_⟩, (F.transfer_id cz' cz').fst.emit (tr he), ?_, ?_⟩
  · have h := (F.transfer_id cz' (cl.push_add B e add)).fst.emit (tr hl)
    rw [clip] at h
    exact h
  · have h := (F.transfer_id (cu.push_add B e add) cz').fst.emit (tr hu)
    rw [clip] at h
    exact h
  · have h := (F.target_quot (.id _) cz' cz').emit (tr he)
    rw [emit_push_iff] at h
    convert h using 1
    exact Map.ext (fun _ => (r.fst _).symm)
  · intro k
    rw [← clip, ← dist_push e (sensor H p k)]
    exact F.dist_quot_le ..

include cl cu cz hl hu he in
private lemma rift {b : ℝ} (hb : 0 ≤ b) (lu : ∀ i, u i = l i + b) :
    ∃ y : ∀ i, State H (D i).lab,
      (∀ i, Caps (D i) (y i) (l i) (u i)) ∧
      dist z (tensPi p y) ^ 2 ≤ b * (lon z - lon (tensPi p y)) ∧
      ∀ i k, dist (anchor H _ (k i)) (y i) ≤ dist (sensor H p k) z := by
  choose y cy ey oy dy using (fun i => marginal hp cl cu cz hl hu he i
    (by rw [lu]; exact le_add_of_nonneg_right hb))
  refine ⟨y, cy, Emits.dist_sq_le (fan hp (.id _) oy) hb ?_ (zip hp ey).isEven, dy⟩
  have lo : Emits A (tensPi p y) (sensor H p l) := zip hp (fun i => (cy i).low.emit)
  have hi := hu.warm (-b)
  have eq : warm (sensor H p u) (-b) = sensor H p l := by
    simp only [sensor, warm_tensPi, warm_anchor, lu, add_neg_cancel_right]
  rw [eq] at hi
  exact Emits.trans lo hi

public lemma motion {T s : ℝ} {h : I → ℝ} {x : State H A.lab}
    (cx : Caps A x 0 T) (ex : Emits A x x) (hh : h ∈ hBox I T) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    let z := interp (sensor H p h) x s
    let l := fun i => (1-s) * h i
    ∃ y : ∀ i, State H (D i).lab,
      (∀ i, Caps (D i) (y i) (l i) (l i + s*T)) ∧
      dist z (tensPi p y) ^ 2 ≤ s*T * (lon z - lon (tensPi p y)) ∧
      ∀ i k, dist (anchor H _ (k i)) (y i) ≤ dist (sensor H p k) z := by
  intro z l
  have C : Capped A (sensor H p h) := (caps_tensPi hp cx.le
    (fun i => (caps_anchor ..).mono (hh i).1 (hh i).2)).capped
  have E : Emits A (sensor H p h) (sensor H p h) := zip hp (fun _ => emits_anchor _ _ le_rfl)
  have eq (t : ℝ) :
      sensor H p (fun i => l i + s*t) = interp (sensor H p h) (anchor H _ t) s := by
    rw [← tensPi_anchor p]
    simp only [sensor, l, interp_tensPi, interp_anchor _ _ _ _ hs hs']
  have eq0 := eq 0
  simp only [mul_zero, add_zero] at eq0
  refine rift hp ?_ ?_ (C.interp cx.capped s) ?_ ?_ (E.interp ex s) (mul_nonneg hs cx.le)
    (fun _ => rfl)
  · rw [eq0]; exact C.interp (caps_anchor ..).capped _
  · rw [eq]; exact C.interp (caps_anchor ..).capped _
  · rw [eq0]; exact E.interp cx.low.emit _
  · rw [eq]; exact E.interp cx.high.emit _

end OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.Rift
