module

public import OAI.NumberTheory.Langlands.LatticeModifications.DataBox
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Stroke
import OAI.NumberTheory.Langlands.LatticeModifications.CompleteDepth.Fixed

/-!
# Lifting boxes to cell coordinates

Single step: `Step.exists_stroke` assigns to each incoming frame the
chosen coordinate (at this step) and the output frame; the latter is
Lipschitz. Thus travel around the loop is a contraction at the cut
(one Frobenius). Fixed point gives compatible frames, hence the desired
perturbation.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Gauge Profile

variable {n : ℕ} {E A R : Type} [CommRing A] [CommRing R] [Algebra A R]
variable {I : ℝ → Ideal R} {p : ℝ}

local notation "ι" => algebraMap A R

namespace Coset

/-- Contraction on a box of frames for a fixed lattice; parameterize the
frames via integral change of basis to apply completeness in `A`. -/
lemma fixed (h : CompleteDepth (fun t => (I t).comap ι)) (hp : 1 < p)
    {s : ℝ} (hs : 0 < s) {x : Gauge n E R} {L : Coset n E A R}
    (hx : Close (I s) (mk A x) L)
    (f : Gauge n E R → Gauge n E R)
    (stay : ∀ y, mk A y = L → Congr (I s) x y →
      mk A (f y) = L ∧ Congr (I s) x (f y))
    (lip : ∀ y z, mk A y = L → Congr (I s) x y → mk A z = L → Congr (I s) x z →
      ∀ t, s ≤ t → Congr (I t) y z → Congr (I (p*t)) (f y) (f z)) :
    ∃ y, mk A y = L ∧ Congr (I s) x y ∧ f y = y := by
  obtain ⟨w, ew, cw⟩ := hx.frame
  let g (a : Gauge n E A) := w * Gauge.map ι a
  have eg a : mk A (g a) = L := (mk_mul_map ..).trans ew
  have g1 : g 1 = w := by simp [g]
  have bridge (a b) (t) : Congr ((I t).comap ι) a b ↔ Congr (I t) (g a) (g b) := by
    rw [← congr_map]
    unfold Congr g
    rw [map_mul, map_mul, mul_right_inj]
  have cg (a) (ha : Congr ((I s).comap ι) a 1) : Congr (I s) x (g a) :=
    cw.trans (g1 ▸ (bridge 1 a s).mp ha.symm)
  have lift (a) (ha : Congr ((I s).comap ι) a 1) : ∃ b, g b = f (g a) :=
    mk_eq_mk.mp (ew.trans (stay _ (eg a) (cg a ha)).1.symm)
  choose! F hF using lift
  obtain ⟨a, ⟨ha,e⟩, _⟩ := h.fixed hp hs F 1 (by
    rw [bridge, hF 1 (by rfl), g1]
    exact (stay w ew cw).2.symm.trans cw) (by
      intro a b ha hb t ht c
      rw [bridge, hF a ha, hF b hb]
      exact lip _ _ (eg a) (cg a ha) (eg b) (cg b hb) _ ht ((bridge ..).mp c))
  exact ⟨_, eg a, cg a ha, by rw [← hF a ha, e]⟩

end Coset

namespace Tags.Framed

variable {P : Profile n E} {D : Tags P A R}
variable {d : P.BoxIdx → ℝ} (h : D.BoxOK I p) (hd : Native p d)
variable (x : D.Framed) (y : D.String)

@[expose] def nextFrame (i : P.Panel)
    (a : (P.step i).UpperIdx → A) (g : Gauge (P.size i) (P.Factors i) R) :=
  (P.step i).stroke (D.z i) (g * Gauge.map ι (x.data.before i)) a

lemma next_zero (i : P.Panel) : x.nextFrame i 0 (x.prev i) = x.post i := by
  rw [nextFrame, Step.stroke, Step.upper_zero, map_one, mul_one]
  exact (x.post_eq _).symm

include h hd

private lemma choose_step (hy : String.Box I d x.string y) (i : P.Panel) :
    let ii := I (d (P.outIdx i))
    let OK (g) := Coset.mk A g = y.prev i ∧ Congr ii (x.prev i) g
    ∃ f : Gauge (P.size i) (P.Factors i) R → (P.step i).UpperIdx → A,
      (∀ g, OK g →
        (∀ k, f g k ∈ ii.comap ι) ∧
        Coset.mk A (x.nextFrame i (f g) g) = y.post i ∧
        Congr ii (x.post i) (x.nextFrame i (f g) g)) ∧
      (∀ g g', OK g → OK g' → ∀ J, Congr J g g' →
        Congr J (x.nextFrame i (f g) g) (x.nextFrame i (f g') g')) := by
  intro ii OK
  let b := Gauge.map ι (x.data.before i)
  have c : Coset.Close ii (Coset.mk A (x.prev i * b)) (y.prev i) := by
    rw [Coset.mk_mul_map, ← string_prev]
    cases i with
    | inl i => exact (hy.lat _).mono (h.anti (hd.leg i))
    | inr => exact .refl ..
  have c' : Coset.Close ii (Coset.mk A (x.nextFrame i 0 (x.prev i))) (y.post i) := by
    rw [next_zero, ← string_post]; exact hy.post _
  obtain ⟨f,hf,lip⟩ := (P.step i).exists_stroke (D.z_val i).symm (h.jac (hd.pos _))
    (y.modifies i) c c'
  have e (g) (o : OK g) : Coset.mk A (g*b) = y.prev i := (Coset.mk_mul_map ..).trans o.1
  have d₂ (g) (o : OK g) : Congr ii (x.prev i * b) (g*b) := o.2.mul (.refl ..)
  refine ⟨fun g => f (g*b), ?_, ?_⟩
  · intro g o
    obtain ⟨m,e'⟩ := hf (g*b) (e g o) (d₂ g o)
    refine ⟨by simpa using m, e', ?_⟩
    rw [← next_zero]
    exact ((P.step i).congr_stroke (d₂ g o).symm m).symm
  · intro g g' o o' J c
    have cg := c.mul (.refl _ b)
    exact (P.step i).congr_stroke cg
      (lip _ _ (e g o) (d₂ g o) (e g' o') (d₂ g' o') J cg)

lemma exists_perturb (hy : String.Box I d x.string y) :
    ∃ z, InBox (fun t => (I t).comap ι) d z ∧ (x.perturb I z).string = y := by
  choose a ha lip using (choose_step h hd x y hy)
  let next i g := x.nextFrame i (a i g) g
  let l : P.Vertex := Fin.last _
  let s := d (.inl l)
  let path (c : Gauge n E R) : P.Vertex → Gauge n E R :=
    Fin.induction (D.F c) (fun i => next (.inl i))
  have step c (i : P.Leg) : path c i.succ = next (.inl i) (path c i.castSucc) :=
    Fin.induction_succ .. 
  let cut (c : Gauge n E R) := Coset.mk A c = y.lat l ∧ Congr (I s) x.close c
  have good c (hc : cut c) (j : P.Vertex) :
      Coset.mk A (path c j) = y.lat j ∧ Congr (I (d (.inl j))) (x.latFrame j) (path c j) := by
    induction j using Fin.induction with
    | zero =>
      rw [latFrame_zero, y.start, ← hc.1]
      exact ⟨rfl, (h.toDepthOK.F_congr (hd.pos _) hc.2).mono (h.anti hd.cut)⟩
    | succ i ih =>
      rw [step]
      exact (ha (.inl i) _ ⟨ih.1, ih.2.mono (h.anti (hd.leg i))⟩).2
  have ok c (hc : cut c) (i : P.Leg) :=
    And.intro (good c hc i.castSucc).1 ((good c hc i.castSucc).2.mono (h.anti (hd.leg i)))
  let r := Gauge.map ι x.data.last
  let F c := path c l * r
  have fixed : ∃ c, Coset.mk A c = y.lat l ∧ Congr (I s) x.close c ∧ F c = c := by
    refine Coset.fixed h.base h.one_lt (hd.pos _) ?_ F ?_ ?_
    · rw [mk_close]; exact hy.lat _
    · intro c e g
      have hc := good c ⟨e,g⟩ l
      rw [x.close_eq]
      exact ⟨(Coset.mk_mul_map ..).trans hc.1, hc.2.mul (.refl ..)⟩
    · intro c c' e g e' g' t ht eq
      have cp (j : P.Vertex) : Congr (I (p*t)) (path c j) (path c' j) := by
        induction j using Fin.induction with
        | zero => exact h.toDepthOK.F_congr ((hd.pos _).trans_le ht) eq
        | succ i ih =>
          rw [step, step]
          exact lip (.inl i) _ _ (ok c ⟨e,g⟩ i) (ok c' ⟨e',g'⟩ i) _ ih
      exact (cp l).mul (.refl ..)
  obtain ⟨c,ec,gc,hc⟩ := fixed
  let pre : (i : P.Panel) → Gauge (P.size i) (P.Factors i) R
    | .inl i => path c i.castSucc
    | .inr _ => 1
  have final (i : P.Panel) := ha i (pre i) (by
    cases i with
    | inl i => exact ok c ⟨ec,gc⟩ i
    | inr => exact ⟨rfl, by rfl⟩)
  let z : P.SliceIdx → A := fun k => a k.1 (pre k.1) k.2
  refine ⟨z, fun k => (final k.1).1 _, ?_⟩
  have move i : pre i * Gauge.map ι ((x.data.shift z).before i) *
      (P.step i).diag (D.z i) = next i (pre i) := by
    rw [VertexData.before_shift, map_mul, ← mul_assoc]
    rfl
  obtain ⟨w,ew,cw,pw⟩ := exists_framed (D := D) (x.data.shift z) c (path c) rfl
    (fun i => (step c i).trans (move (.inl i)).symm) hc.symm
  have near : Near I x w := ⟨s, hd.pos _, by rw [cw]; exact gc⟩
  rw [Near.perturb_eq h.toDepthOK near ew]
  refine String.ext (funext (fun j => ?_)) (funext (fun i => ?_))
  · rw [string_lat, pw]; exact (good c ⟨ec,gc⟩ j).1
  · rw [string_aux, auxFrame_eq, ew]
    have aux := move (.inr i)
    rw [show pre (.inr i) = 1 from rfl, one_mul] at aux
    rw [aux]
    exact (final (.inr i)).2.1

theorem box_iff :
    String.Box I d x.string y ↔
      ∃ z, InBox (fun t => (I t).comap ι) d z ∧ (x.perturb I z).string = y := by
  refine ⟨exists_perturb h hd x y, ?_⟩
  rintro ⟨z,hz,rfl⟩
  exact (perturb_box h.toDepthOK hd x hz).string h.toDepthOK hd

end Tags.Framed
end OAI.NumberTheory.Langlands.LatticeModifications
