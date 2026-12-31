module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Recoil
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MerActor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Concert
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BeatLang

/-!
# Meromorphic spot calculation

After a meromorphic transported pair is expressed in an actual central
frame, its increment matrix gives integral recoil there. Thus the site it
defines admits an actual cable with the expected vector to high precision.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene Profile Gauge Step _root_.OAI.NumberTheory.Langlands.Witt
open scoped Matrix

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
variable {f : Fan S} {e : Season f F}
variable {T : Trait S} {N : Precision S}

def ε (F : FieldOver R.toGround) : F.osc.WB →+* F.K :=
  WittVector.constantCoeff.comp WB.witt

lemma norm_ε_le (v : F.osc.WB) : ‖ε F v‖ ≤ ‖v‖ := by
  have h := WB.norm_digit_le v 0
  rwa [← WB.digit_witt,WittVector.digit_zero_eq] at h

lemma ε_of (v : F.W) : ε F (WB.of v) = WittVector.constantCoeff v := by
  rw [ε,RingHom.comp_apply,WB.witt_of]; simp

def merTooth (e : Season f F) (i : S.Panel) : F.osc.WB :=
  WB.of (WittVector.teichmuller R.p (tooth e i))

def spoke (e : Season f F) (v : S.Rung → F.osc.WB) (i : S.Panel) : EGauge i F.osc.WB :=
  (edge i).upper (merTooth e i • row v i)

section

variable {n : ℕ} {E A : Type} [NormedCommRing A]
    (s : Step n E) {r : ℝ}

lemma off_pole {v : s.UpperIdx → A} (h : ∀ j, ‖v j‖ ≤ Real.exp r) :
    (s.off v).Pole r := by
  intro e i j; simp only [off, Matrix.of_apply]; split
  · exact h _
  · rw [norm_zero]; positivity

def impactM (a : Gauge n E A) (v : s.UpperIdx → A) :=
  matrix a * s.off v * matrix a⁻¹

lemma impact_upper (a : Gauge n E A) (v : s.UpperIdx → A) (b : A) :
    matrix (a * s.upper (b • v) * a⁻¹) = 1 + b • impactM s a v := by
  rw [map_mul,map_mul,matrix_upper,mul_add,mul_one,add_mul,matrix_mul_matrix_inv,
    off_scale,mul_smul_comm,smul_mul_assoc]
  rfl

lemma impact_sq (a : Gauge n E A) (v : s.UpperIdx → A) :
    impactM s a v * impactM s a v = 0 := by
  unfold impactM
  simp only [← mul_assoc]
  rw [mul_assoc (matrix a * s.off v), ← map_mul, inv_mul_cancel, map_one,mul_one,
    mul_assoc (matrix a),off_mul_off,mul_zero,zero_mul]

lemma impact_pole [IsUltrametricDist A]
    {a : Gauge n E A} (hp : a.Pole r) {v : s.UpperIdx → A}
    (hv : ∀ j, ‖v j‖ ≤ Real.exp (-(2*r))) :
    (impactM s a v).Pole 0 :=
  ((hp.1.mul (off_pole _ hv)).mul hp.2).mono (by linarith)

lemma norm_rim [IsUltrametricDist A] {a : Gauge n E A} (hp : a.Pole r)
    {v : s.UpperIdx → A} {d} (hv : ∀ j, ‖v j‖ ≤ Real.exp d) (j) :
    ‖(s.rim a *ᵥ v) j‖ ≤ Real.exp (2*r+d) := by
  rw [rim_vec, show 2*r+d = r+d+r by ring]
  exact ((hp.1.mul (off_pole _ hv)).mul hp.2) s.factor j.1 j.2

end

lemma map_smul_m {n : ℕ} {E A B : Type} [CommRing A] [CommRing B]
    (p : A →+* B) (a : A) (M : MatFamily n E A) :
    MatFamily.map p (a • M) = p a • MatFamily.map p M := by
  ext e i j; exact map_mul p a (M e i j)

private lemma recoil_spoke (i : S.Panel) {a : EGauge i F.osc.WB} {v : S.Rung → F.osc.WB}
    {r : ℝ} (hp : a.Pole r) (hv : ∀ j, ‖v j‖ ≤ Real.exp (-(2*r))) :
    ∃ (w : EGauge i F.W) (M : EMatrix i F.W),
      matrix w = 1 + WittVector.teichmuller R.p (tooth e i) • M ∧
      Gauge.map WB.of w = a * spoke e v i * a⁻¹ ∧
      ∀ j, ((WittVector.constantCoeff ((edge i).rimPart M j) : unitBall F.K) : F.K) =
        ((edge i).rim (Gauge.map (ε F) a) *ᵥ row (ε F ∘ v) i) j := by
  let s := edge i
  let b := WittVector.teichmuller R.p (tooth e i)
  let m := impactM s a (row v i)
  have p : m.Pole 0 := impact_pole _ hp (fun j => hv _)
  choose ms hm using fun f i j => (WB.norm_le_one_iff _).mp
    ((p f i j).trans (Real.exp_zero.le))
  let M : EMatrix i F.W := fun f => Matrix.of (ms f)
  have eq : MatFamily.map WB.of M = m := funext fun _ => Matrix.ext fun _ _ => hm ..
  have sq : M * M = 0 := MatFamily.map_injective WB.of_injective
    (by rw [map_mul,map_zero,eq]; exact impact_sq ..)
  refine ⟨Gauge.ofMatrix (1 + b • M) (1 - b • M) ?_ ?_, M, rfl, ?_, ?_⟩
  · rw [mul_sub,mul_one,add_mul,one_mul,smul_mul_assoc,mul_smul_comm,sq,
      smul_zero,smul_zero,add_zero,add_sub_cancel_right]
  · rw [sub_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,sq,
      smul_zero,smul_zero,add_zero,add_sub_cancel_right]
  · apply Gauge.matrix_injective
    rewrite [spoke,impact_upper,matrix_map,matrix_ofMatrix,map_add,map_one,map_smul_m,eq]
    rfl
  · intro j
    rw [← ε_of]
    have ej : WB.of (s.rimPart M j) = (s.rim a *ᵥ row v i) j := by
      rw [rim_vec]
      exact congrArg (fun m => s.rimPart m j) eq
    rw [ej,RingHom.map_mulVec,map_rim]; rfl

structure Strike (e : Season f F) (x y : e.C.MerTune F.osc) (v : S.Rung → F.osc.WB) : Prop where
  before (i : S.Panel) :
    (y i.1).data.before i.2 = (x i.1).data.before i.2 * spoke e v i
  last (p) : (y p).data.last = (x p).data.last
  touch : x.Touch y

section

variable {x y : e.C.MerTune F.osc} {a : S.Changes F.osc.WB}
variable {v : S.Rung → F.osc.WB}

lemma Strike.moved {u : e.C.MerTune F.osc}
    (hm : Strike e x y v) (k : x.Transfer u a) :
    ∃ w, y.Transfer w a ∧ u.Touch w ∧
      (∀ i : S.Panel, (w i.1).data.before i.2 = (u i.1).data.before i.2 *
        (socket a i * spoke e v i * (socket a i)⁻¹)) ∧
      ∀ p, (w p).data.last = (u p).data.last := by
  let w : e.C.MerTune F.osc := fun p =>
    Tags.Framed.act (D := e.C.merTags F.osc p) (k.fit.actor p) (y p)
  refine ⟨w,⟨k.fit,fun _ => rfl⟩,?_,?_,?_⟩
  · intro p
    obtain ⟨s,hs,b⟩ := hm.touch p
    refine ⟨s,hs,?_⟩
    change ((u p).close).Beat (w p).close _
    rewrite [← k.act]
    exact b.mul_right _
  · intro i
    unfold w
    rewrite [← k.act, Tags.Framed.data_act, Tags.Framed.data_act,
      Actors.before_act,Actors.before_act,hm.before i]
    simp only [mul_assoc]
    rw [show socket a i = Edge.src ((k.fit.actor i.1).edge i.2) from rfl,inv_mul_cancel_left]
  · intro p
    unfold w
    rewrite [← k.act, Tags.Framed.data_act, Tags.Framed.data_act,
      Actors.last_act,Actors.last_act,hm.last]
    rfl

end

lemma touch_mer {C : Scene S F} {x y : C.Tune F.osc} {d : S.Depths}
    (hd : d.Native) (h : Tune.Near d x y) : x.mer.Touch y.mer := by
  intro i
  refine ⟨d i (.inl (Fin.last _)), (hd i).pos _, ?_⟩
  rewrite [Tune.close_mer,Tune.close_mer]
  exact ((congr_depth_iff_mer _ _).mp (h.close i)).beat
    (pole_mf_of _) ((hd i).pos _).le (add_zero _).le

lemma mer_eq {C : Scene S F} {x y : C.Tune F.osc} {w : C.MerTune F.osc} {d : S.Depths}
    (hd : d.Native) (h : Tune.Near d x y) (t : x.mer.Touch w)
    (u : (i : S.Panel) → EGauge i F.W)
    (ky : ∀ i : S.Panel, (y i.1).data.before i.2 = (x i.1).data.before i.2 * u i)
    (ly : ∀ p, (y p).data.last = (x p).data.last)
    (kw : ∀ i : S.Panel, (w i.1).data.before i.2 = (x.mer i.1).data.before i.2 * Gauge.map WB.of (u i))
    (lw : ∀ p, (w p).data.last = (x.mer p).data.last) :
    w = y.mer := by
  refine (t.symm.trans (touch_mer hd h)).rigid (funext fun p => VertexData.ext ?_ ?_)
  · intro j
    refine (kw ⟨p,j⟩).trans ?_
    change Gauge.map WB.of ((x p).data.before j) * _ = Gauge.map WB.of ((y p).data.before j)
    rw [← map_mul]; exact congrArg _ (ky ⟨p,j⟩).symm
  · exact (lw _).trans (congrArg (Gauge.map WB.of) (ly _).symm)

variable (h : e.Active T N)
include h

private lemma kick_site (x : e.C.Tune F.osc)
    {u : (i : S.Panel) → EGauge i F.W} {M : (i : S.Panel) → EMatrix i F.W}
    (m : ∀ i, matrix (u i) = 1 + WittVector.teichmuller R.p (tooth e i) • M i) :
    ∃ y : e.C.Tune F.osc, Tune.Near (gate e) x y ∧
      (∀ i : S.Panel, (y i.1).data.before i.2 = (x i.1).data.before i.2 * u i) ∧
      ∀ p, (y p).data.last = (x p).data.last := by
  let d : S.Matrices F.W :=
    fun p => (fun j => (x p).data.before j * u ⟨p,j⟩, (x p).data.last)
  have k : Matrices.Near F.osc (gate e) x.data d := by
    refine fun p => ⟨fun j => ?_,.refl ..⟩
    apply Congr.symm
    change Congr _ ((x p).data.before j * u ⟨p,j⟩) ((x p).data.before j)
    nth_rw 2 [← mul_one ((x p).data.before j)]
    refine Congr.mul (.refl ..) ?_
    rw [congr_iff]
    intro f i l
    erw [m ⟨p,j⟩,map_one,Pi.add_apply,Matrix.add_apply,add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _
      (F.osc.teich_mem_bracket.mpr ((h.dial p).norm j).le)
  obtain ⟨z,hz⟩ := Tune.move_spec (gate_native h) k
  refine ⟨_,z,fun i => ?_,fun p => ?_⟩
  · exact congrArg (fun x => (x i.1).before i.2) hz
  · exact congrArg (fun x => (x p).last) hz

lemma impact (hc : BoxReady e.C)
    {x y : e.C.MerTune F.osc} {a : S.Changes F.osc.WB}
    {z : S.Rung → F.K} {v : S.Rung → F.osc.WB} {r : ℝ}
    (hm : Strike e x y v)
    {u : e.C.Framed} (k : x.Transfer (Tune.ofFramed u).mer a)
    (hp : a.Pole r) (hr : 4*r ≤ e.L)
    (hv : ∀ j, ‖v j‖ ≤ Real.exp (-(2*r)))
    (hz : ∀ j, ‖ε F (v j) - z j‖ ≤ ‖e.t‖) :
    ∃ q : Cable S F,
      (∀ p, (y p).string = ((Tune.ofFramed (sat e u q)).mer p).string) ∧
      (∀ i j, ‖((row (zeroeth q) i j : unitBall F.K) : F.K) -
        (((edge i).rim (Gauge.map (ε F) (socket a i))) *ᵥ row z i) j‖ ≤
          Real.exp (-(e.L/2))) := by

  choose b M m g fM using fun i : S.Panel =>
    recoil_spoke (e := e) i (a := socket a i) (hp.src _ _) hv
  obtain ⟨t,nt,bt,lt⟩ := kick_site h (Tune.ofFramed u) m
  obtain ⟨w,tw,pw,bw,lw⟩ := hm.moved k
  have we := mer_eq (gate_native h) nt pw b bt lt (fun i => by rewrite [g]; exact bw i) lw
  subst w
  obtain ⟨q,hq⟩ := exists_sat h hc u (nt.strings (gate_native h))
  refine ⟨q,fun p => (tw.string p).trans ?_, fun i j => ?_⟩
  · exact (Tags.Framed.map_string _ _).trans ((congrArg _ (congrFun hq p).symm).trans (Tags.Framed.map_string _ _).symm)
  · have kq := vec_kick h ⟨u,q⟩ (y := t.toFramed) hq nt (m i) (bt i) j
    let p := Gauge.map (ε F) (socket a i)
    let w := ((edge i).rim p *ᵥ row (ε F ∘ v) i) j
    rewrite [← sub_add_sub_cancel _ w]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · dsimp only [w,p]
      rewrite [← fM]
      exact kq.trans (by rw [h.exp,Real.exp_le_exp]; linarith [h.L_pos])
    · have hp' : p.Pole r := (hp.src _ _).map _ norm_ε_le
      have hz' (j) : ‖(row (ε F ∘ v) i - row z i) j‖ ≤ Real.exp (-e.L) :=
        (hz _).trans h.exp.le
      have := norm_rim (edge i) hp' hz' j
      rewrite [Matrix.mulVec_sub] at this
      exact this.trans (Real.exp_le_exp.mpr (by linarith))

lemma Strike.actual {x : e.C.Framed} {y : e.C.MerTune F.osc} {q : Cable S F}
    (hm : Strike e (Tune.ofFramed x).mer y (WB.of ∘ q)) :
    y = (Tune.ofFramed (sat e x q)).mer := by
  have hg := gate_native h
  have hv := swell_scale h q
  let u := fun i => (edge i).upper (row (scale e q) i)
  have data := slide_data (Tune.ofFramed x) hg hv
  refine mer_eq hg (slide_near (Tune.ofFramed x) hg hv) hm.touch u
    (fun i => congrArg (fun z => (z i.1).before i.2) data)
    (fun p => ?_) (fun i => ?_) hm.last
  · refine (congrArg (fun z => (z p).last) data).trans (mul_one _)
  · refine (hm.before i).trans (congrArg _ ?_)
    symm
    unfold u; rewrite [spoke,map_upper]
    apply congrArg; funext j; simp [row,scale,merTooth]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
