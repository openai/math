module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Permute
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.AnalyticAPI.Analytic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorAPI
public import OAI.NumberTheory.Langlands.Bose.ReadAPI
public import OAI.NumberTheory.Langlands.Bose.Chord
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Input.PictureFlat
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Input.PicturePrecision
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Input.PictureTensor
import OAI.NumberTheory.Langlands.JensenTest.Residue
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Analytic payloads

The Beam Jensen rule transports joint tests on heated sensors.
Consequently in one lifted action **all** analytic payloads at the
zero tap are good; by PL approximation this works even for
measurable windows.

By amplitude interpolation and residue patching we deduce the
permutation rule. It suffices to match the analytic lift at
positive-amplitude parameters.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open MT EN _root_.Filter
open Bose (Body Band ChordAPI ReadAPI)

section

variable [PictureAPI]
  {K : Type} [NormedField K] {T : Thermal K} (c : T.Calibrated)
  {G : Geo finiteKit} (C : Input T G)
  {Ω : Type} {J : JensenTest Ω} {R : Subalgebra K (Ω → K)}

private structure Active (C : Input T G) (J : JensenTest Ω) (R : Subalgebra K (Ω → K))
    (j : JAction G J.h) : Prop where
  patch : j.Patch J
  show_sensor {ι : Type} [Fintype ι] (A : Lab finiteKit)
    {q : ℕ} {y : Ω → T.Tag → ι → A → K}
    (hy : ∀ s, T.Fresh q (y s))
    (hol : ∀ t i l, (fun s => y s t i l) ∈ R)
    (B : Body) {f : ι → ℂ → ℝ} (hf : ∀ i, ∃ a, Band a (q*a) (f i)) :
    j.good (fun s => C.showPanel (T.sensor A B f (y s)))

include c in
private lemma active [AnalyticAPI] [LiftActionAPI]
    {D : Ac.{0}} [Tensor D] [Rows D] {S : LMS D} {F} (L : LiftGeo G S F)
    (hL : L.Isometric) (hB : C.beam.Jensen L)
    [TopologicalSpace Ω] (ac : J.AC R) :
    ∃ j, L.Adapted J j ∧ Active C J R j := by
  obtain ⟨g,h₀,basic⟩ := AnalyticAPI.sensors c ac C.M
  have reg : J.Regular := ⟨ac.tight, fun h => (ac.lc h).continuous⟩
  obtain ⟨_,h₁,beam⟩ := hB reg h₀
  obtain ⟨j,hj,p,enter⟩ := LiftActionAPI.result L hL h₁.toJoint
  refine ⟨j,hj,p,?_⟩
  intro ι _ A q y hy hol B f hf
  apply enter
  exact beam A (basic A hy hol B hf) (fun t ht => by
    change (fun s => LMS.flow (C.M.square (register (replica A)))
      ((T.sensor A B f (y s)).pt C.M) t) ∈ g (register (replica A))
    simp_rw [fun s => PictureAPI.sensor_flow C.M A (hy s) B hf ht]
    exact basic A hy hol _ hf)

variable {C} {j : JAction G J.h} {ι : Type} [Fintype ι]
  {A B : Lab finiteKit} {q : ℕ} {g : ι → Image} {τ : Ω → ℝ}

private lemma Active.picture (a : Active C J R j)
    {y : Ω → T.Tag → ι → A → K}
    (hy : ∀ s, T.Fresh q (y s))
    (hol : ∀ t i l, (fun s => y s t i l) ∈ R)
    (hg : Images q g) :
    j.good (fun s => C.picture A 0 g (y s)) := by
  have tap : IsTap 0 := .const _
  have real : Realized 0 0 0 := by intro b _; simp
  refine j.approx fun ε hε => ?_
  obtain ⟨n,hn⟩ := (C.uniform_paint (L := A) tap hg hε).exists
  refine ⟨_, a.show_sensor A hy hol 0 (hg.paint_band (hy J.center).q_pos n), ?_⟩
  intro s
  rw [C.show_paint (hy s) tap real hg n, warm_zero]
  exact (hn (hy s)).le

private lemma Active.scaled (a : Active C J R j)
    (hτ : J.Scale τ) {y : Ω → T.Tag → ι → A → K}
    (hy : ∀ s, T.Fresh q (y s))
    (hol : ∀ t i l, (fun s => y s t i l) ∈ R)
    (hg : Images q g) :
    j.good (fun s => interp 0 (C.picture A 0 g (y s)) (τ s)) :=
  j.interp_var (j.zero _) (a.picture hy hol hg)
    (fun s => C.picture_dist_zero_eq (hy s) (hy J.center) (.const _) hg)
    hτ.mem hτ.nonneg hτ.le_one

omit [PictureAPI] [Fintype ι] in
private lemma fresh_gate {y : T.Tag → ι → B → K}
    (hy : T.Fresh q y) (e : A.Gate B) :
    T.Fresh q (fun t i l => y t i (e l)) := by
  intro i w
  cases hy i w with
  | empty => exact .empty
  | slot f g r hr hq h k eqv lift =>
    exact .slot f g r hr hq h k (e.toEquiv.trans eqv) (fun i l => lift i (e l))

omit [PictureAPI] [Fintype ι] in
private lemma gate_safe {y : ι → B → K}
    (hy : T.Robust q y) (e : A.Gate B)
    (z : ι → A → K) (h : ∀ i l, ‖z i l - y i (e l)‖ < 1) :
    T.Fresh q (fun _ => z) := by
  have g := hy (fun i l => z i (e.symm l)) (fun i l => by simpa using h i (e.symm l))
  simpa using fresh_gate g e

variable [SensorAPI] [ThreadAPI] [ReadAPI] [ChordAPI]
  [TopologicalSpace Ω]

include c in
private lemma permuted
    (ac : J.AC R) (a : Active C J (J.widen R) j)
    (hτ : J.Scale τ) (e : Ω → A.Gate B)
    {y : ι → B → K} (hy : T.Robust q y)
    (hg : Images q g) {d} (hd : 0 < d) (he : ∀ i, EnergyLE (g i) d)
    (hl : ∀ i l, ∃ f ∈ R, (∀ s, ‖f s‖ ≤ 1) ∧
      ∀ s, 0 < τ s → ‖f s - y i (e s l)‖ ≤ Real.exp (-d)) :
    j.good (fun s => push (e s).symm (interp 0 (C.picture B 0 g (fun _ => y)) (τ s))) := by
  choose f mem b h using hl
  choose k hol residue center ae using fun i l => ac.patch c.nonarch (mem i l) (b i l)
  have fresh : T.Fresh q (fun _ => y) := hy y (by simp)
  let X s := C.picture A 0 g (fun _ i l => k i l s)
  let Y := C.picture B 0 g (fun _ => y)
  have hx (s : Ω) : T.Fresh q (fun _ i l => k i l s) := by
    refine gate_safe hy (e J.center) _ ?_
    intro i l
    rw [← sub_add_sub_cancel _ (f i l J.center)]
    refine (c.nonarch _ _).trans_lt (max_lt (residue i l s)
      ((h i l J.center hτ.pos).trans_lt ?_))
    simpa
  have good : j.good (fun s => interp 0 (X s) (τ s)) :=
    a.scaled hτ hx (fun _ => hol) hg
  have eqn (s : Ω) (hs : ∀ i l, k i l s = f i l s) :
      interp 0 (X s) (τ s) = push (e s).symm (interp 0 Y (τ s)) := by
    rw [push_interp, push_zero]
    rcases (hτ.nonneg s).eq_or_lt with r | r
    · simp [← r]
    have eqp : X s = push (e s).symm Y := by
      unfold Y
      rw [C.push_picture (p := 0) fresh (.const _) hg]
      refine C.picture_precision c _ hg he (hx s) (fresh_gate fresh (e s)) ?_
      intro t i l
      rw [hs]
      exact h i l s r
    rw [eqp]
  change j.good (fun s => push (e s).symm (interp 0 Y (τ s)))
  refine a.patch.mem good ?_ (eqn J.center center) ?_
  · refine HasBound.of_dist_le (b := 0) (C := dist 0 Y) (fun s => ?_)
    simpa only [← dist_push (e s).symm, push_zero] using
      (dist_interp_left 0 Y (hτ.nonneg s) (hτ.le_one s)).trans_le
      (mul_le_of_le_one_left dist_nonneg (hτ.le_one s))
  · have ker : ∀ᶠ s in J.source.ae, ∀ i l, k i l s = f i l s :=
      eventually_all.mpr fun i => eventually_all.mpr (ae i)
    exact ker.mono eqn

end

public theorem permuteAPI_proof [AnalyticAPI] [LiftActionAPI] [PictureAPI]
    [SensorAPI] [ThreadAPI] [ReadAPI] [ChordAPI] : PermuteAPI where
  action {K _ T G} hab hsc C _ _ _ _ _ L hL hB {Ω _ J R} ac := by
    let c : T.Calibrated := ⟨hab,hsc⟩
    obtain ⟨j,hj,a⟩ := active c C L hL hB ac.widen
    refine ⟨j,hj,a.patch,⟨?_⟩⟩
    intro ι _ τ hτ A B e y q hy g hg d hd he hl
    apply j.congr (permuted c ac a hτ e hy hg hd he hl)
    intro s
    congr 1
    have fresh : T.Fresh q (fun _ => y) := hy y (by simp)

    have tap : IsTap 0 := .const 0
    rw [← C.picture_origin fresh, C.interp_picture fresh tap tap _ (hτ.nonneg s) (hτ.le_one s)]
    · simp
    intro i
    obtain ⟨_,n,m⟩ := hg i
    exact ⟨_,n,mask_zero _,m⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
