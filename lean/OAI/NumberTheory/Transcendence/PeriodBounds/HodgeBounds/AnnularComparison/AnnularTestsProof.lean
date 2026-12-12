module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.AnnularTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SwitchCalculations
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Operator
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.RegisterTemperatures
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.NormalizedGenerators
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Admissibility
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Representatives


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

open Matrix Equiv Real Filter _root_.Topology
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice CAT TensorArrays
open scoped Alphabet

variable [OperatorBounds] (law : Strike.Laws)
variable {F : ThermalInput} {X Y : Safe F.C.mood}

namespace Slide

variable {p : Slide F X}

lemma vol_limit [FlagTests.PresentationLaws] (hp : p.x.val = p.rep.scroll.lat F.C) :
    Tendsto (fun i => (F.C.wheel i).vol (p.rep.gen i)) F.b.U (𝓝 (vol p.x)) := by
  apply OAI.Analysis.trim_tendsto_iff.mp
  exact ((Zone.liftH_vol p.x).trans ((congrArg vol hp).trans
    (FlagTests.briq_vol _ _))).symm

lemma fine [FlagTests.PresentationLaws] (hp : p.x.val = p.rep.scroll.lat F.C) (hz : p.Zero) :
    p.Fine := by
  refine ⟨⟨hp,tendsto_nhds_unique (vol_limit hp) ?_⟩,hz⟩
  exact tendsto_const_nhds.congr fun i => (hz i).symm

lemma fine_base [FlagTests.PresentationLaws] (X : Safe F.C.mood) : (base F X).Fine :=
  fine rfl fun _ => Wheel.vol_wire _ _

lemma Fine.pack [FlagTests.PresentationLaws] (h : p.Fine) {q : Slide F Y} (k : q.Fine) :
    (p.pack q).Fine := by
  refine fine (Hall.val_pack_of_briq _ _ h.1.realizes k.1.realizes) fun i => ?_
  exact (Wheel.vol_prod ..).trans (by rw [h.2 i, k.2 i, add_zero])

lemma fine_tap [FlagTests.PresentationLaws] (h : FlagTests.FlagTemplateLaws F.C) (hx : X.Warm) (a : ℝ) :
    (tap F X a).Fine := by
  rw [tap]
  split
  · rename_i ha
    refine fine (h.val_ghz hx ha.le) fun i => ?_
    let tile := (FlagTests.Track.curtainAt X 0 a).tile i
    have gleam : FlagTests.Gleam .arch tile := FlagTests.gleam_curtain _
      (mul_le_mul_of_nonneg_right ha.le (F.b.step_pos i).le)
    exact (FlagTests.vol_paid tile _).trans (gleam.vol _ (FlagTests.AsWide.arch _))
  · rename_i ha
    rw [PriceSystem.ghz_of_ge _ _ (le_of_not_gt ha), h.ghz_zero]
    exact fine_base _

include law in
lemma Good.moved_realizes (hp : p.Good) (g : X ⇝ Y) :
    (p.move g).x.val = (p.move g).rep.scroll.lat F.C := by
  dsimp only [move]
  rw [(law.price _ _ X).push, Hall.val_run, hp.realizes, Twist.move,
    ← Scroll.lat_rescale _ p.rep.scroll]
  rfl

include law in
lemma Fine.move [FlagTests.PresentationLaws] (hp : p.Fine) (e : ∀ i, X i ≃ Y i) :
    (p.move (.perm e)).Fine := by
  refine fine (hp.1.moved_realizes law _) fun i => ?_
  have h : (p.move (.perm e)).rep.gen i =
      (p.rep.gen i).rows (e i).symm (e i).symm.injective :=
    Clay.gen_eq ((e i).pmat_mul _)
  rw [h, Wheel.vol_reindex, hp.2 i]

include law in
lemma fine_step [FlagTests.PresentationLaws] [Digit] (h : FlagTests.FlagTemplateLaws F.C)
    {W L H : Type} [Alphabet W] [Alphabet L] [Alphabet H] (n : ℕ)
    (e : W ≃ L × H) (u v : ℝ) : (step F n e u v).Fine := by
  rw [step]
  apply Fine.move law
  apply Fine.move law
  exact (fine_tap h (F.warm_page ..) _).pack (fine_tap h (F.warm_page ..) _)

end Slide

namespace Console

variable {b : PairedAnnuli} {D : Console F X}

lemma vol_operand (V : D.Valid b) (r i z) (hz : z ∈ b.shell) :
    (F.C.wheel i).vol (D.operand r i z) =
    (F.C.wheel i).vol ((D.input r).rep.gen i) := by
  have hd : (F.C.wheel i).v (D.u r i z).val.det = 1 := (V.polished r).det i z hz
  erw [operand, Wheel.vol_push, hd, log_one, mul_zero, add_zero]

include law in
lemma tendsto_bill [FlagTests.PresentationLaws] (V : D.Valid b) (r : Bool)
    (θ : F.ι → Circle) (s : ℝ) :
    Tendsto (fun i => D.bill r i (b.phase (θ i)) s) F.b.U
      (𝓝 (call (V.phase θ r) (V.phase θ (!r)) s)) := by
  let p k := ((D.input k).move ((V.polished k).phase θ)).rep
  have hp k : (V.phase θ k).val = (p k).scroll.lat F.C :=
    (V.good k).moved_realizes law _
  let c : F.ι → ℂ := fun i => exp (-s / F.b.t i)
  have hc : Tendsto (fun i => F.C.t i * log (F.C.v (c i))) F.C.U (𝓝 (-s)) := by
    refine tendsto_const_nhds.congr fun i => ?_
    change -s = F.b.t i * log ‖(↑(exp _) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), log_exp,
      mul_div_cancel₀ _ (F.b.t_pos i).ne']
  let v := fun i => (F.C.wheel i).vol (D.operand r i (b.phase (θ i)))
  have hv : Tendsto v F.b.U (𝓝 0) := by
    have l := Slide.vol_limit (V.good r).realizes
    rw [(V.good r).vol] at l
    exact l.congr fun i => (vol_operand V r i _ (b.phase_mem _)).symm
  have h : Tendsto (fun i => D.bill r i (b.phase (θ i)) s - v i) F.b.U
      (𝓝 (call (V.phase θ r) (V.phase θ (!r)) s)) := by
    apply OAI.Analysis.trim_tendsto_iff.mp
    have eq := Zone.liftH_call (V.phase θ r) (V.phase θ (!r)) s
    rw [hp, hp] at eq
    exact (eq.trans ((law.price _ F.C X).opening (p r) (p (!r)) (D.tag r)
      (V.fits r) s c (fun _ => Complex.ofReal_ne_zero.mpr (exp_ne_zero _))
      (fun _ => trivial) hc)).symm
  simpa only [add_zero, sub_add_cancel] using h.add hv

omit [OperatorBounds] in
lemma share_tagged (M : Type) [Fintype M] [Nonempty M] (l r : PortLayout) :
    Tagged (share (.atom 0 M) l r) := by
  let h := Stamp.book_allAt (m := PairTag.both l r)
  refine ⟨_, ⟨h.nonempty, ?_, ?_⟩⟩
  · intro y hy
    rcases Tensor.Layout.supp_prod _ _ hy with e|e
    · obtain rfl : y = 0 := Tensor.Layout.supp_atom _ _ e
      exact PortLayout.zero_mem_tagSites _
    · exact h.supp e
  · rintro y hy (_|_) (_|_) u v r
    all_goals exact h.sep y hy (u := u.2) (v := v.2) r.2

section Build
variable {M T : Safe F.C.mood} (e : ∀ i, (M ◇ T) i ≃ X i) (t : Bool → Slide F T)
    (A : ℝ) (u : ∀ _ : Bool, ∀ i, ℂ → GL (X i) ℂ) (p : ∀ _ : Bool, ∀ i, Perm (X i))

include law in
lemma build_fine [FlagTests.PresentationLaws] (ht : ∀ r, (t r).Fine)
    (hu : ∀ r, b.Polished F X (u r) A) :
    (build e t A u p).Valid b ∧ (build e t A u p).Exact := by
  let m := Slide.base F M
  have h r : ((build e t A u p).input r).Fine :=
    ((Slide.fine_base M).pack (ht r)).move law e
  refine ⟨⟨fun r => (h r).1, fun r => ?_, hu⟩, fun r => (h r).2,
    fun _ _ => share_tagged _ _ _⟩
  have hk := (t r).rep.pairBook_fits (t (!r)).rep
  exact ⟨m.rep.rad.rad_prod hk.rad, m.rep.sites.sites_prod hk.sites⟩

end Build

omit [OperatorBounds] in
lemma through_probe {L N K : Type} [Fintype N] {e : Perm L} {g : Perm K}
    {A B : Matrix L N ℂ} {tag : N → K}
    (f : Perm N) (square : ∀ x, tag (f x) = g (tag x))
    (h : A = B.submatrix e f) :
    A * probe tag = (B * probe tag).submatrix e g := by
  rw [← submatrix_mul_equiv _ _ _ f _, h]
  congr 1
  ext x y
  simp only [probe, submatrix_apply, id_eq, one_apply]
  classical
  exact if_congr (by rw [square, EmbeddingLike.apply_eq_iff_eq]) rfl rfl

lemma turns_mk {i : F.ι} {z w : ℂ} {e : Perm (X i)}
    {f : ∀ r, Perm (D.cloud r i).port}
    (g : ∀ r, Perm ((D.input r).rep.md i).port)
    (conj : ∀ r, pm ℂ e * D.u r i z = D.u r i w * pm ℂ e)
    (loc : ∀ r, (D.cloud r i).net.Local (D.cloud r i).net (f r))
    (inL : ∀ r x, (D.tag r i).inL (g r x) = f r ((D.tag r i).inL x))
    (inR : ∀ r x, (D.tag r i).inR (g (!r) x) = f r ((D.tag r i).inR x))
    (inp : ∀ r, let A := ((D.input r).rep.gen i).mat; A = A.submatrix e (g r)) :
    D.Turns i z w e f := by
  have operand_eq r :
      (D.operand r i z).mat = (D.operand r i w).mat.submatrix e (g r) := by
    dsimp only [operand, Gen.push]
    rw [← submatrix_mul_equiv _ _ _ e _]
    refine congrArg₂ (· * ·) ?_ (inp r)
    have h := congrArg Units.val (conj r)
    rw [Units.val_mul, Units.val_mul, pm_val, pmat_mul, mul_pmat] at h
    ext x y
    simpa using Matrix.ext_iff.mpr h (e x) y
  have mat r s : (D.test r i z s).mat = (D.test r i w s).mat.submatrix e (f r) := by
    dsimp only [test, opening]
    refine congrArg₂ (· + ·)
      (through_probe _ (inL r) (operand_eq r))
      (through_probe _ (inR r) ?_)
    dsimp only [Strike.pay, Gen.push]
    rw [smul_mul, smul_mul, Matrix.one_mul, Matrix.one_mul, operand_eq (!r)]
    rfl
  refine ⟨conj, loc, mat, fun r s => ?_⟩
  symm
  rw [bill, bill, ← Wheel.vol_reindex _ (D.test r i w s) e,
    Wheel.vol_eq, Wheel.vol_eq]
  exact congrArg (· / _) (Wheel.total_pad _ (f r) (loc r) (f r).injective
    (fun x y => Matrix.ext_iff.mpr (mat r s).symm x y)
    (fun _ _ h => (h ((f r).surjective _)).elim))

lemma build_turns {M T : Safe F.C.mood} {e : ∀ i, (M ◇ T) i ≃ X i}
    {t : Bool → Slide F T} {A : ℝ} {u : ∀ _ : Bool, ∀ i, ℂ → GL (X i) ℂ}
    {p : ∀ _ : Bool, ∀ i, Perm (X i)}
    {i : F.ι} {d : Perm (M i)} {g : Perm (X i)}
    (equi : ∀ x, (e i).symm (g x) = Prod.map d id ((e i).symm x))
    {z w : ℂ} (conj : ∀ r, pm ℂ g * u r i z = u r i w * pm ℂ g) :
    (build e t A u p).Turns i z w g (fun _ => prodCongr d (.refl _)) := by
  refine turns_mk (fun _ => prodCongr d (.refl _)) conj ?_ (fun _ _ => rfl)
    (fun _ _ => rfl) ?_
  · intro _ _ _ _ h
    exact ⟨fun e => congrArg d (h.1 e), h.2⟩
  · intro r
    let G := (Gen.wire 0 (M i)).prod ((t r).rep.gen i)
    change (e i).pmat ℂ * G.mat = ((e i).pmat ℂ * G.mat).submatrix g _
    rw [pmat_mul]
    ext x y
    rw [submatrix_apply, submatrix_apply, submatrix_apply, equi]
    simp [G, Gen.prod, Gen.wire_mat, one_apply]
    exact if_congr d.injective.eq_iff.symm rfl rfl

open Rect
open scoped Matrix.Norms.L2Operator

variable {M E S : Safe F.C.mood} {x xh xj : Slide F E} {A : ℝ}
  {u : ∀ i, ℂ → GL (ax M E S i) ℂ} (P : b.Polished F (ax M E S) u A)
  (p : ∀ i, Perm (ax M E S i)) (g : ∀ i, Perm (M i))

omit [OperatorBounds] in
lemma id_gate (h : 0 ≤ A) : b.Polished F X 1 A where
  nonneg := h
  det := by simp
  cont _ _ _ := continuousOn_const
  hol _ _ _ := differentiableOn_const _
  bound := .of_forall fun i _ hz => by
    have := one_le_exp_iff.mpr
      (div_nonneg (b.growth_nonneg h hz) (F.b.t_pos i).le)
    simpa

omit [OperatorBounds] in
lemma id_aim : Accurate F X (fun _ => 1) 1 := by
  exact ⟨1, one_pos, .of_forall fun _ => by simp [(exp_pos _).le]⟩

include law in
lemma solo_law [FlagTests.PresentationLaws] (hx : x.Fine) : SoloLaw x P p := by
  have base : (solo x A u p).Valid b ∧ (solo x A u p).Exact :=
    build_fine law _ _ _ _ _ (fun _ => hx.pack (Slide.fine_base _))
      (by rintro (_|_); exact id_gate P.nonneg; exact P)
  have turns (i z w) (d : Perm (M i)) (hd : pm ℂ (turn d) * u i z = u i w * pm ℂ (turn d)) :
      (solo x A u p).Turns i z w (turn d) (fun _ => prodCongr d (.refl _)) := by
    refine build_turns (fun _ => rfl) ?_
    rintro (_|_)
    · exact Commute.one_right _
    · exact hd
  have inp r : ((solo x A u p).input r).x = Rect.operand (hallO F.C M) x.x (hallO F.C S) :=
    run_inv_assoc ..
  refine ⟨base.1, base.2, ?_, turns, ?_, inp, ?_, ?_⟩
  · rintro h (_|_)
    · exact id_aim
    · exact h
  · intro h i z hz w hw hzw
    obtain ⟨d, -, hd⟩ := h _ _ hz _ hw hzw
    exact (turns _ _ _ _ hd).bill
  · intro θ
    rw [Valid.phase, Valid.phase, inp, inp,
      show (base.1.polished false).phase θ = idG from AdmissibleGate.ext rfl,
      run_id]
    exact ⟨rfl, rfl⟩
  · rw [dtan, ideal, ideal, inp, inp,
      show AdmissibleGate.perm (X := ax M E S) ((solo x A u p).perm false) =
        (idG : ax M E S ⇝ ax M E S) from ?_,
      run_id]
    · rfl
    · exact AdmissibleGate.ext (funext fun i => by simp [solo,build])

omit [OperatorBounds] in
include P in
lemma op_polished (r : Bool) :
    b.Polished F (page M E S) (fun i z => op (u i z) (g i) r) A where
  nonneg := P.nonneg
  det i z hz := by rw [op_det_norm, P.det i z hz, one_pow]
  cont i a c := by
    simp_rw [op_val_apply]
    exact (P.cont _ _ _).mul continuousOn_const
  hol i a c := by
    simp_rw [op_val_apply]
    exact (P.hol _ _ _).mul (differentiableOn_const _)
  bound := by simpa only [op_norm, op_inv_norm] using P.bound

lemma twin_input (r : Bool) :
    ((twin x xh xj A u p g).input r).x =
      Rect.input (hallO F.C M) x.x xh.x xj.x (hallO F.C S) r := by
  let k : M ◇ ((E ◇ S) ◇ (E ◇ S)) ⇝ page M E S :=
    AdmissibleGate.perm (fun _ => (prodAssoc ..).symm.trans
      (prodCongr (prodAssoc ..).symm (.refl _)))
  have hk : k = invG assocG ⨟ (invG assocG ⨷ idG) := by
    refine AdmissibleGate.ext (funext fun i => ?_)
    simp [k, pmat_trans, pmat_prodCongr]
  dsimp only [twin,build,Slide.move,Slide.pack]
  change run k _ = _
  rw [hk, run_seq, run_inv_assoc, run_par, run_inv_assoc, run_id]
  cases r <;> rfl

include law in
lemma twin_law [FlagTests.PresentationLaws] (hx : x.Fine) (hh : xh.Fine) (hj : xj.Fine) :
    TwinLaw x xh xj P p g := by
  have base : (twin x xh xj A u p g).Valid b ∧ (twin x xh xj A u p g).Exact := by
    refine build_fine law _ _ _ _ _ ?_ (op_polished P g)
    rintro (_|_)
    · exact (hx.pack (Slide.fine_base _)).pack (hj.pack (Slide.fine_base _))
    · exact (hh.pack (Slide.fine_base _)).pack (hx.pack (Slide.fine_base _))
  have turns (i z w) (d : Perm (M i)) (comm : Commute d (g i))
      (hd : pm ℂ (turn d) * u i z = u i w * pm ℂ (turn d)) :
      (twin x xh xj A u p g).Turns i z w (translate d) (fun _ => prodCongr d (.refl _)) :=
    build_turns (fun _ => rfl) (op_change comm hd)
  refine ⟨base.1, base.2, ?_, turns, ?_, twin_input p g, ?_, ?_⟩
  · -- same calculation as StoneProof Accurate.gate; here directly in matrices
    rintro ⟨c, hc, h⟩ r
    refine ⟨c, hc, h.mono fun i hi => ?_⟩
    dsimp only [twin, build]
    rw [← pm_val, ← op_perm, op_sub_norm]
    exact hi
  · intro h i z hz w hw hzw
    obtain ⟨d, hgd, hd⟩ := h _ _ hz _ hw hzw
    exact (turns _ _ _ _ hgd hd).bill
  · intro θ r
    have hop : gate (P.phase θ) g r = (base.1.polished r).phase θ :=
      AdmissibleGate.ext (funext fun i => gate_mat _ _ _ _ (P.phase_mat θ i))
    rw [Valid.phase, twin_input, ← hop]
    rfl
  · rw [dtan, ideal, ideal, twin_input, twin_input, tanDistance,
      Rect.output, Rect.output, gate_perm, gate_perm]
    rfl

end Console

public theorem Slides.of_prerequisites [FlagTests.PresentationLaws] (h : Strike.Laws) : Slides where
  step := Slide.fine_step h
  solo P p _ hx := Console.solo_law h P p hx
  twin P p g _ _ _ hx hh hj := Console.twin_law h P p g hx hh hj
  moved_realizes := Slide.Good.moved_realizes h
  operand_zero V E r i z hz := (Console.vol_operand V r i z hz).trans (E.zero r i)
  tendsto := Console.tendsto_bill h

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
