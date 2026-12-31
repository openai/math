module

public import OAI.NumberTheory.Langlands.Harmonic.QuotientDuality

/-!
# Multidegrees: panel projections for the explicit radical formula
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open FundamentalCurve

open Arena HeckeLFunctions RAct

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)
  {Γ : Type} [Group Γ] {n : ℕ} (s : Routine K Γ n)

/-- Multidegrees. -/
abbrev Row (n : ℕ) := Fin n → Fin 3

/-- Complementary multidegree. -/
def flip (a : Row n) : Row n := fun i => (a i).rev

@[simp] lemma flip_flip (a : Row n) : flip (flip a) = a := by ext; simp [flip]

/-- Projection to a multidegree. -/
def sector : Row n → (H.R n →L[ℂ] H.R n) :=
  powRec (fun _ => .id _ _) (fun a => H.unary.gr.proj (a 0).val)
    (fun _ tail a => both (H.unary.gr.proj (a 0).val) (tail fun i => a i.succ)) n

lemma sector_single (a : Row 1) :
    H.sector a = H.unary.gr.proj (a 0).val := rfl

lemma sector_box (a : Row (n+2)) (x y) :
    H.sector a (box x y) =
      box (H.unary.gr.proj (a 0).val x) (H.sector (fun i => a i.succ) y) :=
  both_box ..

lemma sector_tuft (a : Row n) (x) :
    H.sector a (H.tuft x) = H.tuft (fun i => H.unary.gr.proj (a i).val (x i)) := by
  induction n using powRec with
  | zero => rfl
  | one => simp only [tuft_one,sector_single]
  | succ n ih => rw [tuft_succ,tuft_succ,sector_box,ih]

lemma sector_homog (a : Row n) (x) :
    (H.R n).gr.Homog (∑ i, ((a i).val : ℤ)) (H.sector a x) := by
  induction n using powRec with
  | zero => rw [Finset.univ_eq_empty,Finset.sum_empty]; exact scalar_homog x
  | one => rw [Fintype.sum_unique]; exact H.unary.gr.homog_proj _ _
  | succ n ih =>
    induction x using H.unary.tensor_induction (H.R (n+1)) with
    | closed => exact ((H.R _).gr.isClosed _).preimage (H.sector a).continuous
    | box =>
      rw [sector_box,Fin.sum_univ_succ]
      exact homog_box (H.unary.gr.homog_proj _ _) (ih _ _)
    | add _ _ hx hy => rw [map_add]; exact hx.add hy

private lemma proj_pres (d) :
    H.unary.gr.Pres H.unary.gr (H.unary.gr.proj d) := by
  intro _ _ hx
  rw [hx.proj]
  split
  · exact hx
  · simp

lemma sector_pres (a : Row n) :
    (H.R n).gr.Pres (H.R n).gr (H.sector a) := by
  induction n using powRec with
  | zero => exact fun _ _ hx => hx
  | one => exact H.proj_pres _
  | succ n ih => exact both_pres (H.proj_pres _) (ih _)

lemma sector_sum (x : H.R n) : ∑ a, H.sector a x = x := by
  have s (x) : ∑ j : Fin 3, H.unary.gr.proj j.val x = x := by
    simp [Fin.sum_univ_succ,H.q.proj_eq,← add_assoc,H.q.decomp]
  induction n using powRec with
  | zero => rw [Fintype.sum_unique]; rfl
  | one =>
    rw [← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
    exact s x
  | succ n ih =>
    induction x using H.unary.tensor_induction (H.R (n+1)) with
    | closed => exact isClosed_eq (by fun_prop) continuous_id'
    | add _ _ hx hy => simp only [map_add,Finset.sum_add_distrib,hx,hy]
    | box x y =>
      rw [← (Fin.consEquiv (fun _ : Fin (n+2) => Fin 3)).sum_comp,Fintype.sum_prod_type]
      simp only [H.sector_box _ x y,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ, ← map_sum,ih]
      change ∑ j : Fin 3, box.flip y (H.unary.gr.proj j.val x) = _
      rw [← map_sum,s]
      rfl

private lemma sector_zero {n} (x : Fin n → H.unary) (i) (hx : x i = 0) : H.tuft x = 0 :=
  List.prod_eq_zero (List.mem_ofFn.mpr ⟨i,by rw [hx,map_zero]⟩)

lemma sector_comp (a b : Row n) (x) :
    H.sector a (H.sector b x) = if a = b then H.sector b x else 0 := by
  induction x using H.tuft_induction with
  | tuft =>
    rw [sector_tuft,sector_tuft]
    simp only [(H.unary.gr.homog_proj _ _).proj]
    split
    next h => simp [h]
    next h =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact H.sector_zero _ i (ite_eq_right (by omega))
  | closed => split <;> exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]; split <;> simp
  | smul _ _ hx => rw [map_smul,map_smul,hx]; split <;> simp

private lemma top_adj (d : Fin 3) (x y) :
    H.q.top (H.unary.gr.proj d.val x * y) =
    H.q.top (x * H.unary.gr.proj d.rev.val y) := by
  induction x using H.unary.gr.induction with
  | add _ _ hx hy => simp only [map_add,add_mul,hx,hy]
  | homog i x _ _ hx =>
    induction y using H.unary.gr.induction with
    | add _ _ hx hy => simp only [map_add,mul_add,hx,hy]
    | homog j y _ _ hy =>
      have h : i+j ≠ 2 → H.q.top (x*y) = 0 := by
        intro h
        refine (H.integrate_focus (n := 1) |>.proj _).symm.trans ?_
        change H.q.top (H.unary.gr.proj 2 _) = _
        rw [(H.unary.homog_mul hx hy).proj,ite_eq_right (Ne.symm h),map_zero]
      rw [hx.proj,hy.proj]
      have hd : d.rev.val+d.val = 2 := by simp [Fin.rev]; omega
      split_ifs
      · rfl
      · rw [mul_zero,map_zero,h (by omega)]
      · rw [zero_mul,map_zero,h (by omega)]
      · rw [mul_zero,zero_mul]

lemma sector_adj (a : Row n) (x y) :
    H.integrate n (H.sector a x * y) =
    H.integrate n (x * H.sector (flip a) y) := by
  induction n using powRec with
  | zero => rfl
  | one => exact H.top_adj (a 0) x y
  | succ n ih =>
    induction x using H.unary.box_induction (H.R (n+1)) with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp only [map_add,add_mul,hx,hy]
    | box _ _ _ _ _ hy =>
      induction y using H.unary.tensor_induction (H.R (n+1)) with
      | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | add _ _ hx hy => simp only [map_add,mul_add,hx,hy]
      | box =>
        rw [sector_box,sector_box,box_mul hy,box_mul (H.sector_pres _ hy),
          integrate_box,integrate_box,top_adj,ih, SHom.proj]
        rfl

def halfTime (p : Γ →* TimeGroup K) : Γ →* ℂˣ :=
  MonoidHom.toHomUnits {
    toFun g := (Real.exp ((p g).1.toAdd / 2) : ℂ)
    map_one' := by simp
    map_mul' := by simp [add_div,Real.exp_add] }

namespace Routine
omit [TopologicalSpace K]

/-- The multidegree scale character on the subgroup acting without permutations. -/
def gain (a : Row n) : s.permutation.ker →* ℂˣ :=
  ∏ i, halfTime (s.part i) ^ (a i).val

lemma gain_apply (a : Row n) (g) :
    (s.gain a g : ℂ) =
    ∏ i, (Real.exp ((s.part i g).1.toAdd / 2) : ℂ) ^ (a i).val := by
  simp [gain,halfTime]

lemma gain_pair (a : Row n) (g) :
    (s.gain a g : ℂ) * s.gain (flip a) g = (s.orientation g : ℂ) := by
  rw [s.gain_apply,s.gain_apply,s.orientation_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, show (a i).val + (flip a i).val = 2 by simp [flip,Fin.rev]; omega,
    pow_two,← Complex.ofReal_mul, ← Real.exp_add,add_halves]
  rfl

end Routine

private lemma one_panel (h : H.TightForms) (d : Fin 3) (p : Γ →* TimeGroup K)
    (r : RAct Γ H.unary) (hr : ∀ g x, r g x = H.unaryPull (p g) x) :
    r.Panel ((halfTime p)^d.val)⁻¹ (H.unary.gr.proj d.val) := by
  refine ⟨fun g x => by rw [hr,hr,SHom.proj],fun x => ?_⟩
  simp only [twist_run,hr, MonoidHom.inv_apply,Units.val_inv_eq_inv_val, MonoidHom.pow_apply,
    Units.val_pow_eq_pow_val]
  fin_cases d
  · simp [H.q.proj_eq]
    exact Tight.const _
  · have u (g v) : H.pull (p g) v = (halfTime p g : ℂ) • H.ρ (p g)⁻¹ v := rfl
    simpa [H.q.proj_eq,u,smul_smul] using
      ((h (H.q.mid x)).comp (fun g => (p g)⁻¹)).map H.q.form.continuous
  · have u (g v) : H.unaryPull (p g) (H.q.last v) =
        ((halfTime p g : ℂ)^2) • H.q.last v := by
      have e : (halfTime p g : ℂ)^2 = TimeGroup.scale (p g) := by
        rw [pow_two]
        change Complex.ofReal _ * Complex.ofReal _ = _
        rw [← Complex.ofReal_mul, ← Real.exp_add,add_halves]
        rfl
      apply H.q.ext <;> simp [e]
    simp [H.q.proj_eq,u,smul_smul]
    exact Tight.const _

private lemma panel_transport
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {a : RAct Γ E} {b : RAct Γ F}
    {χ : Γ →* ℂˣ} {u : E →L[ℂ] E} {v : F →L[ℂ] F}
    (ha : a.Panel χ u)
    (e : E ≃L[ℂ] F) (he : ∀ g x, b g (e x) = e (a g x))
    (hv : ∀ x, v (e x) = e (u x)) :
    b.Panel χ v := by
  constructor
  · intro g x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [hv,he,he,hv,ha.comm]
  · intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    simpa only [hv,twist_run,he,map_smul] using (ha.tight x).map e.continuous

private lemma panel_pose (h : H.TightForms) (a : Row n) (p : Fin n → Γ →* TimeGroup K) :
    (H.action (.pose p)).Panel (∏ i, halfTime (p i) ^ (a i).val)⁻¹ (H.sector a) := by
  induction n using powRec with
  | zero =>
    have k (g x) : H.action (.pose p) g x = x := by
      change H.pullR ((Routine.pose p).sub g) x = _
      rw [show H.pullR ((Routine.pose p).sub g) = SHom.id _ from
        pow_ext (fun i => Fin.elim0 i)]
      rfl
    refine ⟨fun _ _ => rfl,fun x => ?_⟩
    simp [twist_run,k]
    exact Tight.const _
  | one =>
    rw [Fin.prod_univ_one]
    exact H.one_panel h (a 0) (p 0) (H.action (.pose p))
      (fun g x => by rw [act_pose,powMap_one]; rfl)
  | succ n ih =>
    let r : RAct Γ H.unary := H.action (.pose fun _ : Fin 1 => p 0)
    have hr (g x) : r g x = H.unaryPull (p 0 g) x := by
      dsimp only [r]
      rw [act_pose,powMap_one]
      rfl
    have e (a b : Γ →* ℂˣ) : (a*b)⁻¹ = a⁻¹*b⁻¹ := by ext; simp [mul_comm]
    rw [Fin.prod_univ_succ,e]
    refine panel_transport
      ((H.one_panel h (a 0) _ _ hr).tensor (ih (fun i => a i.succ) fun i => p i.succ))
      (H.unary.tensEquiv (H.R (n+1))).toContinuousLinearEquiv ?_ ?_
    · intro g x
      induction x with
      | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | add _ _ hx hy => simp only [map_add,hx,hy]
      | tmul =>
        rw [act_pose,tensor_run,PTensor.map_tmul,hr,act_pose,powMap_succ]
        simp
    · intro x
      induction x with
      | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | add _ _ hx hy => simp only [map_add,hx,hy]
      | tmul =>
        simp
        exact sector_box ..

lemma sector_panel (h : H.TightForms) (a : Row n) :
    ((H.action s).res s.permutation.ker.subtype).Panel (s.gain a)⁻¹ (H.sector a) := by
  have k : (H.action s).res s.permutation.ker.subtype =
      H.action (.pose s.part) := by
    refine RAct.ext fun g x => ?_
    change H.pullR (s.sub g) x = H.pullR ((Routine.pose s.part).sub g) x
    have : s.sub g = (Routine.pose s.part).sub g := by
      exact Context.hom_ext (fun i => Context.Label.ext (s.ker_leg g i) rfl)
    rw [this]
  rw [k]
  exact H.panel_pose h a s.part

end OAI.NumberTheory.Langlands.Harmonic
