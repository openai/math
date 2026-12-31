module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Reed
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.OpticAPI
import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Entries
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Slide
import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Seed

/-!
# From sample tests to Vox

General principles for picking an Echo naturally on finite probes,
using a choice of sufficiently large finite sample, and for
translating sample window calculations into Echo.
-/

open OAI.ArithmeticGeometry.Langlands

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Bell

open AddGroup EN MT Filter

section Probe

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

lemma factor (u : X →+ Z) (v : Y →+ Z) (hv : Function.Injective v)
    (h : ∀ x, ∃ y, v y = u x) :
    ∃ r : X →+ Y, ∀ x, v (r x) = u x := by
  choose f e using h
  exact ⟨⟨⟨f, hv (by simp [e])⟩,fun _ _ => hv (by dsimp; simp [e])⟩,e⟩

lemma eventually_factor [FG X] (u : X →+ Z)
    {ι : Type*} {l : Filter ι} {M : ι → Type} [∀ i, AddCommGroup (M i)]
    (v : ∀ i, M i →+ Z) (hv : ∀ i, Function.Injective (v i))
    (h : ∀ x, ∀ᶠ i in l, ∃ y, v i y = u x) :
    ∀ᶠ i in l, ∃ r : X →+ M i, ∀ x, v i (r x) = u x := by
  obtain ⟨s,hs⟩ := (FG.out (H := X))
  filter_upwards [(eventually_all_finset s).mpr fun x _ => h x] with i hi
  apply factor u _ (hv i)
  have k : ⊤ ≤ (v i).range.comap u := by rw [← hs]; exact (AddSubgroup.closure_le _).mpr hi
  intro x; exact k (show x ∈ (⊤ : AddSubgroup X) from trivial)

/-- Lift a finite sample from a big ring to a finite probe. -/
lemma probe [Finite Y] {u : X →+ Z} {v : Y →+ Z}
    (hu : Function.Surjective u) (hv : Function.Injective v) :
    ∃ (D : Type) (_ : AddCommGroup D) (_ : FG D) (i : D →+ X) (r : D →+ Y),
      Function.Surjective r ∧ ∀ d, v (r d) = u (i d) := by
  choose f hf using fun y => hu (v y)
  let D := AddSubgroup.closure (Set.range f)
  have h : D ≤ v.range.comap u :=
    (AddSubgroup.closure_le _).mpr (by rintro _ ⟨y,rfl⟩; exact ⟨y,(hf y).symm⟩)
  obtain ⟨r,e⟩ := factor (u.comp D.subtype) v hv (fun d => h d.prop)
  refine ⟨D, _, inferInstance, D.subtype, r, ?_, e⟩
  exact fun y => ⟨⟨_,AddSubgroup.subset_closure ⟨y,rfl⟩⟩, hv ((e _).trans (hf y))⟩

end Probe

section Tune

variable {G : Geo finiteKit} {R : Type} [AddCommGroup R]
variable (q : ∀ {X : Type} [AddCommGroup X], (X →+ R) → Echo G X → Prop)

/-- Seek to define a Vox via the criterion q. -/
structure Tune : Prop where
  exists' {X : Type} [AddCommGroup X] [FG X] (i : X →+ R) : ∃ P, q i P
  unique {X : Type} [AddCommGroup X] {i} {P Q : Echo G X} : q i P → q i Q → P = Q
  comp {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {i : X →+ R} (g : Y →+ X) {P} : q i P → q (i.comp g) (P.pull g)

def bell : Vox G R :=
  Classical.epsilon fun F => Vox.Every fun i => q i (F.run i)

lemma bell_eq (h : Tune q) {X : Type} [AddCommGroup X] [FG X]
    {i : X →+ R} {P} (e : q i P) : (bell q).run i = P := by
  let F : Vox G R := {
    run := fun j => (h.exists' j).choose
    comp := fun j g => h.unique (h.exists' _).choose_spec (h.comp g (h.exists' j).choose_spec) }
  have hf : ∃ F : Vox G R, Vox.Every fun j => q j (F.run j) :=
    ⟨F, fun _ _ _ j => (h.exists' j).choose_spec⟩
  exact h.unique (Classical.epsilon_spec hf i) e

end Tune

section Test

variable {B : Bank} {A C X : Type} [AddCommGroup A] [AddCommGroup C]
variable [Finite A] [Finite C] [AddCommGroup X]
variable {a : Probe B A} {c : Probe B C}

lemma reads_test {D : L} {x : State B.geo D} {f : D → X} {r : X →+ A}
    (hx : LowAll x 0) :
    (Echo.test r a).Reads x f ↔ Sees a x (fun i => r (f i)) :=
  imp_iff_right hx

lemma test_eq {g : A → C} (p : Pulls a c g)
    {r : X →+ A} {s : X →+ C} (h : ∀ x, g (r x) = s x) :
    Echo.test r a = Echo.test s c := by
  refine Echo.ext fun D x f => ?_
  by_cases hx : LowAll x 0
  · rw [reads_test hx, reads_test hx, p]
    simp only [h]
    exact and_iff_right (hx _ _)
  · exact iff_of_true (Echo.reads_of_not_low hx) (Echo.reads_of_not_low hx)

lemma test_le (g : A →+ C) (p : Sees c a.state g) (r : X →+ A) :
    Echo.test (g.comp r) c ≤ Echo.test r a :=
  fun _ _ _ h l => Emit.trans (B := labOf A) (C := labOf C) (g := ⟨g,trivial⟩) (h l) p

lemma test_mono {a' : Probe B A} (p : a ≤ a') (r : X →+ A) :
    Echo.test r a ≤ Echo.test r a' := test_le (.id _) p r

end Test

section Glass

open scoped Echo.Console
open Analysis.Langlands.Square

variable {B : Bank} [Echo.Console B]
variable {X A : Type} [AddCommGroup X] [AddCommGroup A] [Finite A]
variable {k : ℕ} {fit : Image → Prop} {W : Image → Probe B A}
variable (w : Glass B k fit W) {f g : Image}

include w

lemma mass {r : X →+ A} (hr : Function.Surjective r) (h : fit f) :
    (Echo.test r (W f)).len = k * ∫ x, f x ∂rays :=
  let q : (Echo.test r (W f)).Rep r (W f) := ⟨hr,w.nonneg h,rfl⟩
  q.details.lon_eq.symm.trans (w.lon_eq h)

lemma mass_le (r : X →+ A) (h : fit f) :
    (Echo.test r (W f)).len ≤ k * ∫ x, f x ∂rays :=
  (Echo.len_pull_le (Echo.test (.id _) (W f)) r).trans_eq
    (mass w Function.surjective_id h)

lemma sup (r : X →+ A) (hf : fit f) (hg : fit g) (h : fit (f ⊔ g)) :
    Echo.test r (W (f ⊔ g)) = Echo.test r (W f) ⊔ Echo.test r (W g) := by
  apply congrArg (Echo.pull r) (a₁ := Echo.test (.id _) (W (f ⊔ g)))
    (a₂ := Echo.test (.id _) (W f) ⊔ Echo.test (.id _) (W g))
  apply eq_of_forall_ge_iff
  intro Q
  have e {x} (hx : fit x) : Echo.test (.id _) (W x) ≤ Q ↔ W x ≤ Q.view (.id _) := by
    have q : (Echo.test (.id _) (W x)).Rep (.id _) (W x) :=
      ⟨Function.surjective_id,w.nonneg hx,rfl⟩
    exact q.details.le_iff (Echo.fits_id Q).rep
  rw [sup_le_iff, e h, e hf, e hg]
  exact w.sup hf hg h _

lemma peel (r : X →+ A) (h : fit f) {t} (ht : 0 ≤ t) :
    (Echo.test r (W f)).drop t = Echo.test r (W (MT.peel t f)) := by
  refine Echo.ext fun D x v => ?_
  by_cases l : LowAll x 0
  · have l' : LowAll (warm x t) 0 :=
      fun _ _ => ((l _ _).warm t).mono (by linarith)
    rw [(Echo.facts _).drop_reads ht l, reads_test l', reads_test l, w.peel_iff h ht]
    exact (and_iff_right (l _ _)).symm
  · exact iff_of_true (Echo.reads_of_not_low l) (Echo.reads_of_not_low l)

lemma lit (r : X →+ A) (h : fit f) (hc : ∀ g, f =ᵐ[rays] g → fit g)
    {s : Cut} (hs : MeasurableSet s) {t : ℝ} (ht : 0 ≤ t)
    (le : ∀ᵐ x ∂rays, f x ≤ patch s t x.1) :
    Echo.Lit B (Echo.test r (W f)) s t := by
  have e : f =ᵐ[rays] (fun x => min (f x) (patch s t x.1)) :=
    le.mono fun _ h => (min_eq_left h).symm
  have l := w.mono h (hc _ e) e.le
  have k := (w.shade h (reg_patch hs t)
    (Eventually.of_forall <| Set.indicator_nonneg fun _ _ => ht) _).mp l
  exact (Echo.lamp_facts B r hs ht).lit (test_mono k.2 r)

end Glass
end OAI.NumberTheory.Langlands.WeightMonodromy.Bell

end

/-!
# The literal W5 windows

Compute by pushing to any sufficiently late stage (frame fits the
energy budget), and using any sufficiently large sample (to include
the probe and fit the width). In fact all stage/sample choices making
the window meaningful give the same answer.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Bell

open EN MT WChip AddGroup Analysis.Langlands.Square Filter

variable {p : ℕ} [Fact p.Prime] {B : Bank} {m : Mode} (O : Optic B p m)
variable {l : ℕ} {f : Image}

section Eventual

variable (p)

lemma stage_energy (hf : Frame f) (l : ℕ) :
    ∀ᶠ j : ℕ in atTop, EnergyLE (shiftTo p j f) (stackBudget p l) := by
  obtain ⟨t,_,h⟩ := hf.energy_bound
  have k : Tendsto (fun j : ℕ => Real.exp (j * Real.log p)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (log_prime_pos p))
  filter_upwards [k.eventually (eventually_ge_atTop (t / stackBudget p l))] with j hj
  refine (h.slide _).enlarge ?_
  rw [div_le_iff₀ (Real.exp_pos _), Int.cast_natCast]
  exact (div_le_iff₀' (stackBudget_pos ..)).mp hj
/-- Very late stage, then very large sample. -/
abbrev late : Filter (ℕ × Sample p 1) := atTop.curry atTop

lemma fit_late (m) (hf : Frame f) (l : ℕ) :
    ∀ᶠ a in late p, WFit m a.2 l (shiftTo p a.1 f) := by
  refine (stage_energy p hf l).mono fun j hj => ?_
  have h : Frame (shiftTo p j f) := hf.slide _
  obtain ⟨u,v,b⟩ := h.support
  obtain ⟨A,w,_⟩ := Sample.large (p := p) (n := 1) (v-u) Set.finite_empty
  have n : Narrow A.width (Set.Icc u v) :=
    ⟨u, Set.Icc_subset_Icc le_rfl (by linarith)⟩
  have g : WFit m A l (shiftTo p j f) := ⟨h,⟨_,n,b⟩,fun _ => hj⟩
  exact (eventually_ge_atTop A).mono fun _ e => g.incl e

end Eventual

section Tune

variable {X : Type} [AddCommGroup X]

lemma entry_late (l) (x : AinfC p) :
    ∀ᶠ a in late p, ∃ b : Stack p l a.2, Entry x a.1 a.2 b := by
  rw [late, eventually_curry_iff]
  exact Eventually.of_forall fun j => entry_eventually l x j

lemma factor_late [FG X] (l) (i : X →+ AinfC p) :
    ∀ᶠ a in late p, ∃ r : X →+ Stack p l a.2, ∀ x, Entry (i x) a.1 a.2 (r x) := by
  rw [late, eventually_curry_iff]
  exact Eventually.of_forall fun j =>
    eventually_factor ((proj p l j).toAddMonoidHom.comp i)
      (fun A : Sample p 1 => (Stack.map p l A.embed).toAddMonoidHom)
      (fun A => Stack.map_injective _ _ A.injective)
      (fun x => entry_eventually ..)

/-- The stack readings of `Reed.pilot` are available with parameters
in the valid W5 range: take sufficiently high ghost then sufficiently
large sample. -/
public theorem pilot_eventually [FG X] (m : Mode) (n : ℕ) (hf : Frame f) (i : X →+ AinfC p) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ A : Sample p 1 in atTop,
      WFit m A n (slide ((j : ℤ) * Real.log p) f) ∧
      ∃ r : X →+ Stack p n A, ∀ x l, A.embed ((r x).coeff l) = Ball.proj p 1
        (Tilt.sharpInt ((AG.pfrobEquiv _ p ^ (-(j : ℤ))) ((i x).coeff l))) := by
  have h := (fit_late p m hf n).and (factor_late n i)
  rw [late, eventually_curry_iff] at h
  refine h.mono fun j h' => h'.mono fun A ⟨w,r,e⟩ => ⟨w,r,fun x l => ?_⟩
  rw [← Stack.coeff_map, e x, coeff_proj]
  rfl

/-- Criterion witnessing a tone observation. -/
def pitched (l : ℕ) (f : Image) (i : X →+ AinfC p) (P : Echo B.geo X) : Prop :=
  ∃ (j : ℤ) (A : Sample p 1) (r : X →+ Stack p l A), WFit m A l (shiftTo p j f) ∧
    (∀ x, Entry (i x) j A (r x)) ∧ P = Echo.test r (O.stack A l (shiftTo p j f))

def tone (O : Optic B p m) (l : ℕ) (f : Image) : Vox B.geo (AinfC p) :=
  bell (pitched O l f)

local instance lateNeBot : NeBot (late p) := by
  constructor
  intro h
  have e : ∀ᶠ _ in late p, False := by simp [h]
  rw [late, eventually_curry_iff] at e
  exact e.exists.choose_spec.exists.choose_spec

variable [O.OK]

lemma compare_stage {i : X →+ AinfC p} {j k : ℤ} (le : j ≤ k) {A D : Sample p 1}
    (hj : WFit m A l (shiftTo p j f)) (hk : WFit m D l (shiftTo p k f))
    {r : X →+ Stack p l A} {s : X →+ Stack p l D}
    (hr : ∀ x, Entry (i x) j A (r x)) (hs : ∀ x, Entry (i x) k D (s x)) :
    Echo.test r (O.stack A l (shiftTo p j f)) = Echo.test s (O.stack D l (shiftTo p k f)) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, k = j + n := ⟨(k-j).toNat,by omega⟩
  obtain ⟨C,ha,hd⟩ := exists_ge_ge A D
  let r' := (Stack.map p l (Sample.incl ha)).toAddMonoidHom.comp r
  let s' := (Stack.map p l (Sample.incl hd)).toAddMonoidHom.comp s
  rw [test_eq (O.laws.stack_incl ha l hj) (s := r') (fun _ => rfl),
      test_eq (O.laws.stack_incl hd l hk) (s := s') (fun _ => rfl)]
  symm
  rw [show shiftTo p (j+n) f = slide (n * Real.log p) (shiftTo p j f) by
    simp [shiftTo, slide_slide, add_mul, add_comm]]
  refine test_eq (O.laws.stack_frob C l n (hj.incl ha)) fun x => ?_
  exact (Entry.frob n ((hs x).incl hd)).unique ((hr x).incl ha)

lemma tune_pitched (l) (hf : Frame f) : Tune (pitched O l f) where
  exists' i := by
    obtain ⟨a,h,r,e⟩ := ((fit_late p m hf l).and (factor_late l i)).exists
    exact ⟨_,_,_,r,h,e,rfl⟩
  unique := by
    rintro _ _ _ _ _ ⟨j,_,_,hj,hr,rfl⟩ ⟨k,_,_,hk,hs,rfl⟩
    cases le_total j k with
    | inl h => exact compare_stage O h hj hk hr hs
    | inr h => exact (compare_stage O h hk hj hs hr).symm
  comp := by
    rintro _ _ _ _ _ g _ ⟨_,_,r,h,e,rfl⟩
    exact ⟨_,_,r.comp g,h,fun x => e (g x),rfl⟩

lemma play [FG X] {A : Sample p 1} {j : ℤ} (h : WFit m A l (shiftTo p j f))
    {i : X →+ AinfC p} (r : X →+ Stack p l A) (e : ∀ x, Entry (i x) j A (r x)) :
    (tone O l f).run i = Echo.test r (O.stack A l (shiftTo p j f)) := by
  have hf : Frame f := by
    simpa [shiftTo, slide_slide] using h.toFrame.slide (-(j * Real.log p))
  exact bell_eq _ (tune_pitched O l hf) ⟨_,_,_,h,e,rfl⟩

lemma play_mul [FG X] {A : Sample p 1} {j : ℤ} (h : WFit m A l (shiftTo p j f))
    {i : X →+ AinfC p} (r : X →+ Stack p l A) (e : ∀ x, Entry (i x) j A (r x))
    {y : AinfC p} {b : Stack p l A} (eb : Entry y j A b) :
    (y • tone O l f).run i =
      Echo.test ((AddMonoidHom.mulLeft b).comp r) (O.stack A l (shiftTo p j f)) := by
  rw [Vox.acts, Vox.run_pull]
  exact play O h _ (fun x => eb.mul (e x))

end Tune

variable [O.OK]

attribute [local instance] lateNeBot

lemma tone_stable (l) (hf : Frame f) : (tone O l f).Stable := by
  intro y X _ _ i
  obtain ⟨a,h,⟨r,e⟩,b,hb⟩ :=
    ((fit_late p m hf l).and ((factor_late l i).and (entry_late l y))).exists
  rw [play_mul O h r e hb, play O h r e]
  exact test_le _ (O.laws.stack_stable _ _ b h) _

lemma tone_mono (l) {g} (hf : Frame f) (hg : Frame g) (le : f ≤ᵐ[rays] g) :
    tone O l f ≤ tone O l g := by
  intro _ _ _ i
  obtain ⟨a,h,k,r,e⟩ :=
    ((fit_late p m hf l).and ((fit_late p m hg l).and (factor_late l i))).exists
  rw [play O h r e, play O k r e]
  exact test_mono ((O.laws.glass_stack _ _).mono h k (slide_mono _ le)) _

lemma tone_slide (l) (hf : Frame f) (j : ℤ) :
    tone O l (shiftTo p j f) = (tone O l f).pull (boxPhi p j).toAddMonoidHom := by
  apply Vox.ext; intro _ _ _ i
  obtain ⟨a,h,r,e⟩ :=
    ((fit_late p m (hf.slide (j * Real.log p)) l).and (factor_late l i)).exists
  have k : shiftTo p a.1 (shiftTo p j f) = shiftTo p (a.1 + j) f := by
    simp [shiftTo, slide_slide, add_mul]
  change WFit _ _ _ (shiftTo p a.1 (shiftTo p j f)) at h
  rw [play O h r e, k, Vox.run_pull]
  rw [k] at h
  symm
  apply play O h
  intro x
  change Entry (boxPhi p j (i x)) _ _ _
  rw [Entry, boxPhi_eq, proj_frob, add_sub_cancel_right]
  exact e x

lemma tone_shift (n l : ℕ) (hf : Frame f) :
    (p ^ n : AinfC p) • tone O (n+l) f = tone O l f := by
  apply Vox.ext; intro _ _ _ i
  obtain ⟨a,h,r,e⟩ :=
    ((fit_late p m hf (n+l)).and (factor_late (n+l) i)).exists
  have k : l ≤ n+l := by omega
  let s := (Stack.trunc k).toAddMonoidHom.comp r
  rw [play O (h.truncate k) s (fun x => (e x).trunc k)]
  symm
  let b : Stack p (n+l) a.2 := p ^ n
  have eb : Entry ((p : AinfC p)^n) a.1 a.2 b := by simp [Entry,b]
  rw [play_mul O h r e eb]
  refine test_eq (O.laws.stack_thicken _ k h) fun x => ?_
  change Stack.thicken k (Stack.trunc k (r x)) = b * r x
  rw [Stack.thicken_trunc, Nat.add_sub_cancel]
  exact mul_comm ..

-- Two scalar identities repeated from WChip.ScalarAct
private theorem depth_root (x : unitBall (Tilt p (Cp p))) {d}
    (hd : Depth p x d) (j : ℕ) :
    Depth p (root p j x) (d / (p:ℝ)^j) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have eq : ‖root p j x‖ ^ (p^j) = ‖x‖ := by
    rw [← norm_pow, root_pow, sub_self, root_zero]
    exact Tilt.norm_sharp x.val
  apply pow_left_inj₀ (norm_nonneg _) (pRad_pos _ _).le (n := p^j) (by positivity) |>.mp
  rw [eq, hd.norm_eq, pRad, pRad, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    Nat.cast_pow, neg_mul, div_mul_cancel₀ _ (by positivity)]

private theorem shiftTo_spend (m : Mode) (p : ℕ) [Fact p.Prime] (j : ℕ) (d : ℝ) (f : Image) :
    shiftTo p j (spend m p d f) =
      spend m p (d / (p:ℝ)^j) (shiftTo p j f) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold shiftTo spend
  cases m
  · simp only [Int.cast_natCast, slide_fade, Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hp),
      div_mul_eq_mul_div]
  · simp only [div_eq_zero_iff, (show (p:ℝ)^j ≠ 0 by positivity), or_false]
    split <;> rfl

lemma tone_spend (l) (hf : Frame f) (r : ℚ) (hr : 0 < r) :
    boxBracket p r • tone O l f = tone O l (spend m p r f) := by
  have hd : Depth p (boxTilt p r) (r : ℝ) := by
    change ‖(boxTilt p r).val‖ = _
    rw [boxTilt_val p hr.le, Tilt.norm_scale]
  have ev : ∀ᶠ a in late p, Ball.proj p 1 (root p a.1 (boxTilt p r)) ∈ a.2 := by
    rw [late, eventually_curry_iff]
    exact Eventually.of_forall fun j => mem_eventually (Ball.proj p 1 (root p j (boxTilt p r)))
  apply Vox.ext; intro _ _ _ i
  obtain ⟨a,v,h,s,e⟩ :=
    (ev.and ((fit_late p m hf l).and (factor_late l i))).exists
  obtain ⟨b,eb⟩ := (a.2.mem_iff _).mp v
  have k : WFit m a.2 l (shiftTo p a.1 (spend m p r f)) := by
    rw [shiftTo_spend]
    exact h.spend p (by positivity)
  rw [boxBracket_eq, play_mul O h s e (Entry.teich _ _ eb.symm l), play O k s e, shiftTo_spend]
  symm
  exact test_eq (O.laws.stack_spend _ _ b _ _ eb.symm (depth_root _ hd _) h) (fun _ => rfl)

open scoped Echo.Console
variable [Echo.Console B]

lemma tone_scale (l) (hf : Frame f) : (tone O l f).Scale (l * ∫ x, f x ∂rays) where
  bound := by
    intro _ _ _ i
    obtain ⟨_,h,r,e⟩ := ((fit_late p m hf l).and (factor_late l i)).exists
    rw [Vox.size, play O h r e]
    simpa only [shiftTo, integral_slide] using mass_le (O.laws.glass_stack _ _) r h
  attain := by
    obtain ⟨a,h⟩ := (fit_late p m hf l).exists
    obtain ⟨_,_,fg,i,r,hr,e⟩ := probe
      (u := (proj p l a.1).toAddMonoidHom) (proj_surj p l a.1)
      (v := (Stack.map p l a.2.embed).toAddMonoidHom) (Stack.map_injective p l a.2.injective)
    refine ⟨_,_,fg,i,?_⟩
    rw [Vox.size, play O h (i := i) r e, mass (O.laws.glass_stack _ _) hr h]
    rw [shiftTo, integral_slide]

lemma tone_seen (l) (hf : Strip p f) :
    (tone O l f).Seen (Int.castAddHom _) := by
  obtain ⟨j,hj⟩ := (stage_energy p hf.toFrame l).exists
  obtain ⟨_,n,b⟩ := hf.band
  have h : WFit m (seed p) l (shiftTo p j f) :=
    ⟨hf.toFrame.slide _, ⟨_, (n.translate _).mono (seed p).log_le_width,b.slide _⟩, fun _ => hj⟩
  let r := Int.castAddHom (Stack p l (seed p))
  have e (x : ℤ) : Entry (Int.castAddHom (AinfC p) x) j (seed p) (r x) := by simp [Entry,r]
  have hr : Function.Surjective r := by
    intro y
    obtain ⟨z,rfl⟩ := (scalar_seed p l).2 y
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective z
    exact ⟨x,(map_intCast _ _).symm⟩
  apply (tone_scale O l hf.toFrame).seen
  rw [Vox.size, play O h r e, mass (O.laws.glass_stack _ _) hr h, shiftTo, integral_slide]

lemma tone_peel (l) (hf : Frame f) {t} (ht : 0 ≤ t) : Vox.Every fun i =>
    ((tone O l f).run i).drop t = (tone O l (MT.peel t f)).run i := by
  intro _ _ _ i
  obtain ⟨a,h,r,e⟩ := ((fit_late p m hf l).and (factor_late l i)).exists
  have k : WFit m a.2 l (shiftTo p a.1 (MT.peel t f)) := h.peel ht
  rw [play O h r e, play O k r e]
  exact Bell.peel (O.laws.glass_stack _ _) r h ht

lemma tone_lit (l) (hf : Frame f) {s : Cut} (hs : MeasurableSet s) {t} (ht : 0 ≤ t)
    (le : ∀ᵐ x ∂rays, f x ≤ patch s t x.1) : Vox.Lit B (tone O l f) s t := by
  intro _ _ _ i
  obtain ⟨a,h,r,e⟩ := ((fit_late p m hf l).and (factor_late l i)).exists
  rw [play O h r e]
  exact Bell.lit (O.laws.glass_stack _ _) r h (fun _ => h.congr) hs ht
    (ae_back _ (P := fun x => f x ≤ patch s t x.1) le)

lemma tone_sup (l) {g} (hf : Frame f) (hg : Frame g) :
    tone O l (f ⊔ g) = tone O l f ⊔ tone O l g := by
  apply Vox.ext; intro _ _ _ i
  obtain ⟨a,h,k,w,r,e⟩ :=
    ((fit_late p m hf l).and ((fit_late p m hg l).and
      ((fit_late p m (hf.sup hg) l).and (factor_late l i)))).exists
  rw [play O w r e, Vox.run_sup, play O h r e, play O k r e]
  exact Bell.sup (O.laws.glass_stack _ _) r h k w

end OAI.NumberTheory.Langlands.WeightMonodromy.Bell

end

/-!
# Finite Reed theorem

Transport the sector energy rule, then define the ordinary W3
Vox, and relate it to the W5 panel along theta using a finite ghost.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Bell

open EN MT WChip AddGroup Analysis.Langlands.Square Filter

variable {f g h : Image}

attribute [local instance] lateNeBot

section Charge

/-- Slide an energy budget. -/
def bend (d : ℝ) (e : Angle × ℝ → ℝ) :=
  fun x : Angle × ℝ => e (x.1, Real.exp d * x.2) / Real.exp d

lemma budget {s e} (b : Budget s f e) (d) : Budget s (slide d f) (bend d e) where
  nonneg a ha r hr := div_nonneg (b.nonneg a ha _ (by positivity)) (by positivity)
  zero a ha := by simp [bend, b.zero a ha]
  paid := by
    filter_upwards [ae_back d b.paid] with x hx ha
    have k := hx ha
    rw [radius_back] at k
    rwa [bend, div_le_iff₀' (Real.exp_pos _), ← mul_assoc]
  lsc := by
    have hc := b.lsc.comp (g := fun x : Angle × ℝ => (x.1, Real.exp d * x.2))
      (t := s ×ˢ Set.Ici 0) (by fun_prop)
      (fun _ hx => ⟨hx.1,mul_nonneg (Real.exp_pos _).le hx.2⟩)
    intro x hx y hy
    exact (hc x hx _ ((lt_div_iff₀ (Real.exp_pos d)).mp hy)).mono
      fun _ k => (lt_div_iff₀ (Real.exp_pos d)).mpr k

lemma charge_slide {s t} (c : Charge s t f g h) (d) :
    Charge s t (slide d f) (slide d g) (slide d h) := by
  obtain ⟨i,hs,ht,e,w,b,k,hc⟩ := c
  refine ⟨i,hs,ht,_,_,budget b _,budget k _, ?_⟩
  filter_upwards [ae_back d hc] with x hx hface a ha b hb r u hr hu e₁ e₂
  rw [radius_back] at hx
  rw [bend,bend,← add_div,le_div_iff₀' (Real.exp_pos d),← mul_assoc]
  refine hx hface a ha b hb _ _ (by positivity) (by positivity) ?_ ?_
  · rw [← mul_add,e₁]
  · rw [mul_assoc,mul_assoc,← mul_add,e₂,← mul_assoc]; rfl

end Charge

variable {p : ℕ} [Fact p.Prime] {B : Bank} {m : Mode} (O : Optic B p m) [O.OK]

section Panel

variable [Echo.Console B] {M : Model B}
open scoped Echo.Console
open Model

lemma ears_eventually (l : ℕ) (hf : Frame f) {u : Ω → AinfC p} (hu : M.FloorTap u) :
    ∀ᶠ a in late p, ∃ g : AinfC p → Stack p l a.2,
      WFit m a.2 l (shiftTo p a.1 f) ∧
      (∀ i, Entry (u i) a.1 a.2 (g (u i))) ∧
      (M.Hears (tone O l f) u ↔ M.Read (O.stack a.2 l (shiftTo p a.1 f)) (g ∘ u)) := by
  obtain ⟨X,_,_,j,w,e⟩ := source hu.cyl
  filter_upwards [fit_late p m hf l, factor_late l j] with a h ⟨r,k⟩
  refine ⟨r ∘ w,h,fun i => ?_,?_⟩
  · nth_rw 1 [← congrFun e i]
    exact k _
  · nth_rw 1 [← e]
    have t : M.FloorTap (w ∘ u) := hu.map w
    rw [hears_run t, play O h r k, ear_test t]
    rfl

lemma panel (l) : Vox.Panel B (tone O l) l where
  stable := tone_stable O l
  mono := tone_mono O l
  sup := tone_sup O l
  peel := tone_peel O l
  lit h s t := tone_lit O l h s t
  scale := tone_scale O l
  charge := by
    intro f g h hf hg hh s t c M u v hu hv eu ev
    have hw : M.FloorTap (u*v) := (eu.low.pair ev.low (.const _)).map (fun x => x.1 * x.2)
    obtain ⟨a,⟨b,kb,hb,eb⟩,⟨d,kd,hd,ed⟩,r,kr,hr,er⟩ :=
      ((ears_eventually O l hf eu.low).and
        ((ears_eventually O l hg ev.low).and (ears_eventually O l hh hw))).exists
    have eq : r ∘ (u*v) = (b ∘ u) * (d ∘ v) := funext fun i =>
      (hr i).unique ((hb i).mul (hd i))
    rw [er,eq]
    exact O.laws.stack_product _ _ kb kd kr (charge_slide c _) M _ _
      (hu.map b) (hv.map d) (eb.mp eu) (ed.mp ev)

end Panel

section Ordinary

variable {X : Type} [AddCommGroup X]

def stanza (f : Image) (i : X →+ Whole p) (P : Echo B.geo X) : Prop :=
  ∃ (n : ℕ) (A : Sample p n) (r : X →+ A),
    OFit m A f ∧ (∀ x, A.embed (r x) = Ball.proj p n (i x)) ∧
    P = Echo.test r (O.plain A f)

def line (O : Optic B p m) (f : Image) : Vox B.geo (Whole p) :=
  bell (stanza O f)

lemma in_sample (n) (x : Whole p) :
    ∀ᶠ A : Sample p n in atTop, ∃ y, A.embed y = Ball.proj p n x := by
  obtain ⟨C,h⟩ := Sample.exists_cover (Set.finite_singleton (Ball.proj p n x))
  exact (eventually_ge_atTop C).mono fun A ha => (A.mem_iff _).mp (ha (h _ rfl))

lemma in_stanza [FG X] (n) (i : X →+ Whole p) :
    ∀ᶠ A : Sample p n in atTop, ∃ r : X →+ A, ∀ x, A.embed (r x) = Ball.proj p n (i x) :=
  eventually_factor ((Ball.proj p n).toAddMonoidHom.comp i)
    (fun A : Sample p n => A.embed.toAddMonoidHom)
    Sample.injective (fun x => in_sample n (i x))

lemma strip_sample (m) (hf : Strip p f) : ∃ n, 0 < n ∧ ∀ A : Sample p n, OFit m A f := by
  obtain ⟨t,ht,h⟩ := hf.toFrame.energy_bound
  obtain ⟨n,hn⟩ := exists_nat_gt (t / Real.log p)
  exact ⟨n, Nat.cast_pos.mp ((div_nonneg ht (log_prime_pos p).le).trans_lt hn),
    fun A => hf.fit A fun _ => h.enlarge ((div_le_iff₀ (log_prime_pos p)).mp hn.le)⟩

lemma compare_plain {j n} {A : Sample p j} {D : Sample p n}
    (le : j ≤ n) (hj : OFit m A f) (hn : OFit m D f)
    {r : X →+ A} {s : X →+ D} {i : X →+ Whole p}
    (hr : ∀ x, A.embed (r x) = Ball.proj p j (i x))
    (hs : ∀ x, D.embed (s x) = Ball.proj p n (i x)) :
    Echo.test r (O.plain A f) = Echo.test s (O.plain D f) := by
  obtain ⟨C,ha,hd⟩ := exists_ge_ge A (D.down le)
  have k := hj.incl ha
  let r' := (Sample.incl ha).toAddMonoidHom.comp r
  refine Eq.trans (b := Echo.test r' (O.plain C f))
    (test_eq (O.laws.plain_reduce le_rfl A C (Sample.incl ha)
      (fun _ => (Ball.reduce_self ..).symm) hj k) (fun _ => rfl)) ?_
  symm
  refine test_eq (O.laws.plain_reduce le D C (Sample.incl hd ∘ D.reduce le)
    (fun _ => rfl) hn k) fun x => C.injective ?_
  change Ball.reduce p le (D.embed (s x)) = A.embed (r x)
  rw [hs,hr,Ball.reduce_proj]

lemma tune_stanza (hf : Strip p f) : Tune (stanza O f) where
  exists' i := by
    obtain ⟨n,_,k⟩ := strip_sample m hf
    obtain ⟨A,r,e⟩ := (in_stanza n i).exists
    exact ⟨_,n,A,r,k A,e,rfl⟩
  unique := by
    rintro _ _ _ _ _ ⟨j,_,_,hj,hr,rfl⟩ ⟨n,_,_,hn,hs,rfl⟩
    cases le_total j n with
    | inl h => exact compare_plain O h hj hn hr hs
    | inr h => exact (compare_plain O h hn hj hs hr).symm
  comp := by
    rintro _ _ _ _ _ g _ ⟨_,_,r,k,e,rfl⟩
    exact ⟨_,_,r.comp g,k,fun x => e (g x),rfl⟩

lemma line_eq [FG X] (hf : Strip p f) {n} {A : Sample p n} (k : OFit m A f)
    {i : X →+ Whole p} (r : X →+ A) (e : ∀ x, A.embed (r x) = Ball.proj p n (i x)) :
    (line O f).run i = Echo.test r (O.plain A f) :=
  bell_eq _ (tune_stanza O hf) ⟨_,_,r,k,e,rfl⟩

lemma spend_le (m) (hf : Strip p f) {d : ℝ} (hd : 0 ≤ d) :
    spend m p d f ≤ᵐ[rays] f := by
  cases m
  · exact hf.toFrame.fade_le (mul_nonneg hd (log_prime_pos p).le)
  · rw [spend]
    split
    · exact EventuallyLE.rfl
    · exact hf.nonneg

open scoped Echo.Console

lemma line_stable [Echo.Console B] (hf : Strip p f) : (line O f).Stable := by
  intro y
  by_cases hy : y = 0
  · rw [hy,Vox.act_zero]
    exact bot_le
  obtain ⟨d,hd⟩ := exists_depth p hy
  have hd0 : 0 ≤ d := hd.deep_iff.mp (deep_zero_iff.mpr y.prop)
  obtain ⟨n,_,k⟩ := strip_sample m hf
  intro _ _ _ i
  obtain ⟨A,⟨r,e⟩,c,hc⟩ := ((in_stanza n i).and (in_sample n y)).exists
  let s := (AddMonoidHom.mulLeft c).comp r
  have es (x) : A.embed (s x) = Ball.proj p n ((AddMonoidHom.mulLeft y).comp i x) := by
    change A.embed (c * r x) = Ball.proj p n (y * i x)
    rw [map_mul,hc,e,map_mul]
  rw [Vox.acts, Vox.run_pull, line_eq O hf (k A) s es, line_eq O hf (k A) r e,
    ← test_eq (O.laws.plain_spend A c y d hc.symm hd (k A)) (r := r) (s := s) (fun _ => rfl)]
  exact test_mono ((O.laws.glass_plain A).mono ((k A).spend p hd0) (k A) (spend_le m hf hd0)) _

lemma ghost (hf : Strip p f) :
    ∃ n, (line O f).pull (Ainf.theta p (Cp p)).toAddMonoidHom ≤ tone O n f := by
  obtain ⟨n,hn,k⟩ := strip_sample m hf
  refine ⟨n, ?_⟩
  intro _ _ _ i
  have ev : ∀ᶠ a in late p, n ≤ a.1 := by
    rw [late, eventually_curry_iff]
    exact (eventually_ge_atTop n).mono fun _ h => Eventually.of_forall fun _ => h
  obtain ⟨⟨j,A⟩,hj,h,r,e⟩ :=
    (ev.and ((fit_late p m hf.toFrame n).and (factor_late n i))).exists
  let g := ((Stack.ghost hn (show n ≤ j from hj)).comp (Stack.map p n A.embed))
  let C := Sample.ofMap g
  let q := (C.codRestrict g (fun _ => ⟨_,rfl⟩)).toAddMonoidHom
  have eq (x) : C.embed ((q.comp r) x) = Ball.proj p n
      ((Ainf.theta p (Cp p)).toAddMonoidHom.comp i x) := by
    change Stack.ghost hn hj (Stack.map p n A.embed (r x)) = _
    rw [e x,ghost_proj]
    rfl
  rw [Vox.run_pull,line_eq O hf (k C) _ eq,play O h r e]
  have sj : shiftTo p j f = slide (j * Real.log p) f := by simp [shiftTo]
  change WFit m A n (shiftTo p j f) at h
  change _ ≤ Echo.test r (O.stack A n (shiftTo p j f))
  rw [sj] at h ⊢
  exact test_le q (O.laws.stack_ghost hn hj A C q (fun _ => rfl) (k C) h) r

end Ordinary

/-- Construction of the scalar Reed used for jets. -/
public theorem build [Echo.Console B] : Nonempty (Reed O) := ⟨{
  tone := tone O
  panel := panel O
  seen n := tone_seen O n
  shift n k := tone_shift O n k
  spend n := tone_spend O n
  slide n := tone_slide O n
  pilot := by
    intro n f _ A j h _ _ _ i r e
    apply play O (show WFit m A n (shiftTo p j f) from h)
    exact fun x => Stack.ext fun l => by rw [Stack.coeff_map, coeff_proj]; exact e x l
  note := line O
  stable := line_stable O
  read := by
    intro f hf n A k _ _ _ i r e
    exact line_eq O hf k r fun x => (e x).symm
  listen := ghost O
}⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Bell
