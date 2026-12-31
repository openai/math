module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Mill.Energy
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Gear
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.RayGear
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Bath
import OAI.NumberTheory.Langlands.BandMeasure
import OAI.NumberTheory.Langlands.BandGrid
import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Basic

/-!
# Sensors on original rays

At every lab the specialization of the chamber sensor reads the
echo on the difference, at every temperature.

We use adjacent-piece additivity. At a given lab the result is
direct for each short subinterval of the sensor: specialization
matches a concrete reading. For longer intervals:

* At high temperature we can read the whole interval by using the
  midpoint of the half-interval sensor specializations (taken at
  effectively twice the temperature). This needs interpolation
  and the **cofactor** property (join with bounded additive
  temperature loss) of the echo.
* On radial contraction back to fixed temperature we obtain the
  desired reading on the full sensor specialization. Here we use
  the entropy theorem on specialization of finite-height points
  (additivity in Tits directions) in the form `RayGear.sun_mid`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open ArithmeticGeometry.Langlands

open EN MT _root_.NumberField Filter Real
open scoped Topology

section
variable {G : Geo finiteKit} {X : L} {R : Type} [AddCommGroup R]
  {x y : State G X} {P : Echo G R} {f : X → R}

structure Watch (x : State G X) (P : Echo G R) (f : X → R) : Prop where
  low : LowAll x 0
  read : P.Reads x f

namespace Watch

variable [Gear] [Echo.API G]

lemma contract {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {Q : Echo G R} (c : P.ContractsTo t Q) (h : Watch x P f) :
    Watch (interp 0 x t) Q f :=
  ⟨Gear.low_interp low_origin h.low ht,reads_contract ht c h.low h.read⟩

omit [Gear] in
lemma limit {z : ℝ → State G X} (t : Tendsto z atTop (𝓝 x))
    (h : ∀ᶠ s in atTop, Watch (z s) P f) : Watch x P f := by
  have lim (A : AL) (r : Em G A) (g : X → A)
      (v : ∀ᶠ s in atTop, Sees r (z s) g) : Sees r x g := by
    rw [sees_iff]
    apply le_antisymm _ (miss_nonneg ..)
    have ht : Tendsto (fun s => 2 * dist x (z s)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := x) |>.dist t).const_mul 2
    apply ge_of_tendsto ht
    filter_upwards [v] with s hv
    simpa only [hv.zero,add_zero] using miss_le r x (z s) g
  have low : LowAll x 0 :=
    fun A g => lim A (Em.c G A 0) g (h.mono fun _ ht => ht.low A g)
  exact ⟨low,(P.display_rep.reads_iff low).mpr (lim _ P.display.e _
    (h.mono fun _ ht => (P.display_rep.reads_iff ht.low).mp ht.read))⟩

lemma mix [RayGear] (Q : ℝ → Echo G R)
    (c : ∀ t r, 0 ≤ t → r ∈ Set.Icc (0:ℝ) 1 → (Q t).ContractsTo r (Q (r*t)))
    {u v s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hx : Watch x (Q u) f) (hy : Watch y (Q v) f) :
    Watch (interp x y s) (Q ((1-s)*u+s*v)) f := by
  let t := u+v+1
  have pos : 0 < t := by dsimp [t]; positivity
  have fu : u/t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one pos).mpr (by dsimp [t]; linarith)⟩
  have fv : v/t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one pos).mpr (by dsimp [t]; linarith)⟩
  have ft : (1-s)*(u/t)+s*(v/t) ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨s0,s1⟩ := hs
    obtain ⟨u0,u1⟩ := fu
    obtain ⟨v0,v1⟩ := fv
    constructor <;> nlinarith
  have ctr := fun r h => (c t r pos.le h).atFit (Q t).display_rep.fits
  obtain ⟨a,ea⟩ := ctr _ fu
  obtain ⟨b,eb⟩ := ctr _ fv
  obtain ⟨d,ed⟩ := ctr _ ft
  rw [div_mul_cancel₀ _ pos.ne'] at a ea b eb
  have e : ((1-s)*(u/t)+s*(v/t))*t = (1-s)*u+s*v := by field_simp
  rw [e] at d ed
  have low := Gear.low_interp hx.low hy.low hs
  refine ⟨low,(d.rep.reads_iff low).mpr ?_⟩
  rw [← ed, ← RayGear.radial _ fu fv hs, ea, eb]
  exact Gear.emit_interp ((a.rep.reads_iff hx.low).mp hx.read)
    ((b.rep.reads_iff hy.low).mp hy.read) hs

end Watch
end

lemma plate_disk {t : ℝ} (a b) (ht : 0 ≤ t) :
    t • diskImage a b = Slots.plate (Set.Ico a b) Set.univ t := by
  funext y
  by_cases hy : y.2 ∈ Set.Ico a b
  · rw [Pi.smul_apply,diskImage,Set.indicator_of_mem hy, Slots.plate,
      Set.indicator_of_mem (show y ∈ Set.univ ×ˢ _ from ⟨trivial,hy⟩)]
    simp [ht]
  · rw [Pi.smul_apply,diskImage,Set.indicator_of_notMem hy, Slots.plate,
      Set.indicator_of_notMem (by exact fun h => hy h.2), smul_zero]

private lemma approx {K : GField} {p : Nat.Primes} (τ : K →+* Cp p) {n : ℕ}
    (hn : 0 < n) (x : 𝓞 K) :
    ‖τ x - (Sample.ofField τ n).lift (Sample.refract τ n x)‖ ≤ exp (-depthBudget p n) := by
  have e : MT.Ball.proj p n (integerMap τ x) =
      MT.Ball.proj p n ((Sample.ofField τ n).lift (Sample.refract τ n x)) := by simp
  have h := ((MT.Ball.eq_iff hn).mp e).norm_le
  rw [pRad,rpow_def_of_pos (by exact_mod_cast p.property.pos),mul_comm,neg_mul] at h
  exact h

lemma Mill.optical [OpticAPI] (M : Mill) (i) :
    OpticalLaw (M.input i) (makeOptic (M.input i)) :=
  OpticAPI.base _ (M.D.rated ..)


namespace Chamber

variable {R : Request} (C : Chamber R) (i : Option R.M.ι)

private def Valid (a b : ℝ) : Prop :=
  ∀ t, 0 ≤ t → Watch (C.ray i a b t) (R.window i a b t) C.ψ

open Tensor in
private lemma short [Bose.FreshAPI] [OpticAPI] {a b}
    (lt : a < b) (width : b-a ≤ log C.q)
    (sh : b-a ≤ log ((R.M.site i).p:ℕ)) : C.Valid i a b := by
  intro t ht
  let p := (R.M.site i).p
  have lp : 0 < log (p:ℕ) := log_pos (by exact_mod_cast p.property.one_lt)
  let r := log (p:ℕ)*exp a
  have pos : 0 < r := mul_pos lp (exp_pos _)
  obtain ⟨n,hn⟩ := exists_nat_gt (t/r)
  have hn' : 0 < n := by exact_mod_cast (div_nonneg ht pos.le).trans_lt hn
  have bd : t ≤ depthBudget p n * exp a := by
    rw [depthBudget,mul_assoc]; exact (div_lt_iff₀ pos).mp hn |>.le
  have budget := fun _ : Mode.base = .base => bd
  let τ := (R.σ i).comp R.g.toRingHom
  let A := Sample.ofField τ n
  let s := Slots.plate (Set.Ico a b) Set.univ t
  obtain ⟨q,hq,fresh⟩ := C.fresh i
  have w : b-a ≤ log q := sh.trans (log_le_log (by exact_mod_cast p.property.pos) (by exact_mod_cast hq))
  have eq := C.disk.at_place lt width (R.M.site i) (R.M.site_mem i) fresh w ht
  rw [plate_disk _ _ ht] at eq
  have rayLaw := (R.M.optical i).ray

  have slot := (R.M.D.rated _ (R.M.site_mem i)).slot fresh
  have mask : ∃ I, Narrow (log q) I ∧ Mask s I :=
    ⟨_,narrow_Icc w,Slots.mask_plate measurableSet_Ico Set.Ico_subset_Icc_self
      MeasurableSet.univ _⟩
  have energy : EnergyLE s (depthBudget p n) :=
    Slots.energyLE_plate (by unfold depthBudget; positivity) (fun _ h => h.1) bd
  rw [ray,eq]
  refine ⟨rayLaw.low C.Y slot mask,?_⟩
  have pr := (R.M.physical i).prism R.K (R.σ i)
  rw [Request.window,pr.box_one A (Sample.refract τ n).toAddMonoidHom _
    (fun _ => rfl) sh MeasurableSet.univ budget]
  exact Echo.reads_test.mpr (fun _ => rayLaw.sees C.Y slot A
    (Slots.oFit_plate A MeasurableSet.univ sh budget) mask energy _
    (fun _ x => approx τ hn' (C.ψ x)))

private lemma surcharge (a b c) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ t, R.window i a c t ≤
      R.window i a b (t+d) ⊔ R.window i b c (t+d) := by
  let J := fun p : Bool => if p then Band.one R.g a b else .one R.g b c
  let I : Finset Bool := {true,false}
  have le : Band.one R.g a c ≤ I.sup J := by
    simp only [I,Finset.sup_insert,Finset.sup_singleton,J,↓reduceIte,Bool.false_eq_true]
    rintro ⟨u,x⟩ ⟨⟨ha,hc⟩,e⟩
    rcases lt_or_ge u b with h|h
    · exact Or.inl ⟨⟨ha,h⟩,e⟩
    · exact Or.inr ⟨⟨h,hc⟩,e⟩
  obtain ⟨d,hd,cf⟩ := (R.M.physical i).cofactor R.K (R.σ i) rfl I J _ le
  refine ⟨d,hd,fun t => ?_⟩
  simpa only [I,Finset.sup_insert,Finset.sup_singleton,J,↓reduceIte,Bool.false_eq_true]
    using! cf Set.univ t

end Chamber

lemma Request.window_mix [Gear] [RayGear] {R : Request} [R.M.Energy]
    {i : Option R.M.ι} {a b u v s} {X : L} {f : X → 𝓞 R.K} {x y}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hx : Watch x (R.window i a b u) f) (hy : Watch y (R.window i a b v) f) :
    Watch (interp x y s) (R.window i a b ((1-s)*u+s*v)) f := by
  let : Echo.API (R.M.D.W.loc (R.M.site i)) := (Mill.Energy.here (M := R.M) i).echo
  exact Watch.mix _ (fun t r _ h => (R.geo i).box_contracts _ _ _ _ h.1 h.2)
    hu hv hs hx hy

private lemma watch_zero {R : Request}
    {i : Option R.M.ι} {X : L} {f : X → 𝓞 R.K} {x : State (R.M.D.W.loc (R.M.site i)) X}
    (lo : LowAll x 0) (a b : ℝ) :
    Watch x (R.window i a b 0) f :=
  ⟨lo,((R.geo i).box_bound _ _ _ _).2 (by simpa using lo)⟩

namespace Chamber

variable {R : Request} (C : Chamber R) (i : Option R.M.ι)
variable [Gear] [RayGear] [R.M.Energy]

private lemma glue {a b c} (ab : a < b) (bc : b < c)
    (width : c-a ≤ log C.q) (l : C.Valid i a b) (r : C.Valid i b c) :
    C.Valid i a c := by
  let : Echo.API (R.M.D.W.loc (R.M.site i)) := (Mill.Energy.here (M := R.M) i).echo
  obtain ⟨d,hd,cf⟩ := surcharge i a b c
  have hp : 0 < R.M.D.W.wt (R.M.site i) := by
    rw [R.M.D.wt]
    exact Place.weight_pos _
  have hl : R.M.D.W.height (C.disk.val a b) < ⊤ :=
    (C.disk.height ab (by linarith)).trans_lt (EReal.coe_lt_top _)
  have hr : R.M.D.W.height (C.disk.val b c) < ⊤ :=
    (C.disk.height bc (by linarith)).trans_lt (EReal.coe_lt_top _)
  intro t ht
  rw [ray,C.disk.add ab bc width]
  apply Watch.limit (RayGear.sun_mid _ _ hp _ _ hl hr d ht)
  filter_upwards [eventually_gt_atTop t] with u hu
  have pos := ht.trans_lt hu
  have k : 0 ≤ 2*(u+d) := by positivity
  have lx := l _ k
  have rx := r _ k
  let m := interp (C.ray i a b (2*(u+d))) (C.ray i b c (2*(u+d))) (1/2)
  have tr : 1/2 ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

  have left := Request.window_mix k le_rfl tr lx (watch_zero rx.low _ _)
  have right := Request.window_mix le_rfl k tr (watch_zero lx.low _ _) rx
  rw [show (1-1/2)*(2*(u+d))+1/2*0 = u+d by ring] at left
  rw [show (1-1/2)*0+1/2*(2*(u+d)) = u+d by ring] at right
  have watch : Watch m (R.window i a c u) C.ψ :=
    ⟨left.low, Echo.le_def.mp (cf u) ⟨left.read,right.read⟩⟩
  have frac : t/u ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one pos).mpr hu.le⟩
  refine Watch.contract frac ?_ watch
  have e : (R.window i a c u).ContractsTo (t/u) (R.window i a c ((t/u)*u)) :=
    (R.geo i).box_contracts _ _ _ _ frac.1 frac.2
  rw [div_mul_cancel₀ _ pos.ne'] at e
  exact e

open Tensor
variable [Bose.FreshAPI] [OpticAPI]

private lemma cover (n : ℕ) {a b : ℝ}
    (ab : a < b) (width : b-a ≤ log C.q) (span : 2*(b-a) ≤ n) :
    C.Valid i a b := by
  induction n generalizing a b with
  | zero => push_cast at span; linarith
  | succ n ih =>
    rcases le_or_gt (b-a) (1/2) with h|h
    · exact C.short i ab width (h.trans (log_half _))
    · have left : a < a+1/2 := by linarith
      have right : a+1/2 < b := by linarith
      push_cast at span
      exact C.glue i left right width
        (C.short i left (by linarith)
          (le_trans (by linarith : a+1/2-a ≤ 1/2) (log_half _)))
        (ih right (by linarith) (by linarith))

lemma watch_sun {t} (ht : 0 ≤ t) :
    Watch (C.sun i t) (R.lEcho i t) C.ψ :=
  C.cover i _ R.ab C.wide (Nat.le_ceil _) t ht

end Chamber
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
