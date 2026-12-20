/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Twin
public import OAI.NumberTheory.RankCircuits.MW.Rotor.Stingy
public import OAI.NumberTheory.RankCircuits.MW.Rotor.Interface

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

variable {R} {x : C.Loop} {z : Ink} {n : ℕˢ} {a b : Card C.E} {t : ℝˢ}
  {F : S.V.Flag}

theorem observer {v : C.Line} (p : C.Soft v) : Observer S x (C.listen S.s v) :=
  fun _ _ _ m _ s => comm_listen S.live p (s.soft (modestPost m))

theorem observer_pulse {P N : S.V.Flag}
    (leak : ∀ d, Observer S x d → P.leak d P + N.leak d N ≤ 2 * F.leak d F)
    (y : C.Loop) (b : Bool) :
    R.pulse y b P + R.pulse y b N ≤ 2 * R.pulse y b F := by
  have l := leak _ (observer (C.quiet_basic _ y b))
  simp only [pulse_eq,fee]
  cash only [l,R.pos,S.dim_pos]

theorem relay {X Y Z : S.V.Flag} {r}
    (p : X.d₁ Y / S.V.dim ≺ₐ[r] 1) (q : Y.d₁ Z / S.V.dim ≺ₐ[r] 1) :
    X.d₁ Z / S.V.dim ≺ₐ[r] 1 := by
  trop -triggers only [p,q,X.d₁_triangle Y Z, X.d₁_nonneg Z,S.dim_pos]

namespace Flight
local notation "A" => C.play S.s (C.draw x a)
local notation "B'" => C.play S.s (C.draw x b)
local notation "U" => Split.up A B' F
local notation "D" => Split.down A B' F

variable (g : R.Flight x z n a b t)
include g


theorem qa : C.Quiet S.k.f (C.draw x a) := g.signed.gentle (modestPost g.paid.2)
theorem qb : C.Quiet S.k.f (C.draw x b) := g.signed_b.gentle (modestPost g.paid.2)
theorem wa : C.Works (C.draw x a) := ⟨g.qa.mono (by trop),g.ratio.bright _⟩
theorem wb : C.Works (C.draw x b) := ⟨g.qb.mono (by trop),g.ratio_b.bright _⟩

theorem leak (d) (o : Observer S x d) :
    (U).leak d U + (D).leak d D ≤ 2 * F.leak d F := by
  rw [add_comm]
  refine g.pencil.split_loss _ _ _ ?_ ?_
  · rw [g.wa.sound S.live]
    exact (o a g.paid.1 g.paid.2 g.wa.bright g.signed).eq
  · rw [g.wb.sound S.live]
    exact (o b g.paid.1 g.paid.2 g.wb.bright g.signed_b).eq

theorem ratio_hom : (Split.ratio A B').hom = C.listen S.s (C.draw x (b/a)) := by
  have e : C.draw x (b/a) = (C.draw x a)⁻¹ * C.draw x b := by
    standardize; ext; simp [div_eq_mul_inv,mul_comm]
  rw [e, ← (g.wa.inv.mul g.wb).sound S.live,play_mul S.live g.wa.inv g.wb,play_inv S.live g.wa]
  rfl

variable (w : R.Stingy x F (R.spin n))
include w


theorem ratio_le :
    F.leak (Split.ratio A B').hom F / S.V.dim ≤ₐ[S.D.r]
      R.spin n * C.fee S.s F (C.basic x false) +
        2 * C.fee S.s F (C.basic x true) := by
  rw [g.ratio_hom]
  have u := g.ratio_ba.unary le_rfl x
  have eq : ((n^2:ℕˢ):ℝˢ) = (n:ℝˢ)^2 := by standardize; simp
  have q : C.Quiet S.k.f (C.draw x (b/a)) := by
    rw [show C.draw x (b/a) = C.draw x b / C.draw x a by standardize; rfl]
    exact g.qb.div g.qa
  have l := w.rest.unary (by rw [eq]; trop -triggers only [g.n_good.2]) u q
  rw [eq] at l
  exact l

theorem ratio_tiny : F.leak (Split.ratio A B').hom F / S.V.dim ≺ₐ[R.B] 1 := by
  have nn := F.leak_nonneg (Split.ratio A B').hom F
  rtrop only [nn,S.dim_pos,g.ratio_le w,w.tiny false,w.fee true]

private theorem small : ((2*n^2:ℕˢ):ℝˢ) ≼ₐ[R.b.v] (R.spin n).val := by
  rw [show ((2*n^2:ℕˢ):ℝˢ) = 2*(n:ℝˢ)^2 by standardize; simp]
  have h := w.one
  unfold spin at *
  rtrop only [h,g.n_good.2]

private theorem small_one : ((1:ℕˢ):ℝˢ) ≼ₐ[R.b.v] (R.spin n).val := by
  rw [show ((1:ℕˢ):ℝˢ) = 1 by standardize; simp]
  rtrop only [w.one]

theorem plus : (U).d₁ ((C.play S.s (C.lamp x z)).move F) / S.V.dim ≺ₐ[R.B] 1 := by
  refine relay (Y:= (A).move F) ?_ ?_
  · rw [Flag.d₁_comm,g.pencil.up_close]
    exact g.ratio_tiny w
  · exact w.compare g.ratio g.mark.main.ratio g.qa (g.mark.quiet _) (g.small w) (g.small_one w)

theorem minus : (D).d₁ ((C.play S.s (C.lamp x (-z))).move F) / S.V.dim ≺ₐ[R.B] 1 := by
  refine relay (Y:= (A).symm.move F) ?_ ?_
  · rw [Flag.d₁_comm,g.pencil.down_close]
    exact g.ratio_tiny w
  · have e : C.draw x a⁻¹ = (C.draw x a)⁻¹ := by standardize; rfl
    have f := w.compare g.ratio.inv g.mark.neg.main.ratio (by rw [e]; exact g.qa.inv)
      (g.mark.neg.quiet _) (g.small w) (g.small_one w)
    rw [e,play_inv S.live g.wa] at f
    exact f


omit g w in
private theorem mul_bound {u v l m r : C.G.R} (e : u =ₐ[r] v) (f : l ≤ₐ[r] m)
    (sm : l ≼ₐ[r] 1) (vm : v ≼ₐ[r] 1) (nn : 0 ≤ v) : u * l ≤ₐ[r] v * m := by
  xtrop -triggers only [e,f,sm,vm,nn,(u-v)*l,v*(m-l)]

theorem charge {c} (k : R.Cap c) (f : F.box c) (cheap : S.height F ≼ₐ[S.D.r] 1) :
    S.height U + S.height D ≤ₐ[S.D.r]
      2 * (S.height F + R.charge z *
        (R.pulse x false F + 2 * R.pulse x true F / R.spin n)) := by
  rw [add_comm]
  have raw := g.pencil.split_cost S.levy S.dim S.rate f k.1
    (by change _ ≼ₐ[S.D.r.val] 1; rtrop only [k.2,R.below]) cheap
  apply raw.trans
  change 2*(S.height F + _) ≤ₐ[S.D.r] _
  have l := mul_bound g.fare (g.ratio_le w)
    (by rtrop only [g.ratio_tiny w])
    (by rtrop only [R.high,w.one,g.mark.le]) (by trop -triggers only [R.pos,w.one,g.mark.le])
  rw [pulse_eq,pulse_eq]
  have e (u v : C.G.R) : (R.p*R.charge z/R.spin n)*(R.spin n*u+2*v) =
      R.charge z * (R.p*u + 2*(R.p*v)/R.spin n) := by
    field_simp [(zero_lt_one.trans_le w.one).ne']
  rw [e] at l
  trop -triggers only [l]

theorem modest {c} (k : R.Cap c) (f : F.box c) (h : S.height F ≺ₐ[R.B] R.p) :
    S.height U ≺ₐ[R.B] R.p ∧ S.height D ≺ₐ[R.B] R.p := by
  have l := g.charge w k f (by rtrop only [h,R.high])
  rtrop only [l,h,w.pulse false,w.pulse true,g.mark.le,w.one,
      S.height_nn U,S.height_nn D,R.high]

theorem deal {c} (k : R.Cap c) (f : F.box c) (h : R.Ready x F)
    (hi : 1 ≺ₐ[R.B] R.spin n) : R.Deal x c z F U D := by
  have c := g.charge w k f (by rtrop only [h.height])
  have sharp : S.height U + S.height D ≤ₐ[R.B]
      2 * (S.height F + R.charge z * R.pulse x false F) := by
    xrtrop only [c,hi,g.mark.le,h.pulse true,R.charge z * (2 * R.pulse x true F / R.spin n)]
  have sm : S.height U ≼ₐ[R.B] 1 ∧ S.height D ≼ₐ[R.B] 1 := by
    trop -triggers only [sharp,h.height,h.pulse false,g.mark.le,S.height_nn U,S.height_nn D]
  have pw (i) : R.pulse x i U ≼ₐ[R.B] 1 ∧ R.pulse x i D ≼ₐ[R.B] 1 := by
    trop -triggers only [observer_pulse (R:=R) (g.leak (F:=F)) x i,h.pulse i,
      R.pulse_nn x i U,R.pulse_nn x i D]
  exact ⟨⟨Split.up_box _ _ f,g.plus w,sm.1,fun i => (pw i).1⟩,
    ⟨Split.down_box _ _ f,g.minus w,sm.2,fun i => (pw i).2⟩,sharp,g.leak⟩

end Flight

private theorem raw_size {E} (j : EC.Job E) (x : ℝ) (p : 1 ≤ x) (q : x ≤ j.d) :
    ∃ n : ℕ, 0 < n ∧ n^2 ∣ j.d ∧ (n:ℝ)^3 ≤ x ∧ x ≤ (n:ℝ)^3 * (E.ℓ : ℝ)^3 := by
  have o := E.ell.prop.one_lt
  have r : 1 < (E.ℓ : ℝ) := by exact_mod_cast o
  obtain ⟨k,l,h⟩ := exists_nat_pow_near p (one_lt_pow₀ r (by norm_num : 3 ≠ 0))
  rw [pow_right_comm] at l
  rw [pow_succ,pow_right_comm] at h
  refine ⟨E.ℓ ^ k,pow_pos (Nat.zero_lt_of_lt o) _, ?_,by simpa using l,by simpa using h.le⟩
  have d := l.trans q
  rw [←pow_mul,EC.Job.d,Nat.cast_pow] at d
  have t := (pow_right_strictMono₀ r).le_iff_le.mp d
  rw [←pow_mul]
  exact pow_dvd_pow _ (by omega)

variable (R)
theorem size :
    ∃ n : ℕˢ, 0 < n ∧ n^2 ∣ Igneous.masterN C.E ∧
      ((n:ℝˢ)^3 ≼ 1/R.η ∧ 1/R.η ≼ (n:ℝˢ)^3) := by
  have p : 1 ≤ 1/R.η := by trop
  have q : 1/R.η ≤ Igneous.masterN C.E := by
    trop [R.grid]
  obtain ⟨n,o,d,l,u⟩ :
      ∃ n : ℕˢ, 0 < n ∧ n^2 ∣ Igneous.masterN C.E ∧
      (n:ℝˢ)^3 ≤ 1/R.η ∧ 1/R.η ≤ (n:ℝˢ)^3 * std ((C.E.ℓ:ℝ)^3) := by
    standardize with p q

    norm_num at *
    exact raw_size _ _ p q
  exact ⟨n,o,d,by trop⟩

theorem brokers : R.Brokers := by
  intro x c z F k m f h
  obtain ⟨n,p,d,size⟩ := R.size
  have pn : 1 ≤ (n:ℝˢ) := by standardize with p; exact_mod_cast p
  have r : S.r.Mod n := by trop
  have dv : n ∣ Igneous.masterN C.E := by
    standardize with d
    exact dvd_trans (dvd_pow_self _ (by norm_num : 2 ≠ 0)) (by simpa using d)
  have hi : 1 ≺ₐ[R.B] R.spin n := by unfold spin; rtrop
  have sm : R.spin n ≺ₐ[R.B] R.p := by unfold spin; rtrop
  have o : 1 ≤ R.spin n := by unfold spin; rtrop
  exact ⟨_,_,(m.flight x dv p r).deal (h.stingy f k o sm) k f h hi⟩
