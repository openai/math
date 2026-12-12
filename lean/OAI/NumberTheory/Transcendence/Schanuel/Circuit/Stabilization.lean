module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Stable
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Profile
import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Geodesic

/-!
# Stabilization of markets

Final stage of the stabilization construction: lattice, calls and
pricing, proved by transfer / common-background approximations.

We also lift calls and tails as independent Lipschitz scalar
operations (<-- uniform estimates, allowing us also to control
decay at infinity). This is to establish the pricing law *and*
separation: strict monotonicity of volume.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

open ShiftedLattice CAT Filter
open scoped Topology

namespace Particle.Profile

variable {R : Type*} [GateSystem R] [Coherent R]
variable (X : R → Type*) [Wires X]
variable [∀ A, MetricSpace (X A)] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
variable [∀ A, Priced (X A)] [LatticeAction X]

attribute [local instance] LatticeAction.rig

def joinOp : Operation X where
  op x y := x ⊔ y
  cost := dist_sup_le
  spectator := LatticeAction.sup_pack
  gate := LatticeAction.run_sup

def meetOp : Operation X where
  op x y := x ⊓ y
  cost := dist_inf_le
  spectator := LatticeAction.inf_pack
  gate := LatticeAction.run_inf

def shiftOp (s : ℝ) : Operation X where
  op x _ := shift x s
  cost x y z w := by
    rw [dist_shift]; exact le_add_of_nonneg_right dist_nonneg
  spectator x _ := LatticeAction.shift_pack x s
  gate g x _ := LatticeAction.run_shift g x s

variable {X} {A B : R}
variable {F : Facet X} {x y : ∀ n, X (A ◇ F.bath n)} {f g : Profile X A}

section

local instance : Max (Profile X A) := ⟨(joinOp X).lift⟩
local instance : Min (Profile X A) := ⟨(meetOp X).lift⟩

theorem Displays.sup (hx : Displays F x f) (hy : Displays F y g) :
    Displays F (fun n => x n ⊔ y n) (f ⊔ g) :=
  hx.lift hy (joinOp X)

theorem Displays.inf (hx : Displays F x f) (hy : Displays F y g) :
    Displays F (fun n => x n ⊓ y n) (f ⊓ g) :=
  hx.lift hy (meetOp X)

@[implicit_reducible] def lat : Lattice (Profile X A) :=
  Lattice.mk'
    (fun f g => by
      obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
      exact (hx.sup hy).eq (hy.sup hx) fun _ => sup_comm ..)
    (fun f g h => by
      obtain ⟨F,x,y,z,hx,hy,hz⟩ := displays_three f g h
      exact ((hx.sup hy).sup hz).eq (hx.sup (hy.sup hz)) fun _ => sup_assoc ..)
    (fun f g => by
      obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
      exact (hx.inf hy).eq (hy.inf hx) fun _ => inf_comm ..)
    (fun f g h => by
      obtain ⟨F,x,y,z,hx,hy,hz⟩ := displays_three f g h
      exact ((hx.inf hy).inf hz).eq (hx.inf (hy.inf hz)) fun _ => inf_assoc ..)
    (fun f g => by
      obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
      exact (hx.sup (hx.inf hy)).eq hx fun _ => sup_eq_left.mpr inf_le_left)
    (fun f g => by
      obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
      exact (hx.inf (hx.sup hy)).eq hx fun _ => inf_eq_left.mpr le_sup_left)

end

attribute [local instance] lat

def drift (f : Profile X A) (s : ℝ) : Profile X A :=
  (shiftOp X s).lift f f

theorem Displays.slide (hx : Displays F x f) (s : ℝ) :
    Displays F (fun n => shift (x n) s) (drift f s) :=
  hx.lift hx (shiftOp X s)

/-! ## Volume -/

section
omit [Coherent R]

theorem has_mass (f : Profile X A) : ∃ r, ∀ p : Particle X A,
    |r - (vol p.body - vol p.bg)| ≤ f.test p := by
  have := (f.approx zero_lt_one).nonempty
  refine scalar_envelope (fun p => vol p.body - vol p.bg) f.test fun p q => ?_
  refine le_trans ?_ (f.lower p q)
  unfold delta
  refine le_trans ?_ ((le_abs_self _).trans (abs_vol_sub_vol ..))
  rw [LatticeAction.vol_run, LatticeAction.vol_pack, LatticeAction.vol_pack]
  exact le_of_eq (by ring)

def mass (f : Profile X A) : ℝ := (has_mass f).choose

theorem Displays.volume (hx : Displays F x f) :
    Tendsto (fun n => vol (x n) - vol (F.bg n)) atTop (𝓝 (mass f)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hx
  intro n
  rw [dist_comm, Real.dist_eq]
  exact (has_mass f).choose_spec ⟨_, F.bg n, x n⟩

theorem Displays.volume_sub (hx : Displays F x f) (hy : Displays F y g) :
    Tendsto (fun n => vol (x n) - vol (y n)) atTop (𝓝 (mass f - mass g)) := by
  simpa only [sub_sub_sub_cancel_right] using hx.volume.sub hy.volume

end

theorem mass_drift (f : Profile X A) (s : ℝ) :
    mass (drift f s) = mass f + s := by
  obtain ⟨F,x,hx⟩ := displays_one f
  refine tendsto_nhds_unique (hx.slide s).volume ?_
  refine (hx.volume.add_const s).congr fun n => ?_
  rw [vol_shift]
  ring

theorem mass_send (x : X A) : mass (send x) = vol x := by
  let F : Facet X := ⟨fun _ => unitR, fun _ => vac⟩
  refine tendsto_nhds_unique (displays_send F x).volume ?_
  simp only [LatticeAction.vol_pack, add_sub_cancel_right]
  exact tendsto_const_nhds

theorem mass_run (u : A ⇝ B) (f : Profile X A) :
    mass (run u f) = mass f := by
  obtain ⟨F,x,hx⟩ := displays_one f
  refine tendsto_nhds_unique (hx.for_run u).volume ?_
  simp only [LatticeAction.vol_run]
  exact hx.volume

theorem mass_pack (f : Profile X A) (g : Profile X B) :
    mass (f ⊠ g) = mass f + mass g := by
  obtain ⟨F,x,hx⟩ := displays_one f
  obtain ⟨G,y,hy⟩ := displays_one g
  refine tendsto_nhds_unique (hx.for_pack hy).volume ?_
  refine (hx.volume.add hy.volume).congr fun n => ?_
  dsimp +instances only [Facet.prod]
  rw [LatticeAction.vol_run, LatticeAction.vol_pack, LatticeAction.vol_pack]
  ring

/-! ## Calls and tails -/

variable (X) in
def callOp (s : ℝ) : Scalar X where
  op x y := call x y s
  cost x y z w := by
    simpa only [dist_self, add_zero] using dist_call_le x y z w s s
  spectator x y z := congrFun (LatticeAction.call_pack_right x y z) s
  gate u x y := congrFun (LatticeAction.call_run u x y) s

variable (X) in
def tailOp (s : ℝ) : Scalar X where
  op x y := tail x y s
  cost x y z w := by
    simpa only [dist_self, add_zero] using dist_tail_le x y z w s s
  spectator x y z := congrFun (LatticeAction.tail_pack_right x y z) s
  gate u x y := congrFun (LatticeAction.tail_run u x y) s

def cprice (f g : Profile X A) (s : ℝ) : ℝ := (callOp X s).lift f g
def tprice (f g : Profile X A) (s : ℝ) : ℝ := (tailOp X s).lift f g

theorem Displays.cprice_lim (hx : Displays F x f) (hy : Displays F y g) :
    TendstoUniformly (fun n => call (x n) (y n)) (cprice f g) atTop :=
  hx.uniform hy (callOp X)

theorem Displays.tprice_lim (hx : Displays F x f) (hy : Displays F y g) :
    TendstoUniformly (fun n => tail (x n) (y n)) (tprice f g) atTop :=
  hx.uniform hy (tailOp X)

theorem cprice_eq (f g : Profile X A) (s : ℝ) :
    cprice f g s = mass (g ⊔ drift f s) - mass (drift f s) := by
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  have hs := hx.slide s
  exact tendsto_nhds_unique ((hx.cprice_lim hy).tendsto_at _)
    ((hy.sup hs).volume_sub hs)

theorem tprice_decay (f g : Profile X A) : Tendsto (tprice f g) atTop (𝓝 0) := by
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  exact (hx.tprice_lim hy).tendsto_of_eventually_tendsto
    (Eventually.of_forall fun _ => tendsto_tail ..) tendsto_const_nhds

theorem dist_price (f g : Profile X A) :
    dist f g ^ 2 = tprice f g 0 ^ 2 + tprice g f 0 ^ 2 := by
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  exact tendsto_nhds_unique (((hx.tendsto_dist hy).pow 2).congr fun _ => dist_sq_tail ..)
    ((((hx.tprice_lim hy).tendsto_at 0).pow 2).add (((hy.tprice_lim hx).tendsto_at 0).pow 2))

theorem tprice_sub (f g : Profile X A) (s t : ℝ) :
    tprice f g s ^ 2 - tprice f g t ^ 2 = 2 * ∫ u in s..t, cprice f g u := by
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  have ht u := ((hx.tprice_lim hy).tendsto_at u).pow 2
  exact tendsto_nhds_unique (((ht s).sub (ht t)).congr fun _ => tail_sq_sub ..)
    (((hx.cprice_lim hy).tendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
      (Eventually.of_forall fun _ => (continuous_call ..).continuousOn)).const_mul 2)

theorem tprice_zero (f g : Profile X A) (h : cprice f g 0 ≤ 0) :
    tprice f g 0 ^ 2 = 0 := by
  have hc (s : ℝ) (hs : 0 ≤ s) : cprice f g s = 0 := by
    obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
    have hl := (hx.cprice_lim hy).tendsto_at
    exact le_antisymm
      ((le_of_tendsto_of_tendsto' (hl s) (hl 0) fun _ => call_anti _ _ hs).trans h)
      (ge_of_tendsto' (hl s) fun _ => call_nonneg ..)
  have hl := (tprice_decay f g).pow 2
  rw [zero_pow (by decide)] at hl
  refine tendsto_nhds_unique tendsto_const_nhds (hl.congr' ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  have he : Set.EqOn (cprice f g) (fun _ => 0) (Set.uIcc 0 s) := by
    rw [Set.uIcc_of_le hs]
    exact fun _ h => hc _ h.1
  symm
  rw [← sub_eq_zero, tprice_sub, intervalIntegral.integral_congr he,
    intervalIntegral.integral_zero, mul_zero]

theorem drift_zero (f : Profile X A) : drift f 0 = f := by
  obtain ⟨F,x,hx⟩ := displays_one f
  exact (hx.slide 0).eq hx fun _ => shift_zero _

theorem mass_strictMono : StrictMono (mass : Profile X A → ℝ) := by
  intro f g hfg
  by_contra! h
  have h₁ := tprice_zero f g (by
    rw [cprice_eq, drift_zero, sup_eq_left.mpr hfg.le]
    exact sub_nonpos.mpr h)
  have h₂ := tprice_zero g f (by
    rw [cprice_eq, drift_zero, sup_eq_right.mpr hfg.le, sub_self])
  apply hfg.ne
  rw [← dist_eq_zero, ← sq_eq_zero_iff, dist_price, h₁, h₂, add_zero]

theorem mass_modular (f g : Profile X A) :
    mass (f ⊔ g) + mass (f ⊓ g) = mass f + mass g := by
  rw [← sub_eq_sub_iff_add_eq_add]
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  refine tendsto_nhds_unique (((hx.sup hy).volume_sub hy).congr ?_) (hx.volume_sub (hx.inf hy))
  intro n
  rw [sub_eq_sub_iff_add_eq_add]
  exact vol_sup_add_vol_inf ..

theorem drift_sup (f g : Profile X A) (s : ℝ) :
    drift (f ⊔ g) s = drift f s ⊔ drift g s := by
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  exact ((hx.sup hy).slide s).eq ((hx.slide s).sup (hy.slide s)) fun _ => shift_sup ..

local instance : Book (Profile X A) where
  vol := mass
  shift := drift
  vol_strictMono := mass_strictMono
  vol_sup_add_vol_inf := mass_modular
  shift_zero := drift_zero
  shift_shift f s t := by
    obtain ⟨F,x,hx⟩ := displays_one f
    exact ((hx.slide s).slide t).eq (hx.slide (s+t)) fun _ => shift_shift ..
  shift_mono_left s f g h := by
    change drift f s ≤ drift g s
    rw [← sup_eq_right, ← drift_sup, sup_eq_right.mpr h]
  shift_mono_right f s t h := by
    rw [← sup_eq_right]
    obtain ⟨F,x,hx⟩ := displays_one f
    exact ((hx.slide s).sup (hx.slide t)).eq (hx.slide t)
      fun _ => sup_eq_right.mpr (shift_mono_right _ h)
  vol_shift_sub _ _ _ := by rw [mass_drift, mass_drift, add_sub_add_right_eq_sub]
  vol_shift := mass_drift

local instance : Priced (Profile X A) :=
  Priced.mk' tprice
    (fun f g s t => by
      change _ = 2 * ∫ u in s..t, mass (g ⊔ drift f u) - mass (drift f u)
      simp_rw [← cprice_eq]
      exact tprice_sub ..)
    tprice_decay dist_price

local instance : LatticeAction (Profile X) where
  vol_run := mass_run
  run_sup := (joinOp X).run_lift
  run_inf := (meetOp X).run_lift
  run_shift u f s := (shiftOp X s).run_lift u f f
  vol_pack := mass_pack
  sup_pack := (joinOp X).pack_lift
  inf_pack := (meetOp X).pack_lift
  shift_pack f s := (shiftOp X s).pack_lift f f

local instance : Space (Profile X A) := ShiftedLattice.isCAT

variable (X) in
theorem exists_station [∀ A, Space (X A)] : Nonempty (Station X) :=
  ⟨{
    Y := Profile X
    saturated := saturated
    e := enlargement X
    vol_send := mass_send
    send_shift x s := (shiftOp X s).send_op x x
    send_sup := (joinOp X).send_op
    send_inf := (meetOp X).send_op
  }⟩

end Particle.Profile

public theorem Stabilize.of_estimates.{u,v} : Stabilize.{u,v} where
  exists_station X := Particle.Profile.exists_station X

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
