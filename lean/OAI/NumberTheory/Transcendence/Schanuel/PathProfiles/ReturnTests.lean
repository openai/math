module

public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.ReturnDisks
public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.CompactSets
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Calibration
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Scales

/-!
# Return tests for holomorphic disks
-/

@[expose] public noncomputable section
open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles

open Holonomy PathTransport Leakage Presentation Circuit Filter Topology
open Real (exp)

variable {p : Pole} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (w : ThermalScale ℕ) (n b : ℕ) (j : ι)

abbrev Ob (ι : Type) [Fintype ι] [DecidableEq ι] : ThermalReg w :=
  ThermalReg.mkOf w (fun i => RegisterFamily b (Calibration.Site i) (Ix n ι))

abbrev Pair (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Ob w n b ι ◇ Ob w n b ι

abbrev pin (d : Dot p) : EndpointFamily (cover p n b) (Pair w n b ι) :=
  fun i => mark n b (Calibration.Site i) j d

namespace ReturnDisk

def perms (d : ReturnDisk p) (P : Dot p) (z : Circle) :
    ∀ i, Equiv.Perm (Pair w n b ι i) :=
  fun i => pairPerm n b (Calibration.Site i) j (jump P (d.dot z))

def mask (d : ReturnDisk p) (P : Dot p) : Mask (Pair w n b ι) where
  good := {z | ∀ᶠ q in 𝓝 z, q ∈ d.good ∧ jump P (d.dot q) = jump P (d.dot z)}
  perm := d.perms w n b j P
  locally_eq := by
    intro z hz
    change (∀ᶠ _q in 𝓝 z, _) at hz
    filter_upwards [hz.eventually_nhds] with q hq
    have eq := hq.self_of_nhds.2
    exact ⟨hq.mono (fun _ h => ⟨h.1,h.2.trans eq.symm⟩), by unfold perms; rw [eq]⟩
  finite := by
    let widen (f : Equiv.Perm (ComplexDigits b (Ix n ι))) :
        ∀ i, Equiv.Perm (Pair w n b ι i) :=
      fun i => innerPerm (replicated (Calibration.Site i) f)
    refine (Set.finite_range widen).subset ?_
    rintro _ ⟨z,_,rfl⟩
    exact ⟨hitBase n b j (jump P (d.dot z)),rfl⟩

variable {d : ReturnDisk p} {R P : Dot p} {x : ℂ} {H ε : ℝ}

lemma ReturnDiskBounds.mask_good (h : d.ReturnDiskBounds H ε R P x) :
    (d.mask w n b j P).good = d.good :=
  Set.ext fun z => ⟨fun hz => (show ∀ᶠ _q in 𝓝 z, _ from hz).self_of_nhds.1,h.local_jump z⟩

variable [HasMarkedCover]

lemma ReturnDiskBounds.voyage (h : d.ReturnDiskBounds H ε R P x) :
    MarkedDisk H P.z (pin w n b j P) (pin w n b j R) x (d.mask w n b j P) d.z where
  analytic := h.analytic
  start := h.center
  base _ _ := mem_base _
  away := h.avoid
  close := by rw [h.mask_good]; exact fun z hz => (h.exit z hz).1
  lifted := by
    rw [h.mask_good]
    refine .of_forall fun i =>
      ⟨fun z => mark n b (Calibration.Site i) j (d.dot z), ⟨fun _ _ => rfl, ?_, ?_, ?_⟩⟩
    · intro z hz
      filter_upwards [(h.cont z hz).tendsto.eventually (mark_move (ι := ι) (d.dot z))]
        with z' hm
      exact (hm _ _ _ _).symm
    · rw [h.start,h.center,mark_go _ _ _ _ h.sees]
    · intro z hz
      change _ = ((mark n b (Calibration.Site i) j P).move (d.z z)).shift
        (pairPerm n b (Calibration.Site i) j (jump P (d.dot z)))
      rw [← mark_go _ _ _ _ (h.exit z hz).2, ← mark_twist, ReturnDisk.z, landed (h.exit z hz).2]

end ReturnDisk

lemma nearMarking_pin (H : ℝ) (d : Dot p) : NearMarking H d.z (pin w n b j d) :=
  nearMarking_of_tendsto H tendsto_const_nhds

abbrev pins (d : ℕ → Dot p) : EndpointFamily (cover p n b) (Pair w n b ι) :=
  fun i => pin w n b j (d i) i

lemma drift_pin [HasMarkedCover] (H : ℝ) {d : ℕ → Dot p} {d₀} (h : Tendsto d w.U (𝓝 d₀)) :
    Drift H d₀.z (pin w n b j d₀) (pins w n b j d) := by
  refine ⟨nearMarking_of_tendsto H ((Dot.continuous_z.tendsto _).comp h), ?_⟩
  filter_upwards [h.eventually (mark_move (ι := ι) d₀)] with i hi
  exact hi _ _ _ _

open MovingFlags
variable {I : Type} {u : Ultrafilter I}
variable {P Q R : I → Holonomy.Site p ι}

lemma uniform_map {J : I → Sort*} [∀ i, Nonempty (J i)] {p q : ∀ i, J i → Prop}
    (h : ∀ f : (i : I) → J i, (∀ᶠ i in u, p i (f i)) → ∀ᶠ i in u, q i (f i)) :
    ∀ᶠ i in u, ∀ x, p i x → q i x := by
  refine uniform fun f => ?_
  by_cases t : ∀ᶠ i in u, p i (f i)
  · exact (h f t).mono fun _ q _ => q
  exact (Ultrafilter.eventually_not.mpr t).mono fun _ n p => (n p).elim

variable {W : I → ThermalScale ℕ} {band : I → ℕ} {n : ℕ}

variable {j : ι}

def Admits (K : LogScale u) (j : ι) (P R : I → Holonomy.Site p ι) (ε : ℝ)
    (test : (i : I) → Mask (Pair (W i) n (band i) ι) → Prop) : Prop :=
  ∀ (x : I → ℂ), (∀ᶠ i in u, NearEndpoint (j,true) (R i) (mist K i) (x i)) →
    ∀ (d : I → ReturnDisk p), BoundedDisks K n (fun i => (d i).site (j,true) (R i)) →
      (∀ᶠ i in u, (d i).ReturnDiskBounds (mist K i) ε (R i (j,true)) (P i (j,true)) (x i)) →
      ∀ᶠ i in u, test i ((d i).mask (W i) n (band i) j (P i (j,true)))

variable {K : LogScale u} [HasMarkedCover] {ε : ℝ}

private lemma offered {test : (i : I) → Mask (Pair (W i) n (band i) ι) → Prop}
    (well : DiskReturn.PathReturns) {P₀ R₀} (hp : Tendsto P u (𝓝 P₀))
    (hr : Tendsto R u (𝓝 R₀)) (hε : 0 < ε)
    (adm : Admits K j P R ε test) :
    ∀ᶠ i in u, ∀ z : ℂ,
      (dist z (R i (j,true)).z ≤ exp (-2 * mist K i) ∧
        exp (-3 * mist K i) ≤ dist z (P i (j,true)).z) →
      ∃ m g, test i m ∧ MarkedDisk (mist K i) (P i (j,true)).z
        (pin (W i) n (band i) j (P i (j,true))) (pin (W i) n (band i) j (R i (j,true))) z m g := by
  apply uniform_map
  intro z h
  have pos := (mist_grows K).eventually (eventually_ge_atTop 0)
  have nook : ∀ᶠ i in u, NearEndpoint (j,true) (R i) (mist K i) (z i) := by
    filter_upwards [pos,h] with i pi hi
    exact hi.1.trans (Real.exp_le_exp.mpr (by linarith))
  have far : ∀ᶠ i in u, exp (-5 * mist K i) ≤ dist (z i) (P i (j,true)).z := by
    filter_upwards [pos,h] with i pi hi
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) hi.2
  obtain ⟨d,safe,flies⟩ := fly well K n _ hp hr nook far hε
  filter_upwards [adm z nook d safe flies,flies] with i t f
  exact ⟨_,_,t, f.voyage ..⟩

lemma ports (well : DiskReturn.PathReturns)
    {test : (i : I) → Bool → Mask (Pair (W i) n (band i) ι) → Prop}
    {P₀ Q₀} (hp : Tendsto P u (𝓝 P₀)) (hq : Tendsto Q u (𝓝 Q₀)) (hε : 0 < ε)
    (pAdm : Admits K j P P ε (fun i => test i false))
    (qAdm : Admits K j P Q ε (fun i => test i true)) :
    ∀ᶠ i in u, Ports (mist K i) (P i (j,true)).z (Q i (j,true)).z
      (pin (W i) n (band i) j (P i (j,true))) (pin (W i) n (band i) j (Q i (j,true)))
      (test i) := by
  obtain ⟨C,_,pCore⟩ := core_limit (tendsto_pi_nhds.mp hp (j,true))
  obtain ⟨D,_,qCore⟩ := core_limit (tendsto_pi_nhds.mp hq (j,true))
  filter_upwards [pCore,qCore, (mist_grows K).eventually (eventually_ge_atTop C),
    (mist_grows K).eventually (eventually_ge_atTop D), (mist_grows K).eventually (eventually_ge_atTop 4),
    offered well hp hp hε pAdm, offered well hp hq hε qAdm]
    with i cp cq c d h op oq
  exact ⟨h,cp.mono c,cq.mono d,nearMarking_pin ..,nearMarking_pin ..,
    fun z x y => op z ⟨x,y⟩, fun z x y => oq z ⟨x,y⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
