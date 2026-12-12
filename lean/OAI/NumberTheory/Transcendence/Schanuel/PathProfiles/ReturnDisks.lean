module

public import OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Puncture
public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Stability

/-!
# Holomorphic disks with prescribed returns

The disk passes through a given point near one endpoint. Part of its boundary
returns close to a second endpoint up to a locally constant deck transformation.
The two limiting endpoints may coincide.
-/

@[expose] public noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
open Holonomy Filter Metric Topology MovingFlags
open Real (exp)
variable {p : Pole} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {I : Type} {u : Ultrafilter I} {K : LogScale u} {n : ℕ}

/-- Smaller star for turning projected closeness into site proximity. -/
def nearPt (j : Coord ι) (P : Holonomy.Site p ι) (w : ℂ) :=
  P.slot j ((P j).go w)

omit [Fintype ι] in
lemma nearPt_self (j : Coord ι) (P : Holonomy.Site p ι) : nearPt j P (P j).z = P := by simp [nearPt]

open Classical in
def jump (d e : Dot p) : Holonomy.Loop p :=
  if h : d.Sees e.z then (d.go e.z).deck e (Dot.z_go h) else 1

lemma landed {d e : Dot p} (sees : d.Sees e.z) :
    (d.go e.z).twist (jump d e) = e := by
  rw [jump,dite_eq_left sees,Dot.twist_deck]

lemma local_jump {d e : Dot p} (sees : d.Sees e.z) :
    ∀ᶠ x in 𝓝 e, jump d x = jump d e := by
  obtain ⟨S,op,mem,inj⟩ := Dot.lh.isLocallyInjective e
  have z := Dot.continuous_z.tendsto e
  have z' := tendsto_const_nhds (x := d) |>.prodMk_nhds z
  have t : Tendsto (fun x => (d.go x.z).twist (jump d e)) (𝓝 e) (𝓝 e) := by
    simpa only [landed sees] using! ((Dot.continuous_twist (jump d e)).tendsto _).comp
      ((Dot.continuousAt_go sees).tendsto.comp z')
  filter_upwards [op.eventually_mem mem, t.eventually (op.eventually_mem mem),
    z'.eventually (Dot.sees_open.eventually_mem sees)] with x hx hx' h
  have eq := inj hx' hx (by rw [Dot.z_twist,Dot.z_go h])
  exact (Dot.eq_deck _ _ _ (landed h)).trans (Dot.eq_deck _ _ _ eq).symm

/-- Endpoints from a projected tiny neighborhood. -/
def NearEndpoint (j : Coord ι) (P : Holonomy.Site p ι) (H : ℝ) (w : ℂ) : Prop :=
  dist w (P j).z ≤ exp (-H)

lemma nook_limit {j : Coord ι} {P : I → Holonomy.Site p ι} {P₀} {w : I → ℂ}
    (hp : Tendsto P u (𝓝 P₀))
    (h : ∀ᶠ i in u, NearEndpoint j (P i) (mist K i) (w i)) :
    Tendsto (fun i => nearPt j (P i) (w i)) u (𝓝 P₀) ∧
    (∀ᶠ i in u, (P i j).Sees (w i)) ∧
    RapidlyClose K (fun i => nearPt j (P i) (w i)) P := by
  have t := tendsto_pi_nhds.mp hp j
  have z := ((Dot.continuous_z.tendsto _).comp t)
  have hw : Tendsto w u (𝓝 (P₀ j).z) := z.congr_dist <|
    squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (h.mono fun _ b => by rw [dist_comm]; exact b)
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (mist_grows K))
  have sees := (t.prodMk_nhds hw).eventually
    (Dot.sees_open.eventually_mem (P₀ j).sees_self)
  refine ⟨?_, sees, shy_of_mist ?_⟩
  · have g : Tendsto (fun i => (P i j).go (w i)) u (𝓝 (P₀ j)) := by
      simpa only [Dot.go_self] using!
        (Dot.continuousAt_go (P₀ j).sees_self).tendsto.comp (t.prodMk_nhds hw)
    simpa only [Holonomy.Site.slot_self] using!
      ((Holonomy.Site.continuous_slot j).tendsto _).comp (hp.prodMk_nhds g)
  · filter_upwards [h,sees] with i hi si
    rw [nearPt, Holonomy.Site.slot_z, Dot.z_go si, dist_pi_le_iff (Real.exp_pos _).le]
    intro k
    by_cases hk : k = j
    · subst k; rw [Function.update_self]; exact hi
    rw [Function.update_of_ne hk,dist_self]; exact (Real.exp_pos _).le

/-- Disk package: a family of these at macro indices is to be used for return. -/
structure ReturnDisk (p : Pole) where
  dot : ℂ → Dot p
  gap : C(Circle, ℝ)

namespace ReturnDisk

instance : Nonempty (ReturnDisk p) := ⟨⟨fun _ => 1, 0⟩⟩

def z (d : ReturnDisk p) (w : ℂ) : ℂ := (d.dot w).z
def good (d : ReturnDisk p) : Set Circle := {a | d.gap a < 1}

/-- Sweep from fixed endpoint toward a target. -/
structure ReturnDiskBounds (d : ReturnDisk p) (H ε : ℝ) (base target : Dot p) (x : ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ d.z (closedBall 0 1)
  cont : ∀ w ∈ closedBall 0 1, ContinuousAt d.dot w
  sees : base.Sees x
  start : d.dot 0 = base.go x
  avoid : ∀ w ∈ closedBall 0 1, exp (-5 * H) ≤ dist (d.z w) target.z
  exit : ∀ a ∈ d.good, dist (d.z a) target.z ≤ exp (-4 * H) ∧ target.Sees (d.z a)
  nonneg : ∀ a, 0 ≤ d.gap a
  small : (∫ a, d.gap a ∂circleMeasure) < ε

def site (d : ReturnDisk p) (j : Coord ι) (r : Holonomy.Site p ι) (w : ℂ) : Holonomy.Site p ι :=
  r.slot j (d.dot w)

variable {d : ReturnDisk p} {H ε : ℝ} {a b : Dot p} {x : ℂ} {j : Coord ι} {r : Holonomy.Site p ι}

lemma ReturnDiskBounds.center (h : d.ReturnDiskBounds H ε a b x) : d.z 0 = x := by
  rw [z,h.start,Dot.z_go h.sees]

omit [Fintype ι] in
lemma ReturnDiskBounds.base (h : d.ReturnDiskBounds H ε (r j) b x) : d.site j r 0 = nearPt j r x := by
  rw [site,h.start, nearPt]

lemma ReturnDiskBounds.disk (h : d.ReturnDiskBounds H ε a b x) : SiteDisk (d.site j r) := by
  constructor
  · intro w hw
    apply analyticAt_pi_iff.mpr
    intro k
    by_cases eq : k = j
    · subst k; simp only [site,Holonomy.Site.slot_z, Function.update_self]
      exact h.analytic w hw
    simp only [site,Holonomy.Site.slot_z,Function.update_of_ne eq]
    exact analyticAt_const
  · intro w hw
    exact (Holonomy.Site.continuous_slot j).continuousAt.comp
      (continuousAt_const.prodMk (h.cont w hw))

lemma ReturnDiskBounds.local_jump (h : d.ReturnDiskBounds H ε a b x) (w : Circle) (hw : w ∈ d.good) :
    ∀ᶠ v in 𝓝 w, v ∈ d.good ∧ jump b (d.dot v) = jump b (d.dot w) :=
  ((isOpen_lt d.gap.continuous continuous_const).eventually_mem hw).and
    (((h.cont w (by simp)).tendsto.comp (continuous_subtype_val.tendsto w)).eventually
      (PathProfiles.local_jump (h.exit _ hw).2))

omit [Fintype ι] in
lemma ReturnDiskBounds.hit {P : Holonomy.Site p ι} (h : d.ReturnDiskBounds H ε (r j) (P j) x)
    (eq : ∀ k, k ≠ j → r k = P k) {w : Circle} (hw : w ∈ d.good) :
    d.site j r w =
      (nearPt j P (d.z w)).twist (Pi.mulSingle j (jump (P j) (d.dot w))) := by
  rw [site,nearPt,← Holonomy.Site.slot_twist, z, landed (h.exit w hw).2]
  funext k
  by_cases ne : k = j
  · subst k; simp
  simp [Holonomy.Site.slot_ne _ _ _ ne, eq k ne]

end ReturnDisk

lemma nook_sees {P : I → Holonomy.Site p ι} {P₀} (hp : Tendsto P u (𝓝 P₀)) (j : Coord ι) :
    ∀ᶠ i in u, ∀ w ∈ closedBall (P i j).z (exp (-mist K i)), (P i j).Sees w := by
  have neverEmpty (i) : Nonempty (closedBall (P i j).z (exp (-mist K i))) :=
    ⟨⟨_,mem_closedBall_self (Real.exp_pos _).le⟩⟩
  have h : ∀ᶠ i in u, ∀ w : closedBall (P i j).z (exp (-mist K i)), (P i j).Sees w :=
    uniform fun w => (nook_limit hp (.of_forall fun i => (w i).property)).2.1
  exact h.mono fun i hi z hz => hi ⟨z,hz⟩

private lemma bounded_exp {f : I → ℝ} {c} (h : Tendsto f u (𝓝 c)) :
    ∀ᶠ i in u, f i ≤ exp (mist K i) :=
  (h.eventually (ge_mem_nhds (lt_add_one c))).mp
    (((Real.tendsto_exp_atTop.comp (mist_grows K)).eventually
       (eventually_ge_atTop (c+1))).mono fun _ hi h' => h'.trans hi)

lemma clear_limit {d : I → Dot p} {d₀} (hd : Tendsto d u (𝓝 d₀)) :
    ∀ᶠ i in u, DiskReturn.Clear (DiskReturn.puncture p) (mist K i) (d i).z := by
  apply eventually_all.mpr
  intro b
  have pos : 0 < dist d₀.z (DiskReturn.puncture p b) := by
    apply dist_pos.mpr
    cases b
    · simpa [DiskReturn.puncture] using d₀.safe.1
    exact d₀.safe.2
  have t := ((Dot.continuous_z.tendsto _).comp hd).dist
    (tendsto_const_nhds (x := DiskReturn.puncture p b))
  have t₀ := Real.tendsto_exp_neg_atTop_nhds_zero.comp (mist_grows K)
  exact ((t₀.eventually_lt t pos).mono fun _ h => h.le).and (bounded_exp t)

open scoped Matrix.Norms.L2Operator

theorem fly (well : DiskReturn.PathReturns) (K : LogScale u) (n : ℕ) (j : Coord ι)
    {P R : I → Holonomy.Site p ι} {P₀ R₀} {x : I → ℂ}
    (hp : Tendsto P u (𝓝 P₀)) (hr : Tendsto R u (𝓝 R₀))
    (hx : ∀ᶠ i in u, NearEndpoint j (R i) (mist K i) (x i))
    (far : ∀ᶠ i in u, exp (-5 * mist K i) ≤ dist (x i) (P i j).z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : I → ReturnDisk p, BoundedDisks K n (fun i => (d i).site j (R i)) ∧
      ∀ᶠ i in u, (d i).ReturnDiskBounds (mist K i) ε (R i j) (P i j) (x i) := by
  let y i := nearPt j (R i) (x i)
  obtain ⟨hy,xseen,_⟩ := nook_limit hr hx
  have ty : Tendsto (fun i => y i j) u (𝓝 (R₀ j)) := tendsto_pi_nhds.mp hy j
  have dlim := ((Dot.continuous_z.tendsto _).comp ty).dist
    ((Dot.continuous_z.tendsto _).comp (tendsto_pi_nhds.mp hp j))
  have t := ((Units.continuous_val.tendsto _).comp
    (moving_mist (K := K) (n := n) hy)).norm
  obtain ⟨A,a,ba⟩ : ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ i in u, ‖(moving n (mist K i) (y i)).val‖ ≤ A :=
    ⟨_,le_add_of_nonneg_left (norm_nonneg _), t.eventually (ge_mem_nhds (lt_add_one _))⟩
  obtain ⟨B,_,ret⟩ := well p n ι A a ε hε
  have many : ∀ᶠ i in u, ∃ d : ReturnDisk p, d.ReturnDiskBounds (mist K i) ε (R i j) (P i j) (x i) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖(moving n (mist K i) (d.site j (R i) z)).val‖ ≤ B := by
    filter_upwards [ba, (mist_grows K).eventually (eventually_ge_atTop 1),
        far, xseen, clear_limit (K := K) ty, bounded_exp (K := K) dlim, nook_sees (K := K) hp j]
      with i bound high away seen clear close nook
    have amh : mist K i ≤ A * mist K i := le_mul_of_one_le_left (by linarith) a
    obtain ⟨g,cont,start,ctrl,w⟩ := ret _ high _ _ (P i j).z (clear.mono amh)
      (close.trans (Real.exp_le_exp.mpr amh)) bound
    obtain ⟨q,gap,mass,hit⟩ := w.hit
    have eq : y i j = (R i j).go (x i) := Holonomy.Site.slot_eq ..
    refine ⟨⟨g,q⟩, ⟨w.analytic, fun z hz => (cont z hz).self_of_nhds, seen,
      start.trans eq, ?_, ?_, gap, mass⟩, ?_⟩
    · intro z hz
      apply le_trans _ (w.avoid z hz)
      rw [eq, Dot.z_go seen]
      exact le_min away (Real.exp_le_exp.mpr (by linarith))
    · intro z hz
      have h := (hit z hz).le
      exact ⟨h.trans (Real.exp_le_exp.mpr (by linarith)),
        nook _ (h.trans (Real.exp_le_exp.mpr (by linarith)))⟩
    · intro z hz
      simpa only [y, nearPt, ReturnDisk.site, Holonomy.Site.slot,Function.update_idem] using ctrl z hz
  obtain ⟨d,hd⟩ := many.choice
  refine ⟨d, ⟨hd.mono (fun _ h => h.1.disk), fun z => calm_of_mist (B := B)
    (hd.mono fun i h => h.2 (z i) (z i).property)⟩, hd.mono (fun _ h => h.1)⟩

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
