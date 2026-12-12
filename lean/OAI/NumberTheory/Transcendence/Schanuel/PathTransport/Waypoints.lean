module

public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Approximation
public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Composition
public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Itinerary
import OAI.NumberTheory.Transcendence.Arcs.Scene

/-!
# Waypoints and step matrices

Interpret a finite itinerary in the iterated limit and construct a polynomial matrix
for each step.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Holonomy Matrix Calibration Filter Topology Speed
open scoped Kronecker

section
variable {I J T : Type*} [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
  {l : Filter I} {u : Ultrafilter J} {x : T} {f : I → J → T}
  [Nonempty T]

theorem curry_limits (hx : Tendsto (Function.uncurry f) (l.curry u) (𝓝 x)) :
    Tendsto (fun i => limUnder u (f i)) l (𝓝 x) ∧
    ∀ᶠ i in l, Tendsto (f i) u (𝓝 (limUnder u (f i))) := by
  have aux (s : Set T) (c : IsCompact s) (h : s ∈ 𝓝 x) :
      ∀ᶠ i in l, limUnder u (f i) ∈ s ∧ Tendsto (f i) u (𝓝 (limUnder u (f i))) := by
    filter_upwards [mem_curry_iff.mp (hx h)] with i hi
    obtain ⟨y,hy,t⟩ := isCompact_iff_ultrafilter_le_nhds'.mp c (u.map (f i)) hi
    change Tendsto (f i) u (𝓝 y) at t
    rw [t.limUnder_eq]
    exact ⟨hy,t⟩
  constructor
  · apply (compact_basis_nhds x).tendsto_right_iff.mpr
    exact fun s hs => (aux s hs.2 hs.1).mono fun _ k => k.1
  · obtain ⟨s,c,h⟩ := exists_compact_mem_nhds x
    exact (aux s c h).mono fun _ k => k.2

end

variable {p : Plan}

/-- Settings for one program. -/
structure Job (f : SelectedScales p) (P : Pole) (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) where
  X : Vertex P ι
  w : Waist p
  B : ℕ → ℕ
  band : BandFits p B
  tw : Twists f d ι B
  Y : ℕ → Vertex P ι
  Z : f.I → p.P → ℕ → Vertex P ι
  seed : Propagates f d B X tw Y Z
  η : ℝ
  pos : 0 < η
  R : ℝ

variable {f : SelectedScales p} {P : Pole} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One inspection. -/
structure View (f : SelectedScales p) (P : Pole) (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ)
    extends Job f P ι d where
  s : p.P
  θ : f.I → Pairing.Phases

abbrev levels (f : SelectedScales p) : Filter (f.I × ℕ) := Filter.curry f.V cloud

namespace View

variable (v : View f P ι d)

noncomputable abbrev on (i b) := v.Z i v.s b
noncomputable abbrev sgm (i b) := f.σ i v.s b

noncomputable def center (i : f.I) : Vertex P ι := limUnder cloud (v.on i)

theorem tendsto_on : Tendsto (fun a => v.on a.1 a.2) (levels f) (𝓝 v.X) :=
  v.seed.tendsto v.s

theorem limits :
    Tendsto v.center f.V (𝓝 v.X) ∧
    ∀ᶠ i in f.V, Tendsto (v.on i) cloud (𝓝 (v.center i)) := by
  have : LocallyCompactSpace (Dot P) := Arcs.Scene.lc_of_local Dot.lh
  exact curry_limits v.tendsto_on

noncomputable abbrev z (i : f.I) (b) := Phase.z (v.w.S (f.n i)) (v.θ i b)
noncomputable abbrev zf (i : f.I) := Phase.z (v.w.S (f.n i)) (v.θ i).tip

theorem tendsto_z : Tendsto (fun a => v.z a.1 a.2) (levels f) (𝓝 0) :=
  tendsto_phase (f.tendsto.comp (tendsto_fst.mono_left curry_le_prod)) v.w _

theorem tendsto_zf : Tendsto v.zf f.V (𝓝 0) :=
  tendsto_phase f.tendsto v.w _

theorem tendsto_z_inner (i) : Tendsto (v.z i) cloud (𝓝 (v.zf i)) :=
  (Phase.continuous_z _).continuousAt.tendsto.comp (v.θ i).tendsto_tip

theorem tendsto_post (m : Port P ι) :
    Tendsto (fun a => m.post (v.on a.1 a.2)) (levels f) (𝓝 (m.post v.X)) :=
  (m.cont.tendsto _).comp v.tendsto_on

theorem sees (m : Port P ι) :
    ∀ᶠ a in levels f, (m.post (v.on a.1 a.2)).Sees (v.z a.1 a.2) :=
  ((v.tendsto_post m).prodMk_nhds v.tendsto_z).eventually
    (m.post v.X).sees_zero.nhds

theorem sees_center (m : Port P ι) :
    ∀ᶠ i in f.V, (m.post (v.center i)).Sees (v.zf i) :=
  (((m.cont.tendsto _).comp v.limits.1).prodMk_nhds v.tendsto_zf).eventually
    (m.post v.X).sees_zero.nhds

noncomputable def node (m : Port P ι) : Node f P ι where
  ref := (m.post v.X).site
  site i := (m.post (v.center i)).eval (v.zf i)
  actual i b := (m.post (v.on i b)).eval (v.z i b)
  tendsto := Vertex.tendsto_eval ((m.cont.tendsto _).comp v.limits.1) v.tendsto_zf
  inner := by
    filter_upwards [v.sees_center m, v.limits.2] with i hi ti
    exact hi.cont.tendsto.comp (((m.cont.tendsto _).comp ti).prodMk_nhds (v.tendsto_z_inner i))

theorem root : (v.node Port.origin).ref = v.X.site := by
  simp [node, Port.post_origin]

theorem fast (c : ℝ) (hc : 0 < c) :
    ∀ᶠ i in f.V,
      dist ((v.node Port.origin).site i).z (v.X.eval (v.zf i)).z ≤
        Real.exp (-c * p.K (f.n i)) := by
  simp only [node, Port.post_origin]
  filter_upwards [
    (v.limits.1.prodMk_nhds v.tendsto_zf).eventually v.X.sees_zero.nhds,
    ((tendsto_const_nhds (x := v.X)).prodMk_nhds v.tendsto_zf).eventually v.X.sees_zero.nhds,
    v.tendsto_zf.norm.eventually (ge_mem_nhds (by simp : ‖(0:ℂ)‖ < 1)),
    v.limits.2, v.seed.fast v.s (c+1) (by positivity)]
    with i hx hy hs t e
  have g : dist (v.center i).state v.X.state ≤ Real.exp (-(c+1) * p.K (f.n i)) :=
    le_of_tendsto (((Vertex.continuous_state.tendsto _).comp t).dist tendsto_const_nhds) e
  apply (Vertex.Sees.dist_eval hx hy hs).trans
  rw [show -c * p.K (f.n i) = p.K (f.n i) + -(c+1) * p.K (f.n i) by ring, Real.exp_add]
  exact mul_le_mul (by linarith [Real.add_one_le_exp (p.K (f.n i)), p.one_lt_K (f.n i)])
    g dist_nonneg (Real.exp_pos _).le

theorem allowed {e : Leg (Port P ι) d ι} (h : e.Valid v.X) :
    e.Allowed v.node := by
  cases e with
  | travel m n j =>
    exact Eventually.of_forall fun i => Travel.replace_eval h _ _
  | pull m u col =>
    obtain ⟨g,rfl,rfl⟩ := h
    filter_upwards [v.sees_center (Port.fold g)] with i hi
    unfold Green
    change _ *ᵥ (Int.castRingHom _ ∘ _) = _
    rw [map_bettiTensor]
    exact (Port.folds_eval g hi).cmp_unit d
  | reflect => trivial

end View

/-! ## Gate covariance -/

noncomputable def markedTip (d a : ℕ) (L : Type) (j : ι)
    (X : Vertex P ι) : Meromorphic.Vertex (cover P d a) (RegisterPair a L (Ix d ι)) :=
  ⟨mark d a L j (X.site (j,true)), X.slope (j,true)⟩

noncomputable def Leg.gate (Y : Vertex P ι) (a : ℕ) (L : Type)
    [Fintype L] [DecidableEq L] (D M : ℕ) :
    Leg (Port P ι) d ι → Matrix (Fin D × RegisterPair a L (Ix d ι)) (Fin D × RegisterPair a L (Ix d ι))
      (Polynomial ℂ)
  | travel m n j => Meromorphic.trip (markedTip d a L j (m.post Y))
      (markedTip d a L j (n.post Y)) D M
  | pull _ u v => 1 ⊗ₖ (cable a L u v).pmat _
  | reflect _ => 1 ⊗ₖ (mirror a L (Ix d ι)).pmat _

section
variable (a : ℕ) (L : Type) {σ : Places.Arch} {X Y Z : Vertex P ι}

omit [Fintype ι] in
theorem Replace.resets_eq {j : ι} {s s' : Holonomy.Site P ι} (h : Replace j s s') :
    resets j s = resets j s' := by
  funext k
  by_cases e : k = (j,true)
  · subst k; simp [resets]
  · simpa [resets,e] using h k e

variable [HasMarkedCover]

theorem tip_mirror (d : ℕ) (j : ι) (r : Vertex.Rel σ Y Z) :
    Meromorphic.Vertex.Mirror σ
      (galPair d a L σ (resets j Y.site) (resets j Z.site))
      (galPair d a L σ Y.site Z.site)
      (markedTip d a L j Y) (markedTip d a L j Z) :=
  ⟨r.1 _, r.2 _, fun _ _ hx => (sound_marker P d a).gal L j r.1 hx⟩

theorem Leg.Valid.covariant [Curves.ProGalois]
    (kit : Meromorphic.HeightEstimates.{0}) [Fintype L] [DecidableEq L]
    (D M : ℕ) (r : Vertex.Rel σ Y Z) (hi : σ Complex.I = Complex.I)
    {e : Leg (Port P ι) d ι} (h : e.Valid X) :
    Covariant σ
      (galPair d a L σ (e.dst.post Y).site (e.dst.post Z).site)
      (galPair d a L σ (e.src.post Y).site (e.src.post Z).site)
      (e.gate Y a L D M)
      (e.gate Z a L D M) := by
  cases e with
  | travel m n j =>
    apply kit.mirror (cover_deg_pos ..)
      (tip_mirror a L d j (m.rel r hi))
    rw [(Travel.replace h Y).resets_eq, (Travel.replace h Z).resets_eq]
    exact tip_mirror a L d j (n.rel r hi)
  | pull m u col =>
    obtain ⟨g,rfl,rfl⟩ := h
    exact Covariant.perm _ _ (cable_galPair d a L
      ((Port.fold g).rel r hi).1 (Port.folds g Y) (Port.folds g Z) u)
  | reflect m =>
    exact Covariant.perm _ _ ((mirror_innerPerm a L (Ix d ι) _).symm)

end

/-! ## The program -/

namespace Job
variable (j : Job f P ι d)

def D (n : ℕ) := (exists_modes p n j.pos).choose

theorem modes (n : ℕ) : Modes p n j.η (j.D n) :=
  (exists_modes p n j.pos).choose_spec

def precision := max j.R 1

theorem precise : 0 < j.precision := zero_lt_one.trans_le (le_max_right ..)

theorem degree_pos (n : ℕ) : 0 < 4 * j.precision / j.w.S n :=
  div_pos (mul_pos (by norm_num) j.precise) (j.w.S_pos n)

def M (n b : ℕ) : ℕ :=
  (exists_count p n (j.degree_pos n)).choose b

theorem degree_lim (n : ℕ) :
    Tendsto (fun b => p.t n b * (j.M n b : ℝ)) cloud
      (𝓝 (4 * j.precision / j.w.S n)) :=
  (exists_count p n (j.degree_pos n)).choose_spec

abbrev rack := wireRack d ι j.B j.D

noncomputable def op (e : Leg (Port P ι) d ι) : Raw j.rack := fun n b =>
  e.gate (j.Y n) (j.B n) (Calibration.Site b) (j.D n b) (j.M n b)

noncomputable def program (l : List (Leg (Port P ι) d ι)) :
    Pairing.Program (doubleRack d ι j.B j.D) :=
  fun n b => OAI.Analysis.BlockShear.blockDilation (l.map (fun e => j.op e n b)).prod

end Job

namespace View
variable (v : View f P ι d)

noncomputable def shadow (i : f.I) (e : Leg (Port P ι) d ι) :
    wireMats d ι v.B v.D (f.n i) := fun b =>
  (e.gate (v.on i b) (v.B (f.n i)) (Calibration.Site b) (v.D (f.n i) b)
    (v.M (f.n i) b)).map (Polynomial.eval (v.z i b))

noncomputable def whole (i : f.I) (l : List (Leg (Port P ι) d ι)) :
    wireMats d ι v.B v.D (f.n i) := fun b =>
  (l.map (fun e => v.shadow i e b)).prod

theorem run [Curves.ProGalois] [HasMarkedCover] (kit : Meromorphic.HeightEstimates.{0})
    {l : List (Leg (Port P ι) d ι)} (h : Pattern v.X l) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      MatrixHeight.run (v.sgm i b) (v.z i b) (v.program l (f.n i) b).val =
        (1 ⊗ₖ (twistPair v.tw i v.s b)⁻¹.pmat ℂ) *
          (OAI.Analysis.BlockShear.blockDilation (v.whole i l b)).val *
          (1 ⊗ₖ (twistPair v.tw i v.s b).pmat ℂ) := by
  filter_upwards [v.seed.matched v.s] with i hi
  filter_upwards [hi] with b hb
  let t (m : Port P ι) := galPair d (v.B (f.n i)) (Calibration.Site b) (v.sgm i b)
    (m.post (v.Y (f.n i))).site (m.post (v.on i b)).site
  have e : t Port.origin = twistPair v.tw i v.s b := by
    unfold t
    rw [Port.post_origin, Port.post_origin, galPair, galPerm, hb.2.2]
  rw [← e]
  exact run_blockDilation h.walkValid t (fun j => v.op j (f.n i) b)
    (fun j => j.gate (v.on i b) (v.B (f.n i)) (Calibration.Site b)
      (v.D (f.n i) b) (v.M (f.n i) b))
    (fun j hj => (h.valid j hj).covariant _ _ kit _ _ hb.2.1 hb.1) (v.z i b)

end View
end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
