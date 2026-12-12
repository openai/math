module

public import OAI.NumberTheory.Transcendence.MixedTate.Jac.Algebraize
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.PathCocycle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Path cocycles with logarithmic behaviour

Local developments are required on analytic disks; allowed logarithmic
singularities on punctured disks centred on the boundary.
Map a log parameter t to exp(t) in the disk. The increments must admit,
near the puncture, a primitive F(exp t) + t·v where F is holomorphic at
zero; v will be the residue. The precise predicate only involves *differences*
to smooth out all branch issues.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jac

open AlgebraicGeometry CategoryTheory Analytic Filter Set Topology

variable {U X : SchFT qbar} {j : U ⟶ X}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

def IncrementOn (c : PathCocycle (U.pt qfiber) V) (φ : ℂ → U.pt qfiber)
    (F : ℂ → V) (S : Set ℂ) : Prop :=
  ∀ ⦃x y : S⦄ (p : Path x y) (q : Path (φ x) (φ y)),
    (∀ t, q t = φ (p t)) → c.eval q = F y - F x

/-- Holomorphic local development in the interior. -/
def Regular (c : PathCocycle (U.pt qfiber) V) : Prop :=
  ∀ φ : ℂ → U.pt qfiber, HolAt φ 0 →
    ∃ F, AnalyticAt ℂ F 0 ∧ ∃ S ∈ 𝓝 (0 : ℂ), IncrementOn c φ F S

/-- Holomorphic local development in the interior, logarithmic
behaviour on punctured disks. -/
structure Moderate (j : U ⟶ X) (c : PathCocycle (U.pt qfiber) V) : Prop where
  regular : Regular c
  expansion (φ : ℂ → U.pt qfiber) (h : Disk j φ) :
    ∃ F : ℂ → V, AnalyticAt ℂ F 0 ∧ ∃ v : V, ∃ S ∈ 𝓝 (0 : ℂ),
      IncrementOn c (φ ∘ Complex.exp) (fun t => F (Complex.exp t) + t • v)
        (Complex.exp ⁻¹' S)

variable {c : PathCocycle (U.pt qfiber) V} {φ : ℂ → U.pt qfiber} {F : ℂ → V}
  {S T : Set ℂ}

namespace IncrementOn

omit [NormedSpace ℂ V] in
lemma mono (h : IncrementOn c φ F S) (h' : T ⊆ S) : IncrementOn c φ F T := by
  intro x y p
  exact h (p.map (continuous_inclusion h'))

omit [NormedSpace ℂ V] in
lemma develops (h : IncrementOn c φ F S) (hφ : Continuous (S.domRestrict φ)) :
    (c.pull ⟨S.domRestrict φ,hφ⟩).Develops (S.domRestrict F) := by
  intro x y p
  exact h p _ (fun _ => rfl)

end IncrementOn

lemma Regular.pathCont (h : Regular c) (hu : IsCurve U) : c.PathCont := by
  apply c.pathCont
  intro x
  obtain ⟨e,he,rfl⟩ := curve_chart hu x
  obtain ⟨F,hF,S,hS,hinc⟩ := h e (e.regAt he)
  let e' := e.restr S
  have zero : (0 : ℂ) ∈ e'.source := ⟨he, mem_interior_iff_mem_nhds.mpr hS⟩
  have emb : IsOpenEmbedding (e'.source.domRestrict e) :=
    e'.toOpenPartialHomeomorph.isOpenEmbedding_restrict
  refine c.smallAt_of_openEmbedding ⟨_, emb.continuous⟩ emb (y := ⟨0, zero⟩) ?_
  have sub : e'.source ⊆ S := fun z hz => interior_subset hz.2
  exact ((hinc.mono sub).develops emb.continuous).smallAt
    (hF.continuousAt.comp (f := Subtype.val) continuous_subtype_val.continuousAt)

/-- Interior increments from the center are holomorphic. -/
lemma Regular.center (h : Regular c) (hφ : HolAt φ 0) :
    ∃ g : ℂ → V, AnalyticAt ℂ g 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), ∃ q : Path (φ 0) (φ z), c.eval q = g z := by
  obtain ⟨F,hF,S,hS,hinc⟩ := h φ hφ
  refine ⟨_, hF.sub (analyticAt_const (v := F 0)), ?_⟩
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hS hφ.eventually)
  let T := Metric.ball (0 : ℂ) r
  have sub : T ⊆ S := fun _ hx => (hb hx).1
  have hc : ContinuousOn φ T := fun _ hx =>
    (hb hx).2.continuousAt.continuousWithinAt
  have h0 : (0 : ℂ) ∈ T := Metric.mem_ball_self hr
  have : PathConnectedSpace T := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_ball _ _).isPathConnected ⟨_,h0⟩)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
  let p := PathConnectedSpace.somePath (⟨0,h0⟩ : T) ⟨z,hz⟩
  exact ⟨p.map hc.domRestrict, hinc.mono sub p _ fun _ => rfl⟩

/-! ### Linearity -/

def zeroCocycle (U : SchFT qbar) (V : Type) [NormedAddCommGroup V] :
    PathCocycle (U.pt qfiber) V where
  eval _ := 0
  trans _ _ := (add_zero _).symm
  homotopy _ := rfl

def addCocycle (c d : PathCocycle (U.pt qfiber) V) :
    PathCocycle (U.pt qfiber) V where
  eval p := c.eval p + d.eval p
  trans _ _ := by rw [c.trans,d.trans,add_add_add_comm]
  homotopy h := by rw [c.homotopy h,d.homotopy h]

lemma Regular.zero : Regular (zeroCocycle U V) :=
  fun _ _ => ⟨_, analyticAt_const (v := (0 : V)), _, univ_mem, fun _ _ _ _ _ => (sub_self _).symm⟩

lemma Moderate.zero : Moderate j (zeroCocycle U V) where
  regular := .zero
  expansion _ _ := by
    refine ⟨_, analyticAt_const (v := (0 : V)), 0, _, univ_mem, ?_⟩
    intros x y _ _ _
    simp [zeroCocycle]

variable {d : PathCocycle (U.pt qfiber) V}

lemma Regular.add (h : Regular c) (k : Regular d) : Regular (addCocycle c d) := by
  intro φ hφ
  obtain ⟨F,hF,S,hS,hc⟩ := h φ hφ
  obtain ⟨G,hG,T,hT,hd⟩ := k φ hφ
  refine ⟨_, hF.add hG, _, inter_mem hS hT, ?_⟩
  intro x y p q hpq
  simp only [addCocycle, hc.mono inter_subset_left p q hpq,
    hd.mono inter_subset_right p q hpq, Pi.add_apply]
  abel

lemma Moderate.add (h : Moderate j c) (k : Moderate j d) :
    Moderate j (addCocycle c d) where
  regular := h.regular.add k.regular
  expansion φ hφ := by
    obtain ⟨F,hF,v,S,hS,hc⟩ := h.expansion φ hφ
    obtain ⟨G,hG,w,T,hT,hd⟩ := k.expansion φ hφ
    refine ⟨_, hF.add hG, v+w, _, inter_mem hS hT, ?_⟩
    intro x y p q hpq
    simp only [addCocycle, hc.mono (fun _ h => h.1) p q hpq,
      hd.mono (fun _ h => h.2) p q hpq, Pi.add_apply, smul_add]
    abel

def linearMapCocycle (L : V →L[ℂ] W) (c : PathCocycle (U.pt qfiber) V) :=
  c.map L.toLinearMap.toAddMonoidHom

lemma Regular.linearMap (h : Regular c) (L : V →L[ℂ] W) : Regular (linearMapCocycle L c) := by
  intro φ hφ
  obtain ⟨F,hF,S,hS,hc⟩ := h φ hφ
  refine ⟨_, (L.analyticAt _).comp hF, _, hS, ?_⟩
  intro x y p q hpq
  change L (c.eval q) = L _ - L _
  rw [hc p q hpq, map_sub]

lemma Moderate.linearMap (h : Moderate j c) (L : V →L[ℂ] W) :
    Moderate j (linearMapCocycle L c) where
  regular := h.regular.linearMap L
  expansion φ hφ := by
    obtain ⟨F,hF,v,S,hS,hc⟩ := h.expansion φ hφ
    refine ⟨_, (L.analyticAt _).comp hF, L v, _, hS, ?_⟩
    intro x y p q hpq
    change L (c.eval q) = _
    rw [hc p q hpq]
    simp only [map_sub, map_add, map_smul, Function.comp_apply]

/-! ### Local monodromy -/

lemma convex_exp_ball (r : ℝ) (hr : 0 < r) :
    Convex ℝ (Complex.exp ⁻¹' Metric.ball 0 r) := by
  convert! convex_halfSpace_re_lt (Real.log r) using 1
  ext z
  simp only [mem_preimage, Metric.mem_ball, dist_zero_right, Complex.norm_exp, mem_ofPred_eq]
  rw [Real.lt_log_iff_exp_lt hr]

private lemma loop_trivial {D M : Type} [TopologicalSpace D] [TopologicalSpace M]
    [ContractibleSpace D] (b : C(D,M)) {x : M} {z : D} (q : Path x x) (p : Path z z)
    (h : ∀ t, q t = b (p t)) : q.Homotopic (.refl _) := by
  have hx : x = b z := by simpa using h 0
  subst x
  have eq : q = p.map b.continuous := by ext t; exact h t
  rw [eq]
  exact (SimplyConnectedSpace.paths_homotopic p (.refl z)).map b

/-- Around a puncture, a path from a fixed origin has
increment F(z) + log(z) · v; and (2πi) v is the increment
of a loop which is nullhomotopic in the compactification. -/
lemma Moderate.residue [IsOpenImmersion j.hom]
    (h : Moderate j c) (hd : Disk j φ) :
    ∃ (o : U.pt qfiber) (v : V),
      (∃ p : Path o o, c.eval p = (2 * Real.pi * Complex.I) • v ∧
        (p.map (j.an qfiber).continuous).Homotopic (.refl _)) ∧
      ∃ F : ℂ → V, AnalyticAt ℂ F 0 ∧
        ∀ᶠ z in 𝓝[≠] (0 : ℂ),
          ∀ w, Complex.exp w = z → ∃ p : Path o (φ z), c.eval p = F z + w • v := by
  obtain ⟨F,hF,v,S,hS,hc⟩ := h.expansion φ hd
  obtain ⟨b,hb,hbe⟩ := hd
  have hφ := Disk.eventually_hol (j := j) (φ := φ) ⟨b,hb,hbe⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hS (hb.eventually.and
    (eventually_nhdsWithin_iff.mp (hφ.and hbe))))
  let D := Metric.ball (0 : ℂ) r
  have hn := Metric.ball_mem_nhds (0 : ℂ) hr
  have bcont : ContinuousOn b D := fun _ hz => (hball hz).2.1.continuousAt.continuousWithinAt
  let E := Complex.exp ⁻¹' D
  have he : E ⊆ Complex.exp ⁻¹' S := fun _ hx => (hball hx).1
  have hw {w : ℂ} (hw : w ∈ E) := (hball hw).2.2 (Complex.exp_ne_zero w)
  have φcont : ContinuousOn (φ ∘ Complex.exp) E := fun _ hx =>
    ((hw hx).1.continuousAt.comp Complex.continuous_exp.continuousAt).continuousWithinAt
  let B : C(D, X.pt qfiber) := ⟨_, bcont.domRestrict⟩
  let Φ : C(E, U.pt qfiber) := ⟨_, φcont.domRestrict⟩
  let exp : C(E,D) := ⟨fun w => ⟨_,w.property⟩,
    (Complex.continuous_exp.comp continuous_subtype_val).subtype_mk _⟩
  have hne : E.Nonempty := by
    obtain ⟨z,hz,hz0⟩ := (show ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ D ∧ z ≠ 0 from
      Eventually.and (mem_nhdsWithin_of_mem_nhds hn) self_mem_nhdsWithin).exists
    exact ⟨Complex.log z, show Complex.exp (Complex.log z) ∈ D by rwa [Complex.exp_log hz0]⟩
  have : PathConnectedSpace E :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_exp_ball r hr).isPathConnected hne)
  let a : E := Classical.choice inferInstance
  refine ⟨Φ a,v,?_, fun z => F z - (F (exp a) + a.val • v), hF.sub analyticAt_const, ?_⟩
  · let τ := 2 * Real.pi * Complex.I
    have hτ : Complex.exp (a + τ : ℂ) = Complex.exp a := by
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    let t : E := ⟨a + τ, show Complex.exp _ ∈ D by rw [hτ]; exact a.property⟩
    let p := PathConnectedSpace.somePath a t
    have heq : Φ a = Φ t := congrArg φ hτ.symm
    refine ⟨(p.map Φ.continuous).cast rfl heq, ?_, ?_⟩
    · rw [c.cast]
      refine (hc.mono he p (p.map Φ.continuous) (fun _ => rfl)).trans ?_
      dsimp [t]
      rw [hτ, add_smul]
      abel
    · have : ContractibleSpace D :=
        (convex_ball _ _).contractibleSpace ⟨0, Metric.mem_ball_self hr⟩
      have hex : exp a = exp t := Subtype.ext hτ.symm
      exact loop_trivial B _ ((p.map exp.continuous).cast rfl hex) (fun u => (hw (p u).property).2)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with z hz w hwz
    subst z
    let p := PathConnectedSpace.somePath a ⟨w,hz⟩
    refine ⟨p.map Φ.continuous, ?_⟩
    refine (hc.mono he p (p.map Φ.continuous) (fun _ => rfl)).trans ?_
    change F (Complex.exp w) + w • v - (F (exp a) + a.val • v) = _
    abel

end OAI.NumberTheory.Transcendence.MixedTate.Jac
