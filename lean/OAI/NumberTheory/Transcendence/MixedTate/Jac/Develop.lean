module

public import OAI.NumberTheory.Transcendence.MixedTate.Jac.Moderate
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XBetti
public import OAI.NumberTheory.Transcendence.Geo.Betti.RelPath

/-!
# Developing a rational-lattice valued period map

Suppose a rational linear map from relative H₁ to the Lie algebra of a
commutative algebraic group is represented on relative paths by a path
cocycle on X. Suppose its image is in the rational period lattice. If
integral cohomology spans, some uniform natural multiple N > 0 on all
paths lands in the lattice itself. Thus the cocycle scaled by N can be
exponentiated to develop a function based on the marking. If the cocycle
has holomorphic increments, the function is holomorphic. Its induced
map on H₁ recovers N times the given map via the exponential lattice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jac

open AlgebraicGeometry CategoryTheory Analytic Filter Set Topology Betti

section Top

variable {X D : Type} [TopologicalSpace X] [TopologicalSpace D]

def arc (d : C(D,X)) {x y : D} (p : Path (d x) (d y)) :
    Module.Dual ℚ (relCohom ℚ d 1) :=
  (relValue d p).toRatLinearMap

def loop {x : X} (p : Path x x) : Module.Dual ℚ (cohom ℚ X 1) :=
  (loopValue p).toRatLinearMap

lemma arc_loop (d : C(D,X)) {x : D} (p : Path (d x) (d x)) :
    arc d p = (πH ℚ d 1).dualMap (loop p) :=
  LinearMap.ext (relValue_loop d p)

lemma pi_bijective (d : C(D,X)) [PathConnectedSpace X] [Subsingleton D] [Nonempty D] :
    Function.Bijective (πH ℚ d 1) := by
  constructor
  · intro a b e
    apply relValue_ext_based d (x := Classical.ofNonempty)
    intro y
    rw [Subsingleton.elim y Classical.ofNonempty]
    intro p
    exact DFunLike.congr_fun (arc_loop d p) a |>.trans
      ((congrArg (loop p) e).trans (DFunLike.congr_fun (arc_loop d p) b).symm)
  · intro a
    apply (exact_πH_pullH ℚ d 1 a).mp
    apply loopValue_ext
    intro x p
    have hp : p = Path.refl x := by ext; exact Subsingleton.elim _ _
    rw [hp, loopValue_refl, loopValue_refl]

lemma arc_ext {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (d : C(D,X)) [PathConnectedSpace X] [Nonempty D]
    [FiniteDimensional ℚ (relCohom ℚ d 1)]
    {f g : Module.Dual ℚ (relCohom ℚ d 1) →ₗ[ℚ] M}
    (h : ∀ x y : D, ∀ p : Path (d x) (d y), f (arc d p) = g (arc d p)) : f = g := by
  have hbot : (f.eqLocus g).dualCoannihilator = ⊥ := by
    apply bot_unique; intro a ha; rw [Submodule.mem_bot]
    apply relValue_ext_based d (x := Classical.ofNonempty)
    intro y p
    rw [map_zero]
    exact (Submodule.mem_dualCoannihilator a).mp ha (arc d p) (LinearMap.mem_eqLocus.mpr (h _ _ p))
  apply LinearMap.ext
  intro v
  rw [← LinearMap.mem_eqLocus, ← Subspace.dualCoannihilator_dualAnnihilator_eq (W := f.eqLocus g),
    hbot, Submodule.dualAnnihilator_bot]
  trivial

structure IntegerSpan (d : C(D,X)) : Prop where
  fin : FiniteDimensional ℚ (relCohom ℚ d 1)
  span : ⊤ ≤ Submodule.span ℚ (Set.range ((relPost d (Int.castAddHom ℚ)).H 1))

lemma clear_denominators {d : C(D,X)} {S : Scheme.{0}} {G : AGp S} {s : S.pt ℂ}
    (hs : IntegerSpan d) {g : Module.Dual ℚ (relCohom ℚ d 1) →ₗ[ℚ] G.Lie s}
    (hr : LinearMap.range g ≤ G.latticeQ s) :
    ∃ n : ℕ, 0 < n ∧ ∀ x y : D, ∀ p : Path (d x) (d y), n • g (arc d p) ∈ G.lattice s := by
  classical
  have := hs.fin
  obtain ⟨ι, b, hb⟩ : ∃ (ι : Type) (b : Module.Basis ι ℚ (relCohom ℚ d 1)),
      range b ⊆ range ((relPost d (Int.castAddHom ℚ)).H 1) :=
    ⟨_, _, Module.Basis.ofSpan_subset hs.span⟩
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  choose n hn hi using fun i => AGp.mem_latticeQ.mp (hr ⟨b.dualBasis i, rfl⟩)
  refine ⟨∏ i, n i, Finset.prod_pos (fun i _ => hn i), fun x y p => ?_⟩
  rw [← b.dualBasis.sum_repr (arc d p), map_sum, Finset.smul_sum]
  apply Submodule.sum_mem
  intro i h
  obtain ⟨m, e⟩ := Finset.dvd_prod_of_mem n h
  obtain ⟨a, ha⟩ := hb (mem_range_self i)
  have hc : arc d p (b i) = ((relValue d p a : ℤ) : ℚ) := ha ▸ relValue_post d p (Int.castAddHom ℚ) a
  rw [b.dualBasis_repr, hc, map_smul, Int.cast_smul_eq_zsmul, smul_comm, e, mul_comm, mul_smul]
  exact Submodule.smul_mem _ _ (nsmul_mem (hi i) _)

end Top

section Push

variable {S : Scheme.{0}} [AGp.ExpTheory]

/-- Relative rational H₁ with a single marker (the identity) is identified
with the rational lattice via path lifting and the exponential. -/
def latticeH (G : AGp S) (s : S.pt ℂ) [PreconnectedSpace (G.pt s)] :
    G.latticeQ s ≃ₗ[ℚ] H1 G.zeroHom s :=
  haveI : PathConnectedSpace (G.alg.pt s) := G.pathConnected_pt s
  haveI : Nonempty ((SFT.base S).pt s) := ⟨SFT.basePt s⟩
  (Module.evalEquiv ℚ _).trans
    ((LinearEquiv.ofBijective (πH ℚ (G.zeroHom.an s) 1) (pi_bijective _)).trans
      (G.hBettiQ s)).dualMap

variable {G : AGp S} {s : S.pt ℂ}

lemma latticeH_arc [PreconnectedSpace (G.pt s)] {x : (SFT.base S).pt s}
    (p : Path (G.zeroHom.an s x) (G.zeroHom.an s x)) :
    ((latticeH G s).symm (arc (G.zeroHom.an s) p) : G.Lie s) = AGp.pathLog p := by
  change _ = (G.incQ s (AGp.loopLog p) : G.Lie s)
  apply congrArg Subtype.val
  rw [LinearEquiv.symm_apply_eq]
  apply LinearMap.ext
  intro a
  refine (relValue_loop (G.zeroHom.an s) p a).trans ?_
  exact (AGp.hBettiQ_loopLog (πH ℚ (G.zeroHom.an s) 1 a) p).symm

variable {U D : SchFT qbar} {d : D ⟶ U} {z : PathCocycle (U.pt qfiber) (G.Lie s)}

lemma push_arc [PreconnectedSpace (G.pt s)] (f : Based d G.zeroHom s)
    (hc : z.PathCont) (hd : (z.map (G.exp s)).Develops f.map)
    {x y : D.pt qfiber} (p : Path (d.an qfiber x) (d.an qfiber y)) :
    ((latticeH G s).symm (f.push (arc (d.an qfiber) p)) : G.Lie s) = z.eval p := by
  let b := SFT.basePt s
  let o : G.pt s := G.zeroHom.an s b
  let q : Path o o := (p.map f.map.continuous).cast (f.based x).symm (f.based y).symm
  have hq : f.push (arc (d.an qfiber) p) = arc (G.zeroHom.an s) q :=
    LinearMap.ext <| relValue_pull (d.an qfiber) (G.zeroHom.an s) f.map (.const _ b)
      (ContinuousMap.ext f.based) p q (fun _ => rfl)
  rw [hq, latticeH_arc]
  refine Eq.trans (AGp.pathLog_eq (p := q) (hc.lift p).continuous (hc.lift p).source ?_) (hc.lift p).target
  intro t
  rw [hc.lift_apply]
  let F : U.pt qfiber → G.pt s := f.map
  have hf : F (p 0) = o := (congrArg F p.source).trans (f.based x)
  have h : G.exp s (z.eval (p.subpath 0 t)) = q t - F (p 0) := hd (p.subpath 0 t)
  rw [h, hf, add_sub_cancel]

lemma hol_development (hu : IsCurve U) (hz : Regular z) (f : U.pt qfiber → G.pt s)
    (hd : (z.map (G.exp s)).Develops f) (x) : HolAt f x := by
  obtain ⟨e, he, rfl⟩ := curve_chart hu x
  apply (e.regAt_comp_iff le_rfl he).mp
  obtain ⟨g, hg, hv⟩ := hz.center (e.regAt he)
  have h : HolAt (fun t => f (e 0) + G.exp s (g t)) 0 :=
    regAt_const.add ((AGp.regAt_exp _).comp (holAt_iff.mpr hg))
  apply h.congr
  filter_upwards [hv] with t ht
  obtain ⟨p,hp⟩ := ht
  have eq : G.exp s (z.eval p) = _ := hd p
  rw [← hp, eq, add_sub_cancel]
  rfl

lemma exists_development [Nonempty (D.pt qfiber)] (hu : IsCurve U) (hz : Regular z)
    (hi : ∀ x y, ∀ p : Path (d.an qfiber x) (d.an qfiber y), z.eval p ∈ G.lattice s) :
    ∃ f : Based d G.zeroHom s, (z.map (G.exp s)).Develops f.map := by
  have := hu.conn
  let x : D.pt qfiber := Classical.ofNonempty
  have h (y) (p : Path (d.an qfiber x) (d.an qfiber y)) :
      (z.map (G.exp s)).eval p = 0 := AGp.mem_lattice.mp (hi _ _ p)
  obtain ⟨f,hd,hx⟩ := (z.map (G.exp s)).exists_develops _ (h x)
  have hc : Continuous f := continuous_iff_continuousAt.mpr
    (fun u => (hol_development hu hz f hd u).continuousAt)
  refine ⟨⟨⟨f,hc⟩,?_⟩,hd⟩
  intro y
  have hy := h y (PathConnectedSpace.somePath _ _)
  rw [hd _, hx, sub_zero] at hy
  rw [AGp.zeroHom_pt]
  exact hy

end Push

section Rep

variable {U X D : SchFT qbar}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [Module ℚ V]
  {d : D ⟶ U} {j : U ⟶ X}

/-- A rational map out of H₁ is represented on relative paths by z. -/
def Rep (g : H1 d qfiber →ₗ[ℚ] V) (z : PathCocycle (U.pt qfiber) V) : Prop :=
  ∀ x y, ∀ p : Path (d.an qfiber x) (d.an qfiber y),
    z.eval p = g (arc (d.an qfiber) p)

variable {g : H1 d qfiber →ₗ[ℚ] V} {z : PathCocycle (U.pt qfiber) V}

omit [NormedSpace ℂ V] in
lemma Rep.absolute (hu : IsCurve U) [Nonempty (D.pt qfiber)] (h : Rep g z)
    {x : U.pt qfiber} (p : Path x x) :
    z.eval p = g ((πH ℚ (d.an qfiber) 1).dualMap (loop p)) := by
  have := hu.conn
  let o : D.pt qfiber := Classical.ofNonempty
  let q := PathConnectedSpace.somePath (d.an qfiber o) x
  have he : loop ((q.trans p).trans q.symm) = loop p := by
    unfold loop
    rw [loopValue_conj]
  rw [← he, ← arc_loop, ← h, z.trans, z.trans, z.symm]
  abel

def scale (n : ℕ) (z : PathCocycle (U.pt qfiber) V) :=
  linearMapCocycle (n • ContinuousLinearMap.id ℂ V) z

omit [Module ℚ V] in
lemma scale_eval (n : ℕ) {x y : U.pt qfiber} (p : Path x y) :
    (scale n z).eval p = n • z.eval p := rfl

omit [Module ℚ V] in
lemma Moderate.scale (n : ℕ) (h : Moderate j z) : Moderate j (Jac.scale n z) :=
  h.linearMap _

lemma Rep.scale (n : ℕ) (h : Rep g z) : Rep (n • g) (Jac.scale n z) := by
  intro x y p
  rw [scale_eval, h]
  rfl

/-- Moderate representatives of the scalar coordinates suffice. -/
lemma vector_rep [FiniteDimensional ℂ V]
    (h : ∀ ℓ : Module.Dual ℂ V, ∃ c, Moderate j c ∧ Rep ((ℓ.restrictScalars ℚ).comp g) c) :
    ∃ z, Moderate j z ∧ Rep g z := by
  classical
  let b := Module.finBasis ℂ V
  choose c hc rc using fun i => h (b.coord i)
  have step (s : Finset (Fin (Module.finrank ℂ V))) :
      ∃ z, Moderate j z ∧ ∀ x y, ∀ p : Path (d.an qfiber x) (d.an qfiber y),
        z.eval p = ∑ i ∈ s, b.repr (g (arc (d.an qfiber) p)) i • b i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, .zero, fun _ _ _ => (Finset.sum_empty ..).symm⟩
    | @insert i s hi ih =>
      obtain ⟨z,hz,e⟩ := ih
      refine ⟨_, ((hc i).linearMap (ContinuousLinearMap.toSpanSingleton ℂ (b i))).add hz,
        fun x y p => ?_⟩
      change (c i).eval p • _ + z.eval p = _
      rw [rc, e, Finset.sum_insert hi]
      rfl
  obtain ⟨z,hz,e⟩ := step Finset.univ
  exact ⟨_, hz, fun x y p => (e x y p).trans (b.sum_repr _)⟩

end Rep

section Final

variable {S : Scheme.{0}} [AGp.ExpTheory]
variable {G : AGp S} {s : S.pt ℂ} [PreconnectedSpace (G.pt s)]
variable {U D : SchFT qbar} {d : D ⟶ U} {g : H1 d qfiber →ₗ[ℚ] G.Lie s}

def Realized (f : Based d G.zeroHom s) (g : H1 d qfiber →ₗ[ℚ] G.Lie s) : Prop :=
  ∀ x, ((latticeH G s).symm (f.push x) : G.Lie s) = g x

variable {f : Based d G.zeroHom s}

lemma Realized.kernel {n : ℕ} (hn : 0 < n) (h : Realized f (n • g)) (x) :
    f.push x = 0 ↔ g x = 0 := by
  rw [← map_eq_zero_iff (latticeH G s).symm (latticeH G s).symm.injective,
    ← Subtype.coe_inj, h, LinearMap.smul_apply]
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact smul_eq_zero_iff_right (by positivity)

lemma Realized.surjective {n : ℕ} (hn : 0 < n) (h : Realized f (n • g))
    (hr : G.latticeQ s ≤ LinearMap.range g) : Function.Surjective f.push := by
  intro y
  let v := (latticeH G s).symm y
  obtain ⟨x,hx⟩ := hr (Submodule.smul_mem _ (n : ℚ)⁻¹ v.prop)
  refine ⟨x, (latticeH G s).symm.injective (Subtype.ext ?_)⟩
  rw [h, LinearMap.smul_apply, hx, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]

theorem develop [Nonempty (D.pt qfiber)]
    (hu : IsCurve U) (hs : IntegerSpan (d.an qfiber)) (hr : LinearMap.range g ≤ G.latticeQ s)
    {z : PathCocycle (U.pt qfiber) (G.Lie s)} (hz : Regular z) (h : Rep g z) :
    ∃ (n : ℕ) (f : Based d G.zeroHom s), 0 < n ∧
      ((scale n z).map (G.exp s)).Develops f.map ∧ Realized f (n • g) := by
  obtain ⟨n,hn,hi⟩ := clear_denominators hs hr
  have hz' : Regular (scale n z) := hz.linearMap _
  obtain ⟨f,hf⟩ := exists_development (d := d) hu hz' (by
    intro x y p
    rw [scale_eval, h]
    exact hi x y p)
  refine ⟨n, f, hn, hf, ?_⟩
  have := hs.fin
  have := hu.conn
  have e : (G.latticeQ s).subtype ∘ₗ (latticeH G s).symm.toLinearMap ∘ₗ f.push = n • g :=
    arc_ext _ <| fun x y p =>
      (push_arc f (hz'.pathCont hu) hf p).trans (h.scale n x y p)
  exact DFunLike.congr_fun e

end Final

end OAI.NumberTheory.Transcendence.MixedTate.Jac
