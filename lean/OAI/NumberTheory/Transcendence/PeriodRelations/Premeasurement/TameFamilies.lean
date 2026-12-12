module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.InitialData
public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Families
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
public import OAI.NumberTheory.Transcendence.Lefschetz.AnalyticMoves
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Geo.An.SNCDense
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamPencil

/-!
# The tame family

We endow the trial geometry with the analytic conditions needed as
an `Orchard`. Port from `One/M/Fam`: Cultivation, Pencil.

* Take a generic complex pencil: all critical points are Morse, with
  distinct critical values. This by perturbation theory over ℂ
  applied to the affine graph.
* We need more: any two critical points can be joined through the
  critical locus over the total parameter space, while avoiding a
  specified proper closed subset downstairs (in V). For this,
  irreducibility of the universal critical scheme on the affine is
  the key.
* By the tube lemma in `Pencil`, we can choose what to avoid so that
  along these paths, moving a sufficiently small nonzero amount in the
  pencil direction stays good.
* Together with move lemmas and global topology this yields all
  required properties.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Cultivation
variable {k₀ : Type} [Field k₀] {ζ : k₀ →+* ℂ}

open Scheme.Hom Scheme.pt SFT

section

variable {X V' Y W : Scheme.{0}}

private structure Linked (f : X ⟶ V') (g : X.Raw) (U : Set (V'.pt ℂ)) (s : V'.pt ℂ) : Prop where
  mem : s ∈ U
  morse (x) : f.pt x = s → f.Critical x g → f.Morse x g
  inj (x y) : f.pt x = s → f.pt y = s → f.Critical x g → f.Critical y g →
    x.eval g = y.eval g → x = y
  links (x y) : f.pt x = s → f.pt y = s → f.Critical x g → f.Critical y g →
    JoinedIn {z | f.Critical z g ∧ f.pt z ∈ U} x y

variable {f : X ⟶ V'} {g : X.Raw} {U : Set (V'.pt ℂ)}

private lemma Linked.of_map
    {p : Y ⟶ W} (a : Y ⟶ X) (b : W ⟶ V') (e : a ≫ f = p ≫ b)
    (d : ∀ y : Y.pt ℂ, Function.Surjective (a.dPt b e (show a.pt y = _ from rfl)))
    (s : W.pt ℂ)
    (lift : ∀ x, f.pt x = b.pt s → f.Critical x g → ∃ y, p.pt y = s ∧ a.pt y = x)
    (h : Linked p (a.rawMap g) (b.pt ⁻¹' U) s) :
    Linked f g U (b.pt s) where
  mem := h.mem
  morse x ex hx := by
    obtain ⟨y,hy,rfl⟩ := lift _ ex hx
    exact Morse.of_map a b e rfl (d y) (h.morse _ hy (hx.map a b e rfl))
  inj x y ex ey hx hy eq := by
    obtain ⟨z,hz,rfl⟩ := lift _ ex hx
    obtain ⟨w,hw,rfl⟩ := lift _ ey hy
    rw [h.inj z w hz hw (hx.map a b e rfl) (hy.map a b e rfl)
      (by rwa [← eval_pt, ← eval_pt])]
  links x y ex ey hx hy := by
    obtain ⟨z,hz,rfl⟩ := lift _ ex hx
    obtain ⟨w,hw,rfl⟩ := lift _ ey hy
    apply ((h.links z w hz hw (hx.map a b e rfl)
      (hy.map a b e rfl)).map a.continuous_pt.continuousOn).mono
    rintro _ ⟨u,⟨hu,mu⟩,rfl⟩
    exact ⟨(critical_map_iff a b e rfl (d u)).mp hu,
      by rw [← Scheme.pt.pt_comp, e, Scheme.pt.pt_comp]; exact mu⟩

private lemma Linked.of_pb
    {p : Y ⟶ W} {a : Y ⟶ X} {b : W ⟶ V'} (sq : IsPullback a p f b)
    {s : W.pt ℂ} (h : Linked p (a.rawMap g) (b.pt ⁻¹' U) s) :
    Linked f g U (b.pt s) :=
  .of_map a b sq.w (fun _ ↦ (bijective_dPt_of_isPullback sq _).2) s
    (fun _ e _ ↦ ⟨sq.ptLift _ _ e, sq.ptLift_snd .., sq.ptLift_fst ..⟩) h

private lemma Linked.of_open
    (a : Y ⟶ X) [IsOpenImmersion a]
    (lift : ∀ x : X.pt ℂ, f.Critical x g → x ∈ Set.range a.pt)
    {s : V'.pt ℂ} (h : Linked (a ≫ f) (a.rawMap g) U s) :
    Linked f g U s := by
  rw [← Scheme.pt.pt_id s]
  refine Linked.of_map a (𝟙 _) (p := a ≫ f) (Category.comp_id _).symm
    (fun _ ↦ ((a.etaleAt _).bijective_relD rfl rfl).2) s ?_ ?_
  · intro x ex hx
    obtain ⟨y,rfl⟩ := lift _ hx
    exact ⟨y, by rw [Scheme.pt.pt_comp, ex, Scheme.pt.pt_id], rfl⟩
  · rwa [show (Scheme.Hom.pt (𝟙 V') : _ → V'.pt ℂ) = id from funext Scheme.pt.pt_id, Set.preimage_id]

end

section

open Analytic

private lemma joinedIn_open [Connectivity] {X : SchFT ℂ}
    [Smooth X.π] [PreirreducibleSpace X.X]
    (U : X.X.Opens) (x y : X.ratPt)
    (hx : x.val.support ∈ U) (hy : y.val.support ∈ U) :
    JoinedIn {z : X.ratPt | z.val.support ∈ U} x y := by
  let Y := X.openSub U
  let i : Y ⟶ X := X.openImm U
  obtain ⟨a,rfl⟩ := (i.mem_range_analytic_pt x).mpr ⟨⟨_,hx⟩,rfl⟩
  obtain ⟨b,rfl⟩ := (i.mem_range_analytic_pt y).mpr ⟨⟨_,hy⟩,rfl⟩
  have : Smooth Y.π := by rw [← i.over]; infer_instance
  have : PreirreducibleSpace Y.X := i.hom.isOpenEmbedding.preirreducibleSpace
  have := (Connectivity.preconn_iff Y (Sp.pt (.id ℂ))).mpr inferInstance
  have : ConnectedSpace Y.ratPt := ⟨⟨a⟩⟩
  have := CManifold.lpc Y.ratPt
  have : PathConnectedSpace Y.ratPt := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨γ⟩ := PathConnectedSpace.joined a b
  refine ⟨γ.map (i.continuous_pt _), fun t ↦ ?_⟩
  exact (γ t).val.support.property

variable {σ : Type} [Fintype σ] {Y : SchFT ℂ}

private lemma decomposes (s : (Params σ ℂ).ratPt)
    (x : (Y.prod (Params σ ℂ)).X.pt ℂ) (e : (Y.snd _).hom.pt x = s.val) :
    ∃ a : Y.ratPt, x = (pairPt a s).val := by
  have hx := (Y.snd _).pt_over x
  rw [e, s.property] at hx
  let t : (Y.prod (Params σ ℂ)).ratPt := ⟨x,hx.symm⟩
  have ht : t = pairPt ((Y.fst _).pt t) s :=
    prod_pt_ext (fst_pairPt ..).symm (by rw [snd_pairPt]; exact Subtype.ext e)
  exact ⟨_, congrArg Subtype.val ht⟩

private lemma linked_total [Connectivity] [Smooth Y.π] [PreirreducibleSpace Y.X]
    (R : Perturbation σ Y) (hr : Y.Renders R.h)
    (U : Set ((Params σ ℂ).X.pt ℂ)) (W : (Params σ ℂ).X.Opens)
    (mem : ∀ z : (Params σ ℂ).ratPt, z.val.support ∈ W → z.val ∈ U)
    (s : (Params σ ℂ).ratPt) (ws : s.val.support ∈ W)
    (sm : Y.SimpleMorse (R.fiber (Params.coord s))) :
    Linked (Y.snd _).hom R.total U s.val where
  mem := mem s ws
  morse x ex cx := by
    obtain ⟨a,rfl⟩ := decomposes s x ex
    have h := R.pair_fiber a s
    exact h.2.2.mpr (sm.morse _ (h.2.1.mp cx))
  inj x y ex ey cx cy e := by
    obtain ⟨a,rfl⟩ := decomposes s x ex
    obtain ⟨b,rfl⟩ := decomposes s y ey
    rw [sm.inj a b ((R.pair_fiber a s).2.1.mp cx) ((R.pair_fiber b s).2.1.mp cy)
      (by rwa [← (R.pair_fiber a s).1, ← (R.pair_fiber b s).1])]
  links x y ex ey cx cy := by
    obtain ⟨M⟩ := R.exists_model
    have := M.smooth hr
    have := M.preirreducibleSpace hr
    let j (z : M.C.ratPt) := M.i.hom.pt z.val
    let op := M.f.hom ⁻¹ᵁ W
    have lift x (e : (Y.snd _).hom.pt x = s.val) (c : (Y.snd _).hom.Critical x R.total) :
        ∃ z : M.C.ratPt, j z = x ∧ z.val.support ∈ op := by
      obtain ⟨z,rfl⟩ := (M.crit.critical_iff _).mp c
      rw [← Scheme.pt.pt_comp, ← comp_hom] at e
      have hz := M.f.pt_over z
      change M.f.hom.pt z = _ at e
      rw [e, s.property] at hz
      refine ⟨⟨z,hz.symm⟩,rfl,?_⟩
      change M.f.hom z.support ∈ W
      rwa [← support_pt, e]
    obtain ⟨a,rfl,ha⟩ := lift x ex cx
    obtain ⟨b,rfl,hb⟩ := lift y ey cy
    apply ((joinedIn_open op a b ha hb).map (f := j)
      (M.i.hom.continuous_pt.comp continuous_subtype_val).continuousOn).mono
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨M.crit.critical _, mem (M.f.pt z) hz⟩

variable {F : Farm ζ}

private lemma ac_connected [Connectivity] (F : Farm ζ) : ConnectedSpace (AC F).X := by
  let e : (AC F).ratPt ≃ₜ F.A.pt (Sp.pt ζ) :=
    (F.A.cart _).pb.anHomeomorph (by simp)
  exact (Connectivity.conn_iff (AC F) _).mp
    (e.symm.surjective.connectedSpace e.symm.continuous)

private lemma exists_linked [Connectivity] (A : Trial F σ)
    (U : Set ((V k₀ σ).pt ℂ))
    (d : MvPolynomial σ k₀) (hd : d ≠ 0)
    (hu : ∀ z, (V.π k₀ σ).pt z = Sp.pt ζ → z.toRingHom d ≠ 0 → z ∈ U) :
    ∃ s, Linked A.v A.t U s := by
  have : Smooth F.A.π := by rw [← (F.X.openImm F.U).over]; infer_instance
  have : Smooth (AC F).π := MorphismProperty.of_isPullback (F.A.cart _).pb inferInstance
  have := ac_connected F
  have := (AC F).π.isIntegral_of_smooth
  obtain ⟨Ω,hΩ,h⟩ := A.toSeed.perturbation.simple_morse
    A.toSeed.renders_perturbation (by norm_num)
  let k := ζ
  have dne : MvPolynomial.map k d ≠ 0 :=
    (MvPolynomial.map_injective k k.injective).ne hd |>.trans_eq (map_zero _)
  have : Nonempty (Params σ ℂ).X := inferInstanceAs (Nonempty (PrimeSpectrum _))
  obtain ⟨s,hs,sd⟩ := Params.exists_ratPt_mem_avoid hΩ.nonempty dne
  obtain ⟨j,sq,e⟩ := A.complexGraph
  refine ⟨_, Linked.of_open A.i.hom (fun _ ↦ A.critical_range)
    (Linked.of_pb sq (s := s.val) ?_)⟩
  rw [e]
  let W : (Params σ ℂ).X.Opens := PrimeSpectrum.basicOpen (MvPolynomial.map k d)
  refine linked_total _ A.toSeed.renders_perturbation _ W ?_ s
    ((Params.mem_basicOpen ..).mpr sd) (h s hs)
  intro z hz
  refine hu _ ?_ ?_
  · rw [← Scheme.pt.pt_comp]
    change ((Params.cart σ ζ).hom ≫ (Params σ k₀).π).pt z.val = _
    rw [(Params.cart σ ζ).pb.w,Scheme.pt.pt_comp,z.property]
    simp
  rw [Params.cart_hom, Sp.map_pt, Sp.toRingHom_pt, RingHom.comp_apply,
    ← Sp.eval_raw, eval_ne_zero_iff, Sp.raw_unit_iff]
  exact hz

end

/-! ## Criterion -/

section
open Betti MumfordTate.M.Pencil Filter

variable {E : Type} [TopologicalSpace E] {X V : Scheme.{0}}
    {π : X ⟶ V} {d : X ⟶ Sp k₀} {b : V ⟶ Sp k₀}

local notation "T" => d.An (Sp.pt ζ)

private lemma pb_homeo {F : T → E × ℂ} (c : Continuous F) -- keep topology
    (ov : π ≫ b = d)
    (v : V.pt ℂ → E) (inj : Set.InjOn v {y | b.pt y = Sp.pt ζ})
    (w : ∀ t, (F t).1 = v (π.pt t.val)) (s : V.pt ℂ) (hs : b.pt s = Sp.pt ζ) :
    ∃ r : PB F (v s) ≃ₜ π.An s, ∀ p, (r p).val = p.val.1.val := by
  have him (t : T) : b.pt (π.pt t.val) = Sp.pt ζ := by rw [← Scheme.pt.pt_comp,ov,t.property]
  let inc (x : π.An s) : T := ⟨x.val,by rw [← ov, Scheme.pt.pt_comp, x.property, hs]⟩ -- dependence d
  have ci : Continuous inc := continuous_subtype_val.subtype_mk _
  let r : PB F (v s) ≃ₜ π.An s := {
    toFun p := ⟨p.val.1.val, inj (him _) hs (by rw [← w, p.property]; rfl)⟩
    invFun x := ⟨(inc x, (F (inc x)).2),
      Prod.ext (by rw [w]; exact congrArg v x.property) rfl⟩
    left_inv p := Subtype.ext (Prod.ext rfl (show (F p.val.1).2 = _ from congrArg (Prod.snd (α := E)) p.property))
    right_inv _ := rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val.fst).subtype_mk _
    continuous_invFun := (ci.prodMk (c.snd.comp ci)).subtype_mk _
  }
  exact ⟨r,fun _ => rfl⟩

lemma criterion {F : T → E × ℂ} {n : ℕ}
    (c : Continuous F) (ov : π ≫ b = d) (v : V.pt ℂ → E)
    (vinj : Set.InjOn v {y | b.pt y = Sp.pt ζ})
    (g : X.Raw) (cont : Continuous (fun x : X.pt ℂ ↦ (v (π.pt x), x.eval g)))
    (w : ∀ t, F t = (v (π.pt t.val), t.val.eval g))
    (sm : Smooth π) (hd : ∀ x, π.rdim x = n) (reg : X.RegOn Set.univ g)
    {good : Set (E × ℂ)} {U : Set E} (tube : Tube good U) (s : V.pt ℂ)
    (hs : b.pt s = Sp.pt ζ) (su : v s ∈ U)
    (bad : ∀ x : X.pt ℂ, π.Critical x g → b.pt (π.pt x) = Sp.pt ζ →
      (v (π.pt x), x.eval g) ∉ good)
    (morse : ∀ x, π.pt x = s → π.Critical x g → π.Morse x g)
    (inj : ∀ x y, π.pt x = s → π.pt y = s → π.Critical x g → π.Critical y g →
      x.eval g = y.eval g → x = y)
    (links : ∀ x y, π.pt x = s → π.pt y = s → π.Critical x g → π.Critical y g →
      JoinedIn {z | π.Critical z g ∧ b.pt (π.pt z) = Sp.pt ζ ∧ v (π.pt z) ∈ U} x y) :
    ∃ nodes, IsPencil n F good (v s) nodes := by
  obtain ⟨r, hr⟩ := pb_homeo c ov v vinj (fun t ↦ congrArg Prod.fst (w t)) s hs
  have ev (p) : (r p).val.eval g = proj F (v s) p := by
    rw [hr]
    exact congrArg Prod.snd ((w _).symm.trans p.property)
  refine ⟨{p | π.Critical (r p).val g}, tube.cofinite _ su, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact CanMove.of_chart r.toOpenPartialHomeomorph trivial
      (move_of_not_critical (r p) (π.smoothAt _) (reg _ trivial) hp)
      (Eventually.of_forall fun q ↦ ⟨ev q, Iff.rfl⟩)
  · intro p hp
    exact MorseAt.of_homeomorph r
      (morseAt (r p) (π.smoothAt _) (hd _) (reg _ trivial)
        (morse _ (r p).property hp)) ev
  · intro p hp
    have := bad _ hp (by rw [(r p).property, hs])
    rwa [(r p).property, ev] at this
  · intro p hp q hq eq
    exact r.injective (Subtype.ext
      (inj _ _ (r p).property (r q).property hp hq (by rw [ev, ev, eq])))
  · intro p q hp hq
    obtain ⟨γ, hγ⟩ := links _ _ (r p).property (r q).property hp hq
    have eq (t) : line (v s) (proj F (v s) t) =
        (v (π.pt (r t).val), (r t).val.eval g) := by rw [(r t).property, ev]; rfl
    exact ⟨(γ.map cont).cast (eq p) (eq q),
      tube.along _ (fun t ↦ (hγ t).2.2) (fun t ↦ bad _ (hγ t).1 (hγ t).2.1)⟩

end

/-! ## Complex parameters -/

variable {σ : Type}

namespace V
variable (ζ)

def subst (s : σ → ℂ) : MvPolynomial σ k₀ →+* ℂ :=
  MvPolynomial.eval₂Hom (ζ) s

lemma continuous_subst (d : MvPolynomial σ k₀) : Continuous (fun s ↦ subst ζ s d) := by
  induction d using MvPolynomial.induction_on with
  | C => simp only [subst,MvPolynomial.eval₂Hom_C]; exact continuous_const
  | add _ _ ih jh => simp only [map_add]; exact ih.add jh
  | mul_X _ j ih =>
    simp only [map_mul, subst, MvPolynomial.eval₂Hom_X']
    exact ih.mul (continuous_apply _)

def coord : C((V k₀ σ).pt ℂ, σ → ℂ) :=
  ⟨fun z j => z.toRingHom (MvPolynomial.X j),
    continuous_pi fun _ ↦ Sp.continuous_toRingHom_apply ..⟩

lemma subst_coord (z : (V k₀ σ).pt ℂ) (hz : (π k₀ σ).pt z = Sp.pt ζ) :
    subst ζ (coord z) = z.toRingHom := by
  have hz' : z.toRingHom.comp MvPolynomial.C = ζ := by
    simpa [π] using congrArg Scheme.pt.toRingHom hz
  ext
  · simp [subst,RingHom.congr_fun hz']
  · simp [subst,coord]

@[simp]
lemma coord_subst (w : σ → ℂ) :
    coord (Sp.pt (subst ζ w)) = w := by
  ext
  simp [coord,subst]

lemma subst_over (w : (σ → ℂ)) :
    (π k₀ σ).pt (Sp.pt (subst ζ w)) = Sp.pt ζ := by
  rw [π,Sp.map_pt,Sp.toRingHom_pt]; congr 1
  exact RingHom.ext fun _ => MvPolynomial.eval₂Hom_C ..

def coordinates (σ : Type) : (π k₀ σ).An (Sp.pt ζ) ≃ₜ (σ → ℂ) where
  toFun z := coord z.val
  invFun w := ⟨Sp.pt (subst ζ w),subst_over ζ w⟩
  left_inv z := Subtype.ext ((congrArg Sp.pt (subst_coord ζ z.val z.property)).trans
    (Sp.pt_toRingHom z.val))
  right_inv := coord_subst ζ
  continuous_toFun := coord.continuous.comp continuous_subtype_val
  continuous_invFun := (Sp.continuous_pt (continuous_subst ζ)).subtype_mk _

lemma coord_inj : Set.InjOn coord {y | (π k₀ σ).pt y = Sp.pt ζ} :=
  fun _ hx _ hy h => congrArg Subtype.val
    (show (⟨_,hx⟩ : (π k₀ σ).An (Sp.pt ζ)) = ⟨_,hy⟩ from (coordinates ζ σ).injective h)

end V

open Polynomial

namespace P

variable (ζ)

def subst (w : (σ → ℂ) × ℂ) : Poly k₀ σ →+* ℂ :=
  eval₂RingHom (V.subst ζ w.1) w.2

lemma continuous_subst (q : Poly k₀ σ) :
    Continuous (fun w ↦ subst ζ w q) := by
  induction q using Polynomial.induction_on with
  | C d =>
    simp only [subst, coe_eval₂RingHom, eval₂_C]
    exact (V.continuous_subst ζ d).comp continuous_fst
  | add _ _ ih jh => simp only [map_add]; exact ih.add jh
  | monomial n a ih =>
    simp only [pow_succ, ← mul_assoc, map_mul]
    simp only [map_mul] at ih
    refine ih.mul ?_
    simp [subst]
    exact continuous_snd

def coord : C((P k₀ σ).pt ℂ, (σ → ℂ) × ℂ) :=
  ⟨fun z => (V.coord ((v k₀ σ).pt z), z.toRingHom X),
    (V.coord.continuous.comp (v k₀ σ).continuous_pt).prodMk
      (Sp.continuous_toRingHom_apply _ _)⟩

lemma subst_coord (z : (P k₀ σ).pt ℂ) (hz : (π k₀ σ).pt z = Sp.pt ζ) :
    subst ζ (coord z) = z.toRingHom := by
  rw [π,Scheme.pt.pt_comp] at hz
  change eval₂RingHom (V.subst ζ (V.coord ((v k₀ σ).pt z))) (z.toRingHom X) = _
  rw [V.subst_coord ζ _ hz,v,Sp.map_pt,Sp.toRingHom_pt]
  exact Polynomial.ringHom_ext (fun p ↦ by simp) (by simp)

@[simp]
lemma coord_subst (w : (σ → ℂ) × ℂ) :
    coord (Sp.pt (subst ζ w)) = w := by
  ext
  · simp [coord,v,V.coord,subst,V.subst]
  · simp [coord,subst]

lemma subst_over (w : ((σ → ℂ) × ℂ)) :
    (π k₀ σ).pt (Sp.pt (subst ζ w)) = Sp.pt ζ := by
  rw [π,v,V.π, ← Sp.map_comp,Sp.map_pt,Sp.toRingHom_pt]; congr 1
  ext; simp [subst,V.subst]

def coordinates (σ : Type) : (π k₀ σ).An (Sp.pt ζ) ≃ₜ ((σ → ℂ) × ℂ) where
  toFun z := coord z.val
  invFun w := ⟨Sp.pt (subst ζ w),subst_over ζ w⟩
  left_inv z := Subtype.ext ((congrArg Sp.pt (subst_coord ζ z.val z.property)).trans
    (Sp.pt_toRingHom z.val))
  right_inv := coord_subst ζ
  continuous_toFun := coord.continuous.comp continuous_subtype_val
  continuous_invFun := (Sp.continuous_pt (continuous_subst ζ)).subtype_mk _

lemma coord_inj : Set.InjOn coord {y | (π k₀ σ).pt y = Sp.pt ζ} :=
  fun _ hx _ hy h => congrArg Subtype.val
    (show (⟨_,hx⟩ : (π k₀ σ).An (Sp.pt ζ)) = ⟨_,hy⟩ from (coordinates ζ σ).injective h)

lemma coord_fst (z : (P k₀ σ).pt ℂ) :
    (coord z).1 = V.coord ((v k₀ σ).pt z) := rfl

lemma coord_s (z : (P k₀ σ).pt ℂ) (j : σ) :
    (coord z).1 j = z.eval (s j) := by
  rw [coord_fst, s, ← eval_pt, V.s, Sp.eval_raw]
  rfl

lemma coord_t (z : (P k₀ σ).pt ℂ) :
    (coord z).2 = z.eval (t k₀ σ) := by rw [t, Sp.eval_raw]; rfl

private lemma join (q : Poly k₀ σ) (x y : (σ → ℂ) × ℂ)
    (hx : subst ζ x q ≠ 0) (hy : subst ζ y q ≠ 0) :
    JoinedIn {z | subst ζ z q ≠ 0} x y := by
  let L (x y : ℂ) : ℂ[X] := C x + Polynomial.X * (C y - C x)
  let z (w : ℂ) := ((fun j ↦ x.1 j + w * (y.1 j - x.1 j)), x.2 + w * (y.2 - x.2))
  have cont : Continuous z := by unfold z; fun_prop
  let v := MvPolynomial.eval₂Hom (C.comp ζ) (fun j ↦ L (x.1 j) (y.1 j))
  let p := eval₂RingHom v (L x.2 y.2)
  have spec (w) : (evalRingHom w).comp p = subst ζ (z w) := by
    ext <;> simp [p,v,L,z,subst,V.subst]
  have eval (w) : (p q).eval w = subst ζ (z w) q := RingHom.congr_fun (spec w) q
  have z₀ : z 0 = x := by simp [z]
  have z₁ : z 1 = y := by simp [z]
  have h₀ : (p q).eval 0 ≠ 0 := by rwa [eval,z₀]
  have h₁ : (p q).eval 1 ≠ 0 := by rwa [eval,z₁]
  have ne : p q ≠ 0 := by intro h; rw [h] at h₀; simp at h₀
  have conn := (finite_setOfPred_isRoot ne).countable.isPathConnected_compl_of_one_lt_rank
    (by simp)
  rw [← z₀, ← z₁]
  exact ((conn.joinedIn 0 h₀ 1 h₁).map cont.continuousOn).mono (by
    rintro _ ⟨w,hw,rfl⟩
    change subst ζ (z w) q ≠ 0
    rw [← eval]
    exact hw)

end P

namespace Trial

variable [Fintype σ] {F : Farm ζ} (A : Trial F σ)

def map : C(A.S.pt (Sp.pt ζ), (σ → ℂ) × ℂ) :=
  ⟨fun x ↦ P.coord (A.f.pt x.val),
    (P.coord).continuous.comp (A.f.continuous_pt.comp continuous_subtype_val)⟩

lemma pair_eq (x : A.S.X.pt ℂ) :
    P.coord (A.f.pt x) = (V.coord (A.v.pt x), x.eval A.t) := by
  refine Prod.ext ?_ (P.coord_t _ |>.trans (eval_pt ..))
  rw [v, Scheme.pt.pt_comp]; rfl

lemma map_eq (x : A.S.pt (Sp.pt ζ)) :
    A.map x = (V.coord (A.v.pt x.val), x.val.eval A.t) := pair_eq ..

def good : Set ((σ → ℂ) × ℂ) := {w | P.subst ζ w A.q ≠ 0}

lemma mem_good (z : (P k₀ σ).pt ℂ) (hz : (P.π k₀ σ).pt z = Sp.pt ζ) :
    P.coord z ∈ A.good ↔ IsUnit (Sp.raw A.q z.support) := by
  rw [good, Set.mem_ofPred, P.subst_coord ζ z hz, ← Sp.eval_raw, z.eval_ne_zero_iff]

lemma open_good : IsOpen A.good :=
  isOpen_ne_fun (P.continuous_subst ζ _) continuous_const

lemma goodAdmits (x : A.S.pt (Sp.pt ζ)) (hx : A.map x ∈ A.good) :
    A.GoodAt x.val.support :=
  A.goodAt_q _ (by rw [← support_pt, ← A.mem_good _
    (by rw [← Scheme.pt.pt_comp,A.f_over,x.property])]; exact hx)

open Analytic MumfordTate.M.Pencil

lemma exists_pencil [CharZero k₀] [Connectivity] :
    ∃ s nodes, IsPencil F.d A.map A.good s nodes := by
  obtain ⟨d,hd,tube⟩ := tube_of_polynomial A.good (V.subst ζ) (V.continuous_subst ζ) A.q A.q_ne
    (fun _ _ h ↦ by_contra h)
  obtain ⟨s,h⟩ := exists_linked A
    {z | (V.π k₀ σ).pt z = Sp.pt ζ ∧ V.subst ζ (V.coord z) d ≠ 0} d hd
    (fun z hz h => ⟨hz, by rw [V.subst_coord ζ z hz]; exact h⟩)
  have cp := (P.coord.continuous.comp A.f.continuous_pt).congr A.pair_eq
  refine ⟨V.coord s, Cultivation.criterion A.map.continuous A.v_over
    V.coord (V.coord_inj ζ) A.t cp A.map_eq
    inferInstance A.dim_v A.reg_t tube s h.mem.1 h.mem.2 ?_ h.morse h.inj h.links⟩
  intro x hx he ex
  rw [← Scheme.pt.pt_comp,A.v_over] at he
  let z : A.S.pt (Sp.pt ζ) := ⟨x,he⟩
  exact (A.crit_iff x).mp hx (A.goodAdmits z (by rw [A.map_eq]; exact ex)).1.smoothAt

lemma path_good [CharZero k₀] [Connectivity] : IsPathConnected A.good := by
  obtain ⟨s,n,h⟩ := A.exists_pencil
  obtain ⟨z,hz⟩ := h.cofinite.exists_notMem
  have hx : (s,z) ∈ A.good := not_not.mp hz
  exact ⟨_,hx,fun y hy ↦ P.join ζ _ _ y hx hy⟩

open Orchard

lemma trivial (U : F.X.X.Opens) (hu : U ≤ F.U) :
    TrivialOver A.projection A.map U := by
  let e := (A.isPullback_open U hu).anProdHomeomorph (s := Sp.pt ζ)
    (A.projection.openSub _ U le_rfl).over
  have h := (e.trans ((Homeomorph.refl _).prodCongr (V.coordinates ζ σ))).isHomeomorph
  unfold TrivialOver
  convert h using 1
  funext x
  refine Prod.ext rfl ?_
  change (A.map _).1 = V.coord (((A.S.openImm _).hom ≫ A.v).pt x.val)
  rw [A.map_eq,Scheme.pt.pt_comp]
  rfl

lemma path_total : PathConnectedSpace (A.S.pt (Sp.pt ζ)) := by
  have : ConnectedSpace (A.G.pt (Sp.pt ζ)) := by
    have h := A.trivial _ le_rfl
    unfold TrivialOver at h
    exact (h.homeomorph _).symm.surjective.connectedSpace (h.homeomorph _).symm.continuous
  apply pathConnectedSpace_pt_of_snc A.snc_total A.i
  intro x hx
  simp only [Scheme.IdealSheafData.support_comap] at hx
  exact A.range_i x ((F.memU _).mpr fun j _ ↦ hx j)

open Betti

lemma copen_iff (x : A.S.pt (Sp.pt ζ)) (U : F.X.X.Opens) :
    x ∈ copen (A.projection.hom ⁻¹ᵁ U) ↔ A.p x.val.support ∈ U := by
  rw [copen, Hom.mem_range_analytic_pt]
  exact ⟨by rintro ⟨y, e⟩; rw [← e]; exact y.property, fun hx ↦ ⟨⟨_,hx⟩,rfl⟩⟩

lemma move [AnalyticMoves] (x : A.S.pt (Sp.pt ζ)) (hx : A.GoodAt x.val.support)
    (U : F.X.X.Opens) (B : (Fin F.n → Prop) → Prop)
    (hu : ∀ z, z ∈ U ↔ B (fun j ↦ z ∈ (F.D j).support)) :
    CanMove A.map (copen (A.projection.hom ⁻¹ᵁ U)) x := by
  have e : copen (ζ := ζ) (A.projection.hom ⁻¹ᵁ U) =
      Subtype.val ⁻¹' {y | B (fun j ↦ y.support ∈ ((F.D j).comap A.p).support)} := by
    ext
    simp only [copen_iff, hu, Set.mem_preimage, Set.mem_ofPred,
      Scheme.IdealSheafData.support_comap]
    rfl
  rw [e]
  refine CanMove.pullback (hx.1.canMove (x := x.val) B)
    (continuous_subtype_val.comp (P.coordinates ζ σ).symm.continuous)
    (fun y ↦ congrArg Subtype.val
      ((P.coordinates ζ σ).symm_apply_apply (A.f.an A.f_over y)).symm)
    (.of_comp (continuous_subtype_val.prodMk A.map.continuous)
      continuous_fst Topology.IsEmbedding.subtypeVal)
    (fun y w he ↦ ⟨⟨y,by
      rw [← A.f_over, Scheme.pt.pt_comp,he]
      exact ((P.coordinates ζ σ).symm w).property⟩,rfl,?_⟩)
  change P.coord (A.f.pt y) = w
  rw [he]
  exact (P.coordinates ζ σ).apply_symm_apply w

lemma proper_map : IsProperMap A.map := by
  have eq : (A.map : _ → _) = (P.coordinates ζ σ) ∘ A.f.an A.f_over := by
    ext
    all_goals rfl
  rw [eq]
  exact (P.coordinates ζ σ).isProperMap.comp (A.f.isProperMap_an A.f_over)

/-- A trial supplies all tame-family data. -/
def family [CharZero k₀] [Connectivity] [AnalyticMoves] : Orchard F where
  S := A.S
  p := A.projection
  σ := σ
  f := A.map
  good := A.good
  s := A.exists_pencil.choose
  nodes := A.exists_pencil.choose_spec.choose
  proper := A.proper_map
  open_good := A.open_good
  path_good := A.path_good
  smooth := A.smooth_total
  path_S := A.path_total
  trivial := A.trivial
  move_boundary x hx :=
    A.move x (A.goodAt_boundary _ (mt (A.copen_iff x F.U).mpr hx))
      F.U (fun p ↦ ∀ j ∈ F.isB, ¬ p j) F.memU
  move_good x hx :=
    A.move x (A.goodAdmits x hx) F.W (fun p ↦ ∀ j, ¬ p j) F.memW
  pencil := A.exists_pencil.choose_spec.choose_spec

end Trial

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Cultivation
