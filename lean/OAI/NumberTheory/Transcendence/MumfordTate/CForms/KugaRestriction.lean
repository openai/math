module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaComparator
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaSnap
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KugaOps
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Slash
import OAI.NumberTheory.Transcendence.MumfordTate.CForms.Plane
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.An.SNCDense
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.Analytic.FormChart
import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmp
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization

/-!
# Restriction argument for Kuga–Sato classes

We transport the planes under coefficient automorphisms after restriction
to the open. Under certain conditions (to be verified via geometry), this
suffices also for the classes from the compactification, and we obtain the
packet.

Also includes basic properties of the space and its classes, and
the final passage back to periods.
-/

@[expose] public section
noncomputable section

open Topology Filter

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open Analytic Analytic.Form

lemma ChartAt.pull_injective_of_dense
    {X Y : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
    [CManifold Y] {f : X → Y} (hf : ∀ x, ChartAt f x) (hd : DenseRange f) :
    Function.Injective (pullGlobal f (fun x => (hf x).regAt)) := by
  intro α β h
  apply Form.ext_of_eqAt
  intro y _
  obtain ⟨n,e,hy⟩ := CManifold.exists_dim y
  apply (eqAt_chart e hy).mpr
  have c (γ : Form Y) : ContinuousAt (fun z => γ.eval e.symm (e z)) y :=
    (γ.smoothOn_chart e (e.mapsTo_imageOpen hy trivial)).continuousAt.comp (e.continuousAt hy)
  apply tendsto_nhds_unique_of_frequently_eq (c α) (c β)
  refine ((mem_closure_iff_frequently.mp (hd y)).and_eventually
    (e.open_source.eventually_mem hy)).mono ?_
  rintro _ ⟨⟨x,rfl⟩,hx⟩
  obtain ⟨g,hg,_,hr⟩ := (hf x).exists_inverse
  rw [← e.left_inv hx] at hg hr
  have ht := e.symm.smoothAt (e.map_source hx)
  have hp : SmoothAt (g ∘ e.symm) (e (f x)) := hg.smoothAt.comp ht
  have he : f ∘ g ∘ e.symm =ᶠ[𝓝 (e (f x))] e.symm := ht.continuousAt.tendsto.eventually hr
  rw [← α.eval_congr he, ← β.eval_congr he, ← eval_pullGlobal (hg := fun x => (hf x).regAt) hp, h,
    eval_pullGlobal hp]

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open AlgebraicGeometry CategoryTheory Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga

open Groups MixedTate.Elliptic MixedTate.Modular.Weight

variable {M n : ℕ} {T : KSModel M}

namespace Space

variable (S : Space T n)

instance : IsProper S.X.π := IsProjective.isProper _

instance : Smooth S.X.π := S.snc.smooth

def pair : SNC ℚ where
  bar := S.X
  Label := S.Label
  D := S.D
  snc := S.snc
  U := T.toModel.kuga n
  j := S.j
  range := S.range

theorem exists_space [Resolution] (T : KSModel M) (n : ℕ) :
    Nonempty (Space T n) := by
  obtain ⟨@⟨bar, Label, l, D, snc, proj, U, j, op, range⟩, h, dominant⟩ :=
    SnPair.compactify (T.toModel.kuga n)
  change U = _ at h
  change IsDominant j.hom at dominant
  subst U
  exact ⟨⟨bar, j, Label, D, snc, range⟩⟩

instance : TopologicalSpace.MetrizableSpace (S.X.pt Qc) :=
  Analytic.CManifold.metrizableSpace_of_lindelof _

include S in
lemma metrizable_open : TopologicalSpace.MetrizableSpace ((T.toModel.kuga n).pt Qc) :=
  (S.j.hom.isOpenEmbedding_an (s := Qc) S.j.over).isEmbedding.metrizableSpace

lemma chart_j (x) : ChartAt (S.j.pt (s := Qc)) x := by
  have : Nonempty ((T.toModel.kuga n).π.An Qc) := ⟨x⟩
  exact ⟨S.j.hom.anOpenChart S.j.over, trivial, rfl⟩

lemma dense_j : DenseRange (S.j.pt (s := Qc)) :=
  SFT.denseRange_an_of_snc S.snc S.j (fun x => (S.range x).mpr) Qc

lemma res_injective : Function.Injective S.res :=
  ChartAt.pull_injective_of_dense S.chart_j S.dense_j

open Analytic Analytic.Form KCover

namespace Represents

lemma zero : S.Represents 0 0 where
  closed := map_zero _
  deg := by simp
  formula := by simp

variable {S} {f g : UpperHalfPlane → ℂ} {α β : S.Forms}

lemma add (h : S.Represents f α) (h' : S.Represents g β) :
    S.Represents (f+g) (α+β) where
  closed := by rw [map_add, h.closed, h'.closed, zero_add]
  deg := h.deg.add h'.deg
  formula w := by simp [h.formula, h'.formula, mul_add, add_smul]

lemma smul (h : S.Represents f α) (c : ℂ) :
    S.Represents (c • f) (c • α) where
  closed := by rw [map_smul, h.closed, smul_zero]
  deg := h.deg.smul c
  formula w := by
    simp only [map_smul, h.formula, smul_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm c]

lemma unique (h : S.Represents f α) (h' : S.Represents f β) : α = β := by
  apply S.res_injective
  apply T.toModel.unifPull_injective
  exact inCoords_ext fun w => (h.formula w).trans (h'.formula w).symm

lemma ne (h : S.Represents f α) (hne : f ≠ 0) : α ≠ 0 := by
  rintro rfl
  apply hne
  funext z
  let w : KCover n := (z,0)
  have e := congrArg (Ext.eval (coordVec n)) (h.formula w)
  rw [← inCoords_vol w, map_smul, eval_inCoords_vol, smul_eq_mul] at e
  simpa [tatePeriod_ne_zero] using e.symm

end Represents

/-! ## Reading classes and uniqueness -/

open Betti

def readSmooth (X : SchFT ℚ) (i : ℤ) :
    (Cell.single X).HB Qc ℂ i →ₗ[ℂ] (smoothCochain ℂ (X.pt Qc)).H i :=
  (restrictSmooth ℂ _).HLinear (restrictSmooth_linear ℂ) i ∘ₗ
    (Cell.singleB Qc ℂ i _).toLinearMap

lemma readSmooth_injective (X : SchFT ℚ) [Smooth X.π]
    [TopologicalSpace.MetrizableSpace (X.pt Qc)] (i : ℤ) :
    Function.Injective (readSmooth X i) :=
  (qiso_restrictSmooth ℂ _ i).1.comp (Cell.singleB Qc ℂ i X).injective

variable {ι : Type} [Fintype ι] (r : S.Frames ι)

namespace IsClass

variable {S r} {f : UpperHalfPlane → ℂ} {v v' : ι → ℂ}

lemma integral {α} (h : S.IsClass r f v) (ha : S.Represents f α) :
    readSmooth S.X (middle n) (r.B v) = integralClass (middle n) α := by
  obtain ⟨β,hb,h⟩ := h
  rw [ha.unique hb]
  exact h

lemma unique [Cell.HBFinite] (h : S.IsClass r f v) (h' : S.IsClass r f v') : v = v' := by
  apply r.bijective_B.1
  apply readSmooth_injective
  obtain ⟨α,ha,_⟩ := id h
  rw [h.integral ha, h'.integral ha]

end IsClass

/-- Restrict to the open on cell cohomology. -/
def openB :=
  Cell.pullB Qc ℂ (middle n) (Cell.singleMap S.j) ∘ₗ r.B

def readOpen :=
  readSmooth (T.toModel.kuga n) (middle n) ∘ₗ S.openB r

lemma B_twist (σ : GalC) (v : ι → ℂ) :
    r.B (twist σ v) =
      S.cell.postS (SFT.anFunctor Qc) (middle n) σ.toRingHom.toAddMonoidHom (r.B v) := by
  rw [Cell.Frames.B_apply, Cell.Frames.B_apply, map_sum]
  congr 1
  funext i
  rw [Cell.postS_semilinear _ _ _ _ σ.toRingHom (map_mul σ)]
  simp only [Cell.Frames.bc, Cell.castB_apply, ← Cell.postS_comp_apply]
  rw [show σ.toRingHom.toAddMonoidHom.comp (algebraMap ℚ ℂ).toAddMonoidHom =
    (algebraMap ℚ ℂ).toAddMonoidHom by ext; simp]
  rfl

lemma openB_twist (σ : GalC) (v : ι → ℂ) :
    S.openB r (twist σ v) =
      (Cell.single _).postS (SFT.anFunctor Qc) (middle n) σ.toRingHom.toAddMonoidHom (S.openB r v) := by
  simp only [openB, LinearMap.comp_apply, B_twist]
  exact (Cell.postS_pullS ..).symm

lemma readSmooth_apply (X : SchFT ℚ) (i : ℤ) (x) :
    readSmooth X i x =
      (restrictSmooth ℂ _).H i (Cell.singleB Qc ℂ i X x) := rfl

lemma readOpen_twist (σ : GalC) (v : ι → ℂ) :
    S.readOpen r (twist σ v) =
      (Snap.postMap σ.toRingHom _).H (middle n) (S.readOpen r v) := by
  simp only [readOpen, LinearMap.comp_apply, openB_twist, readSmooth_apply]
  refine Eq.trans (congrArg ((restrictSmooth ℂ ((T.toModel.kuga n).pt Qc)).H (middle n))
    (Cell.singleS_postS (SFT.anFunctor Qc) ℂ σ.toRingHom.toAddMonoidHom (S.openB r v))) ?_
  exact Cx.square_H_apply (restrictSmooth_post σ.toRingHom.toAddMonoidHom) _

lemma readOpen_eq_iff (v w : ι → ℂ) :
    S.readOpen r v = S.readOpen r w ↔ S.openB r v = S.openB r w :=
  have := S.metrizable_open
  (readSmooth_injective _ _).eq_iff

lemma readOpen_eq (v : ι → ℂ) :
    S.readOpen r v =
      (smoothPull ℂ (S.j.an Qc) (S.j.hom.regAt_an S.j.over)).H (middle n)
        (readSmooth S.X (middle n) (r.B v)) := by
  simp only [readOpen, openB, LinearMap.comp_apply, readSmooth_apply]
  rw [Cell.singleB_pullB]
  exact Cx.square_H_apply (restrictSmooth_pull ℂ (S.j.an Qc) (S.j.hom.regAt_an S.j.over)) _

variable {S r} {v : ι → ℂ} {f : SF n M}

lemma Represents.res {α} (ha : S.Represents f α) :
    S.res α = tatePeriod ^ (n+1) • peak T.toModel f := by
  apply T.toModel.unifPull_injective
  apply inCoords_ext
  intro w
  rw [ha.formula, map_smul, map_smul, pull_peak, inCoords_topCover, inCoords_vol, smul_smul]

lemma IsClass.readOpen (h : S.IsClass r f v) :
    S.readOpen r ((tatePeriod ^ (n+1))⁻¹ • v) =
      integralClass (middle n) (peak T.toModel f) := by
  obtain ⟨α,ha,_⟩ := id h
  rw [map_smul, readOpen_eq, h.integral ha, smoothPull_integralClass _ _ _ ha.closed]
  change _ • integralClass (middle n) (S.res α) = _
  rw [ha.res, integralClass_smul _ (d_peak _ _), inv_smul_smul₀ (pow_ne_zero _ tatePeriod_ne_zero)]

/-- Transport after restriction follows by the primitive snapping argument. -/
lemma IsClass.open_transport {g h : SF n M} {v₁ v₂ : ι → ℂ}
    (hf : S.IsClass r f v) (hg : S.IsClass r g v₁) (hh : S.IsClass r h v₂)
    (σ : GalC) (he : Eichler.Transport (galCEqv σ) n (CongruenceSubgroup.Gamma1 M) f g h) :
    ∃ x y : ℂ, S.openB r (twist σ v) =
      S.openB r (x • v₁ + y • twist kappa v₂) := by
  let c := (tatePeriod ^ (n+1))⁻¹
  obtain ⟨x,y,hxy⟩ := he
  have e : S.openB r (twist σ (c • v)) =
      S.openB r (x • (c • v₁) + y • twist kappa (c • v₂)) := by
    rw [← readOpen_eq_iff, map_add, map_smul, map_smul _ y,
      readOpen_twist, readOpen_twist, hf.readOpen, hg.readOpen, hh.readOpen,
      integration_transport T.toModel σ.toRingHom f g h x y hxy,
      integralClass_bar _ (d_peak _ _)]
    rfl
  rw [twist_smul, twist_smul, twist_complex, twist_complex, map_smul,
    smul_smul, smul_smul] at e
  have hn : σ c ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero (pow_ne_zero _ tatePeriod_ne_zero))
  rw [← eq_inv_smul_iff₀ hn, ← map_smul, smul_add, smul_smul, smul_smul] at e
  exact ⟨_,_,e⟩

end Space

def atLevel (f : Newform n) (hf : f.level ∣ M) : SF n M :=
  MixedTate.Modular.raise hf f.form

/-- Analytic Eichler input (to be supplied by TransportAll). -/
def EichlerInput : Prop :=
  ∀ (σ : Gal(ℂ/ℚ)) {n : ℕ} (f : Newform n),
    Eichler.Transport σ n (CongruenceSubgroup.Gamma1 f.level) f (f.gal σ) (f.gal σ).bar

abbrev Rule := FrameRule ⊥ (RI ⊥)

namespace Space

variable (S : Space T n) {ι : Type} [DecidableEq ι] [Fintype ι] (r : S.Frames ι) (R : Rule)

/-- Hodge type (w,0). -/
def Tall (v : ι → ℂ) : Prop :=
  ∀ t : HT, ((R.obj r).T (.hod t)).val *ᵥ v = (t.1.val ^ (n+1)) • v

/-- Head-restriction conditions needed for transport. -/
structure Split : Prop where
  polar : ∃ i t, (R.obj r).Polarizable i t
  kernel : (R.obj r).IsSub (LinearMap.ker (S.openB r))
  kernel_tall (v) : S.Tall r R v → S.openB r v = 0 → v = 0

variable {S r R}

lemma Tall.image {v} (hv : S.Tall r R v) {p} (hp : (R.obj r).IsHom (R.obj r) p) :
    S.Tall r R (p *ᵥ v) := by
  intro t
  rw [mulVec_mulVec, ← hp.comm, ← mulVec_mulVec, hv, mulVec_smul]

lemma Tall.eq_of_tall {v v'} (hs : S.Split r R)
    (hv : S.Tall r R v) (hv' : S.Tall r R v') (e : S.openB r v = S.openB r v') :
    v = v' := by
  apply sub_eq_zero.mp
  apply hs.kernel_tall
  · intro t; rw [mulVec_sub, hv, hv', smul_sub]
  · rw [map_sub, e, sub_self]

lemma Split.lift_relation (hs : S.Split r R)
    {v v₁ v₂} (hv : S.Tall r R v) (h₁ : S.Tall r R v₁) (h₂ : S.Tall r R v₂)
    (σ : GalC) {x y : ℂ}
    (he : S.openB r (twist σ v) = S.openB r (x • v₁ + y • twist kappa v₂)) :
    twist σ v = x • v₁ + y • twist kappa v₂ := by
  obtain ⟨_,_,hp⟩ := hs.polar
  obtain ⟨p,hp,e,hk⟩ := hp.projector hs.kernel
  have vanish (w) (hw : S.Tall r R w) : p *ᵥ w = 0 :=
    hs.kernel_tall _ (hw.image hp) (LinearMap.mem_ker.mp (hk ▸ (show _ ∈ p.mulVecLin.range from ⟨w,rfl⟩)))
  have vt (w) (hw : S.Tall r R w) (τ : GalC) : p *ᵥ twist τ w = 0 := by
    rw [← hp.rat τ (.rat _), ← twist_matrix_mulVec, vanish w hw, twist_zero]
  rw [← sub_eq_zero]
  have aux : _ ∈ LinearMap.ker (S.openB r) := LinearMap.mem_ker.mpr
    ((map_sub _ _ _).trans (sub_eq_zero.mpr he))

  have fixed (w) (h : w ∈ LinearMap.ker (S.openB r)) : p *ᵥ w = w := by
    rw [← hk] at h
    obtain ⟨z,rfl⟩ := h
    rw [mulVecLin_apply, mulVec_mulVec, e]
  rw [← fixed _ aux, mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul, vt _ hv, vanish _ h₁,
    vt _ h₂, smul_zero, smul_zero, zero_add, sub_self]

variable (S r R)

/-- Real conjugation properties needed. -/
structure Reality : Prop where
  rat : IsRationalPoint ℚ ((R.obj r).jump kappa)
  anti (v) : S.Tall r R v → ∀ t : HT,
    ((R.obj r).T (.hod t)).val *ᵥ twist kappa v =
      (t.2.val ^ (n+1)) • twist kappa v

/-- Classes from forms satisfying initial properties. -/
structure Collection (v : Newform n → ι → ℂ) : Prop where
  tall (f : Newform n) : f.level ∣ M → S.Tall r R (v f)
  represents (f : Newform n) : f.level ∣ M → S.IsClass r f (v f)
  ne_zero (f : Newform n) : f.level ∣ M → v f ≠ 0
  jump (f : Newform n) : f.level ∣ M → ∀ σ : GalC,
    ((R.obj r).jump σ).val *ᵥ twist σ (v f) = v (f.gal (galCEqv σ))

variable {S r R} {v : Newform n → ι → ℂ}
  (hr : S.Reality r R) (hc : S.Collection r R v)

include hr hc in
lemma jump_kappa (f : Newform n) (hf : f.level ∣ M) :
    ((R.obj r).jump kappa).val *ᵥ v f = twist kappa (v f.bar) := by
  have h : twist kappa (twist kappa (v f)) = v f :=
    funext fun i => starRingEnd_self_apply _
  have e := congrArg (twist kappa) (hc.jump f hf kappa)
  rw [twist_matrix_mulVec, hr.rat.gl_val kappa (.rat _), h] at e
  exact e

omit [DecidableEq ι] in
lemma pre_transport
    (f g h : UpperHalfPlane → ℂ) (f' g' h' : SF n M)
    (ef : ⇑f' = f) (eg : ⇑g' = g) (eh : ⇑h' = h)
    {a b c : ι → ℂ} (hf : S.IsClass r f a) (hg : S.IsClass r g b) (hh : S.IsClass r h c)
    (σ : GalC) (he : Eichler.Transport (galCEqv σ) n (CongruenceSubgroup.Gamma1 M) f g h) :
    ∃ x y : ℂ, S.openB r (twist σ a) = S.openB r (x • b + y • twist kappa c) := by
  subst f g h
  exact IsClass.open_transport hf hg hh σ he

lemma coe_atLevel (f : Newform n) (hf : f.level ∣ M) : ⇑(atLevel f hf) = (f : UpperHalfPlane → ℂ) :=
  MixedTate.Modular.coe_raise _ _

variable [Theory]

include hr hc in
lemma betti_of_split (hs : S.Split r R) (HE : EichlerInput)
    (f : Newform n) (hf : f.level ∣ M) (σ : GalC) :
    twist σ (v f) ∈ planeOf (R.obj r).P (v (f.gal (galCEqv σ))) := by
  let g := f.gal (galCEqv σ)
  have hg : g.level ∣ M := by unfold g; rwa [Theory.gal_level]
  have hh : g.bar.level ∣ M := by rwa [g.bar_level]
  have he : Eichler.Transport (galCEqv σ) n (CongruenceSubgroup.Gamma1 M) f g g.bar := by
    obtain ⟨x,y,h⟩ := HE (galCEqv σ) f
    exact ⟨x,y,fun γ hγ => h γ (MixedTate.Modular.gamma1_le hf hγ)⟩
  obtain ⟨x,y,e⟩ := pre_transport f g g.bar _ _ _ (coe_atLevel f hf) (coe_atLevel g hg) (coe_atLevel _ hh)
    (hc.represents f hf) (hc.represents g hg) (hc.represents _ hh) σ he
  rw [hs.lift_relation (hc.tall _ hf) (hc.tall _ hg) (hc.tall _ hh) σ e,
    ← jump_kappa hr hc g hg]
  exact Submodule.mem_span_pair.mpr ⟨x,y,rfl⟩

include hr hc in
theorem packet_of_split (hs : S.Split r R) (HE : EichlerInput) :
    ∃ A : Packet (R.obj r) n M, A.hol = v :=
  ⟨{ hol := v
     rat := hr.rat
     ne_zero := hc.ne_zero
     hod := hc.tall
     hod' := by
       intro f hf t
       rw [jump_kappa hr hc f hf]
       exact hr.anti _ (hc.tall _ (by rwa [f.bar_level])) t
     jump := hc.jump
     betti := betti_of_split hr hc hs HE }, rfl⟩

end Space

/-! ## Final passage from packets -/

/-- Bundle the needed compatibility with KS classes and the arithmetic properties. -/
structure Space.Realized (S : Space T n) {ι : Type} [DecidableEq ι] [Fintype ι]
    (r : S.Frames ι) (geo : GeoPred) (R : Rule) (A : Packet (R.obj r) n M) : Prop where
  geo_mem : geo ⊥ (R.obj r)
  matches_class (f : Newform n) : f.level ∣ M → S.IsClass r f (A.hol f)
  full : A.Full
  etale : A.EtaleTraces

/-- Criterion sufficient for KS. -/
def Realizations (geo : GeoPred) (R : Rule) : Prop :=
  ∀ {M n} {T : KSModel M} (S : Space T n) {ι : Type} [DecidableEq ι] [Fintype ι]
    (r : S.Frames ι), ∃ A, S.Realized r geo R A

variable {geo : GeoPred} {R : Rule}

namespace Space.Realized

variable [Cell.HBFinite]
  {S : Space T n} {ι : Type} [DecidableEq ι] [Fintype ι]
  {r : S.Frames ι} {A : Packet (R.obj r) n M}
  (h : S.Realized r geo R A)
  {f : Newform n} (hf : f.level ∣ M)
include h hf

lemma period_iff (p) :
    S.IsPeriod r f p ↔ A.Period f p := by
  rw [IsPeriod, ← R.obj_P r]
  have c := h.matches_class f hf
  exact ⟨fun ⟨v,hv,hp⟩ =>
    (show PeriodFor (R.obj r).P (planeOf (R.obj r).P (A.hol f)) p from c.unique hv ▸ hp),
    fun hp => ⟨_, c, hp⟩⟩

lemma expression {p} (hp : S.IsPeriod r f p) : PacketExpression geo f p :=
  ⟨M, ⟨ι⟩, R.obj r, A, h.geo_mem, hf, h.full, h.etale, (h.period_iff hf p).mp hp⟩

lemma realizes {v} (hv : S.IsClass r f v) : S.Realizes geo R f r v := by
  rw [hv.unique (h.matches_class f hf)]
  refine ⟨h.geo_mem, ?_, A.hod f hf, ?_, ?_⟩ <;> rw [← R.obj_P r]
  · exact fun _ hg => h.full.stable f hf hg
  · exact A.hod' f hf
  · filter_upwards [h.etale f hf] with p hp
    intro ℓ hl i σ hσ b hb
    have eq := hb.comm (h.full.stable f hf ((R.obj r).rho_mem_group ℓ σ))
    exact ⟨_, eq, hp ℓ hl i σ hσ b hb _ eq⟩

lemma exists_period : ∃ p, S.IsPeriod r f p := by
  obtain ⟨p,hp⟩ := h.full.exists_period f hf
  exact ⟨p,(h.period_iff hf p).mpr hp⟩

lemma valid (b : GroupBridge) : S.Valid geo R f r where
  unique_class := ⟨_, h.matches_class f hf, fun _ hv => hv.unique (h.matches_class f hf)⟩
  realizes _ := h.realizes hf
  exists_period := h.exists_period hf
  indexed _ hp := b.indexed (h.expression hf hp)

end Space.Realized

lemma exists_level (f : Newform n) : ∃ M, 5 ≤ M ∧ f.level ∣ M :=
  ⟨f.level * 5, by have := f.positive; omega, dvd_mul_right _ _⟩

lemma Space.exists_frames [Cell.Frames.Existence] (S : Space T n) :
    ∃ ι : FI, Nonempty (S.Frames ι) := by
  obtain ⟨m,h⟩ := S.cell.exists_frames (algebraMap ℚ ℂ) (middle n)
  exact ⟨⟨Fin m⟩,h⟩

namespace Realizations

variable [Cell.HBFinite] [Cell.Frames.Existence] [Resolution] [KSModels]

theorem ks (h : Realizations geo R) (b : GroupBridge) : KS geo R where
  level := exists_level
  model := KSModels.exists_ks _
  space := Space.exists_space
  frames := Space.exists_frames
  valid S _ hf _ _ _ r := by
    obtain ⟨_, hr⟩ := h S r
    exact hr.valid hf b

theorem packets (h : Realizations geo R) : Packets geo := by
  intro n f
  obtain ⟨M,hM,hf⟩ := exists_level f
  obtain ⟨T⟩ := KSModels.exists_ks M hM
  obtain ⟨S⟩ := Space.exists_space T n
  obtain ⟨_,⟨r⟩⟩ := S.exists_frames
  obtain ⟨_,hr⟩ := h S r
  obtain ⟨p,hp⟩ := hr.exists_period hf
  exact ⟨p,hr.expression hf hp⟩

end Realizations

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga
