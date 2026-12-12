module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.FArithmetic
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.FPolar
public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSNode
import OAI.NumberTheory.Transcendence.MumfordTate.H.CICoordinates
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSLineTest
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchPol
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCharts

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open AlgebraicGeometry Cell Curves Betti CategoryTheory Module Matrix Groups

local notation "Ipt" => Sp.pt (RingHom.id ℂ)

variable {r : ℕ}

open H H.VHS H.IVHS Filter Topology

namespace Chart

variable (c : Chart r) (x : c.U) (dir : Fin r → ℂ)

def line : Param := ⟨c.onLine x dir c.poly, (c.mem_line x dir 0).mp (by simp)⟩

def lineMap : c.R →+* (c.line x dir).R :=
  IsLocalization.Away.lift c.poly (g :=
    (algebraMap (Polynomial ℂ) _).comp (c.onLine x dir))
    (IsLocalization.Away.algebraMap_isUnit (c.line x dir).D)

lemma lineMap_ev (z) (hz : (c.line x dir).Good z) :
    ((c.line x dir).ev z hz).comp (c.lineMap x dir) =
      c.ev ⟨x.val + z • dir, (c.mem_line x dir z).mpr hz⟩ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers c.poly)
  apply RingHom.ext
  intro a
  erw [RingHom.comp_apply, RingHom.comp_apply, lineMap,
      IsLocalization.Away.lift_eq, RingHom.comp_apply, Param.ev_poly,
      RingHom.comp_apply, ev_poly, eval_onLine]

end Chart

namespace Study

variable {c : Chart r}

structure Region (c : Chart r) where
  W : Set (Fin r → ℂ)
  sub : W ⊆ c.U
  compact : IsCompact W
  convex : Convex ℝ W

def Region.f (R : Region c) : C(R.W,c.U) :=
  ⟨fun x => ⟨x.val, R.sub x.property⟩, continuous_subtype_val.subtype_mk _⟩

instance (R : Region c) : CompactSpace R.W := isCompact_iff_compactSpace.mp R.compact

variable {S : Study c} {n : Type} [Fintype n] {i : ℤ} [StiffGeometry] [ArchTheory]

namespace Mark

variable (M : S.Mark i n)

lemma trip_frame {x y} (p : πpath c.a x) (q : πpath x y) (v) :
    S.trip ℂ i q ((M.frame p).B v) = (M.frame (p.trans q)).B v := by
  simp only [Frames.B_apply, map_sum, map_smul, Frames.bc,
    frame, Frames.ofB_b, basis_apply, trip_trans, cast_trip]

/-- Record the center branch. -/
structure Focus (c : Chart r) extends Region c where
  x : c.U
  mem : W ∈ 𝓝 x.val
  p : πpath c.a x

variable (R : Focus c)

def sheet :
    (n → ℂ) →ₗ[ℂ] S.total.probeB (c.base.comp R.f) ℂ i :=
  let e := LinearEquiv.ofBijective _
    (S.bijective_sample ℂ i R.f ⟨_,mem_of_mem_nhds R.mem⟩
      (Collapses.convex R.convex _) (x := R.x) rfl)
  e.symm.toLinearMap ∘ₗ (M.frame R.p).B

variable {y : c.U} (hy : y.val ∈ R.W)

def localSheet (hy : y.val ∈ R.W) :=
  S.sample ℂ i R.f ⟨_,hy⟩ (x := y) rfl ∘ₗ M.sheet R

lemma localSheet_x (hx : R.x.val ∈ R.W) (v) :
    M.localSheet R hx v = (M.frame R.p).B v := by
  unfold localSheet sheet
  exact (LinearEquiv.ofBijective _ (S.bijective_sample ℂ i R.f ⟨_,hx⟩
      (Collapses.convex R.convex _) (x := R.x) rfl)).apply_symm_apply ((M.frame R.p).B v)

lemma localSheet_path (q : Path R.x y) (hq : ∀ t, (q t).val ∈ R.W) :
    M.localSheet R hy = (M.frame (R.p.trans (.mk q))).B := by
  ext v : 1
  have hx := mem_of_mem_nhds R.mem
  rw [← trip_frame, ← localSheet_x _ _ hx]
  exact (S.sample_trip ℂ i R.f (t := ⟨_,hx⟩) (t' := ⟨_,hy⟩) (x := R.x) (y := y)
    ⟨_, (continuous_subtype_val.comp q.continuous).subtype_mk hq⟩
    (Subtype.ext (congrArg (Subtype.val (p := c.U)) q.source))
    (Subtype.ext (congrArg (Subtype.val (p := c.U)) q.target)) rfl rfl q (fun _ => rfl) (M.sheet R v)).symm

open scoped Classical in
def flag (z : Fin r → ℂ) : Fil (n → ℂ) :=
  if h : z ∈ R.W then
    let y := R.f ⟨z,h⟩
    fun j => ((S.fiber y).F (.id ℂ) i j).comap (M.localSheet R (y := y) h)
  else fun _ => ⊥

lemma flag_eq (j) :
    M.flag R y.val j = ((S.fiber y).F (.id ℂ) i j).comap (M.localSheet R hy) := by
  rw [flag, dite_eq_left hy]
  rfl

variable [DecidableEq n]

omit [StiffGeometry] [ArchTheory] in
include hy in
lemma path_exists : ∃ q : Path R.x y, ∀ t, (q t).val ∈ R.W := by
  have hx := mem_of_mem_nhds R.mem
  obtain ⟨q⟩ := ((R.convex.isPathConnected ⟨_,hx⟩).joinedIn _ hx _ hy).joined_subtype
  exact ⟨q.map R.f.continuous, fun t => (q t).property⟩

lemma flag_path (q : Path R.x y) (hq : ∀ t, (q t).val ∈ R.W) :
    (M.sys (R.p.trans (.mk q))).F id = M.flag R y.val := by
  have hy : y.val ∈ R.W := by simpa using hq 1
  funext j
  rw [sys_F, M.flag_eq R hy, M.localSheet_path R hy q hq]
  rfl

omit [DecidableEq n] in
lemma localSheet_bijective : Function.Bijective (M.localSheet R hy) := by
  obtain ⟨q,hq⟩ := path_exists R hy
  rw [M.localSheet_path R hy q hq]
  exact Frames.bijective_B _

/-! ## Restriction of the branch to lines -/

section

omit [DecidableEq n]

structure SliceOver (S : Study c) (R : Focus c) where
  P : Param
  U : Set ℂ
  mem : U ∈ 𝓝 (0 : ℂ)
  good : ∀ z ∈ U, P.Good z
  Z : SchFT P.R
  u : Sp P.R ⟶ Sp c.R
  g : SFT.Cart u Z S.X
  inc : C(U, R.W)
  eqn (z : ℂ) (hz : z ∈ U) :
    Sp.map (P.ev z (good z hz)) ≫ u =
      Sp.map (c.ev (R.f (inc ⟨z,hz⟩)))

namespace SliceOver
variable {R} (T : SliceOver S R)

omit [StiffGeometry] [ArchTheory] in
lemma inc_pt (z : T.U) :
    T.u.pt (T.P.probe T.U T.good z) =
      ((c.base.comp R.f).comp T.inc) z :=
  Scheme.pt.ext (T.eqn z z.property)

def marking : (n → ℂ) →ₗ[ℂ] (single T.Z).probeB (T.P.probe T.U T.good) ℂ i :=
  (Along.singleCart T.g).probePull ℂ i T.inc_pt ∘ₗ
    S.total.resB ℂ i _ (c.base.comp R.f) T.inc (fun _ => rfl) ∘ₗ M.sheet R

variable {z : ℂ} (hz : z ∈ T.U)

abbrev pt := R.f (T.inc ⟨z,hz⟩)

abbrev cart := (S.cart (T.pt hz)).factor T.g _ (T.eqn z hz)

omit [StiffGeometry] [ArchTheory] in
lemma comp :
    (Along.singleCart (T.cart hz)).comp' (Along.singleCart T.g) _ (T.eqn z hz) =
      S.localize (T.pt hz) := by
  simp [localize, cart, Along.singleCart, Along.single_comp']

omit [StiffGeometry] [ArchTheory] in
lemma mem_pt : (T.pt hz).val ∈ R.W := (T.inc ⟨z,hz⟩).property

set_option maxHeartbeats 1200000 in
lemma eval (v) :
    evalFiber T.good hz (T.cart hz) (T.marking M v) = M.localSheet R (T.mem_pt hz) v := by
  erw [evalFiber_apply, marking, LinearMap.comp_apply, LinearMap.comp_apply,
    Along.evB_probePull _ _ _ T.inc_pt ⟨z,hz⟩ (T.P.probe_apply ..) rfl (T.inc_pt ⟨z,hz⟩),
    evB_resB, ← Along.pullB_comp' _ _ _ _ _ (T.eqn z hz), T.comp hz]; rfl

lemma marked : Marked (fun Y i => (Cell.single Y).F (.id ℂ) i) T.good (T.marking M)
    (M.flag R (T.pt hz).val) hz (T.cart hz) where
  bijective := by
    rw [show evalFiber T.good hz (T.cart hz) ∘ₗ T.marking M = _ from
        LinearMap.ext (T.eval M hz)]
    exact M.localSheet_bijective R _
  flag j v := by rw [eval, M.flag_eq R (T.mem_pt hz)]; rfl

lemma horiz (L : IVHS.LineTheorem.{0}) (f : ℂ → Fin r → ℂ)
    (eqn : ∀ z (hz : z ∈ T.U), f z = (T.pt hz).val) :
    Horizontal (fun z => M.flag R (f z)) 0 := by
  have hw := S.good.cart T.g
  exact (LineVariation.test L hw.smooth hw.projective T.mem T.good (T.marking M)
    (fun z => M.flag R (f z)) (T.cart (mem_of_mem_nhds T.mem))
    (by rw [eqn 0 (mem_of_mem_nhds T.mem)]; exact T.marked ..)
    (Eventually.of_forall (fun z hz => ⟨_,_, by rw [eqn z hz]; exact T.marked ..⟩))).1

end SliceOver

lemma line (L : IVHS.LineTheorem.{0}) {z : Fin r → ℂ} (nb : R.W ∈ 𝓝 z) (dir : Fin r → ℂ) :
    Horizontal (fun t : ℂ => M.flag R (z + t • dir)) 0 := by
  let y : c.U := ⟨z,R.sub (mem_of_mem_nhds nb)⟩
  let f (t : ℂ) := z + t • dir
  have ct : Continuous f := by unfold f; fun_prop
  let U := f ⁻¹' R.W
  have good (t) (ht : t ∈ U) : (c.line y dir).Good t := (c.mem_line y dir t).mp (R.sub ht)
  let T : SliceOver S R := {
    P := c.line y dir
    U := U
    mem := ct.continuousAt (by simpa [f])
    good := good
    u := Sp.map (c.lineMap y dir)
    Z := _
    g := S.X.cart _
    inc := ⟨fun t => ⟨f t.val,t.property⟩, (ct.comp continuous_subtype_val).subtype_mk _⟩
    eqn t h := (Sp.map_comp _ _).symm.trans (congrArg Sp.map (c.lineMap_ev y dir t _))
  }
  exact T.horiz M L f (fun _ _ => rfl)

end

/-! ## Horizontality -/

variable {B : Matrix n n ℂ} (h : M.Polar B) [Geo.Mixed]

include h

lemma positive (p : πpath c.a y) : CI.Hodge (M.sys p) id i B where
  weight := h.wt p
  top := (M.frame p).arch_F_top ⊤ le_rfl
  bot := by
    rw [sys_F, Frames.F, F_eq_bot_of_lt, Submodule.comap_bot,
        LinearMap.ker_eq_bot.mpr (M.frame p).bijective_B.injective]
    exact fun _ => show i-0 < i+1 by omega
  definite := (h.polarization p).posDef

lemma joint (L : IVHS.LineTheorem.{0}) : Horizontal (M.flag R) R.x.val := by
  have pos := M.positive h R.p
  by_cases hi : 0 ≤ i
  · have r := pos.regular hi
    have he : ∀ᶠ z in 𝓝 R.x.val, LineTest r.model (M.flag R) z := by
      filter_upwards [eventually_eventually_nhds.mpr R.mem] with z nb
      refine ⟨?_,M.line R L nb⟩
      let y : c.U := ⟨z,R.sub (mem_of_mem_nhds nb)⟩
      obtain ⟨q,hq⟩ := path_exists R (y := y) (mem_of_mem_nhds nb)
      change r.model.Positive (M.flag R y.val)
      rw [← M.flag_path R q hq]
      exact (M.positive h _).flag r
    obtain ⟨F,hF,-⟩ := LineTest.flagify (W := ⊤) he (fun _ _ => trivial)
    exact hF.self_of_nhds.2.congr (hF.mono fun _ hz => hz.1.symm)
  · have ht : (⊤ : Submodule ℂ (n → ℂ)) ≤ ⊥ := by
      rw [← pos.top, ← pos.bot]
      exact (M.sys R.p).anti_F id (by omega)
    exact {
      rank j := Eventually.of_forall fun z => by
        rw [show M.flag R z j = M.flag R R.x.val j from le_antisymm
          (le_top.trans (ht.trans bot_le)) (le_top.trans (ht.trans bot_le))]
      lift _ v _ := ⟨fun _ => 0, ⟨analyticAt_const, Eventually.of_forall fun _ => zero_mem _⟩,
        ((Submodule.mem_bot _).mp (ht (x := v) trivial)).symm,
        fun _ => by simp⟩
    }

lemma varies (L : IVHS.LineTheorem.{0}) : M.Varies := by
  intro x p
  obtain ⟨r',hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.openU.mem_nhds x.property)
  let R : Focus c := {
    W := Metric.closedBall x.val r'
    sub := sub
    compact := isCompact_closedBall ..
    convex := convex_closedBall ..
    x := x
    mem := Metric.closedBall_mem_nhds _ hr
    p := p
  }
  exact ⟨M.flag R, Subtype.val ⁻¹' R.W, continuous_subtype_val.continuousAt R.mem,
    M.joint R h L, fun _ q hq => M.flag_path R q fun t => hq ⟨t,rfl⟩⟩

end Mark
end Study

/-! ## Specialization profiles -/

public theorem Profiles.assemblyStep [ArtinKit] [EtCellPBC.{0}] [StiffGeometry]
    [SmoothGeneric] [ArchTateTheory] [HodgePolar] [Geo.Mixed] (L : H.IVHS.LineTheorem.{0}) :
    Profiles where
  scene c := ⟨c.scene, ⟨c.scene_goodGroup, fun {X} h i => by
    let S : Study c := ⟨X,h,fun x => X.baseChange _,fun x => X.cart (Sp.map (c.ev x))⟩
    obtain ⟨n,⟨M⟩⟩ := S.exists_mark i
    obtain ⟨B,hB⟩ := M.polar
    obtain ⟨E⟩ := M.et
    exact ⟨Fin n, inferInstance, inferInstance, E.pan, E.models hB (M.varies hB L)⟩⟩⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
