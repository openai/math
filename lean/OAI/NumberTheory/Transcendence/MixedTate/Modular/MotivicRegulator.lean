module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.WireObstruction
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.OpenQuotient
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Edge
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ExtensionsProof

/-! # The motivic regulator over ℚ

Given a modular quotient lifted to arithmetic systems, construct
an arithmetic Nori extension giving the exact regulator formula.

Path aspect: prove that gauges acting trivially on modular homology,
Tate and the Segre tests, act trivially here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Zeta

open MixedTate.Modular Cell Elliptic Kernel Groups Matrix
open RSys.RegEdge

variable [ZetaDeck] {O : Orbit} {p : Params O} {X : CycleModel p.M} {m : ℕ}

abbrev frm (A : CellQ) (i : ℤ) := A.frames sQ i

variable (X) in
abbrev curveFrame := frm (S X.Y) 1

variable (X) in
abbrev source (m : ℕ) := twistA (curveFrame X) (m+2)

variable (p X m) in
structure Kit where
  quotient : OpenQuotient p m X.toCurveModel (curveFrame X)
  V : AQ O.Ax
  one : ArOne V
  sys : arH V = quotient.V
  hom : (source X m).IsHom V quotient.pi
  cable : Cable X.toModel
  z : FreeAbelianGroup ℤ
  weight_ne : weight m z ≠ 0
  low : Low X.toModel m p.D z

namespace Kit

variable (k : Kit p X m)

local notation "X'" => X.toModel
local notation "a" => frm (S (X.kuga m)) (pen m)
local notation "b" => frm (crown p X' m k.z) (top m)
local notation "c" => frm (S (square X' m)) (top m)

lemma negative : (twistA a (top m)).F hg 0 = ⊥ := by
  rw [F_twistA, Frames.F, F_eq_bot_of_lt, Submodule.comap_bot]
  · exact LinearMap.ker_eq_bot.mpr (a).bijective_B.injective
  · intro _
    change pen m - 0 < top m
    have := pen_succ m
    omega

variable [KunB] [DAgm.BettiDescent]

def sink := k.quotient.pi * matB a (curveFrame X) (k.cable.tr m)

lemma sink_vB (x) :
    k.sink *ᵥ vB a x = k.quotient.proj (k.cable.tr m x) := by
  rw [sink, ← mulVec_mulVec, matB_vB, ← k.quotient.proj_B, B_vB]

variable [Bottom] [Reflection]

def reg : RSys.RegEdge (twistA a (top m)) (twistA b (top m)) (twistA c (top m)) k.V hg where
  f := matB a b (edge p X' m k.z)
  g := matB b c (tip p X' m k.z)
  h := k.sink
  top := vB c (crestH p X' m)
  hom_f := (Before.deltaMap ..).mat a b
  hom_g := (Before.pull ..).mat b c
  hom_h := k.hom.comp ((k.cable.tr_before m).mat a _)
  exactness v := by
    obtain ⟨x,rfl⟩ := (vB b).surjective v
    rw [matB_vB, EmbeddingLike.map_eq_zero_iff, exact_edge_tip, Set.mem_range,
      Set.mem_range, (vB a).surjective.exists]
    simp_rw [matB_vB, EmbeddingLike.apply_eq_iff_eq]
  surj v := by
    obtain ⟨x,rfl⟩ := k.quotient.proj_surj v
    obtain ⟨y,rfl⟩ := k.cable.tower.surjective m x
    exact ⟨_, k.sink_vB y⟩
  kills_ker v hv := by
    obtain ⟨x,rfl⟩ := (vB a).surjective v
    rw [matB_vB, EmbeddingLike.map_eq_zero_iff] at hv
    rw [sink_vB]
    exact project_trace_kill _ _ _ _ _ _ k.cable.gen k.low k.quotient.diamond x hv
  rat_top := (invariant_crest ..).rat.coord c
  fixed := (invariant_crest ..).coord_fixed c
  liftable := by
    obtain ⟨x,hx⟩ := crestHin p X' m k.z
    exact ⟨vB b x, by rw [matB_vB,hx]⟩
  exhaust_A := exhausts_ar (ar_twistA ..)
  exhaust_B := exhausts_ar (ar_twistA ..)
  negative_A := negative
  defined_B := defined_ar (ar_twistA ..) 0
  real_B := real_ar (ar_twistA ..)

def raised := (b).B k.reg.flift

lemma raised_tip : tip p X' m k.z k.raised = crestH p X' m := by
  apply (vB c).injective
  rw [← matB_vB b c, raised, vB_B]
  exact k.reg.g_flift

lemma raised_integral : ConeIntegral k.raised (p.crest X' m) := by
  have : AlgebraicGeometry.IsQuasiProjective (square X' m).π := qpProd
  refine (shows_crest ..).cone ?_ k.raised_tip
  have h := k.reg.flift_mem
  rwa [F_twistA, Frames.mem_F] at h

lemma real_u : O.c.val *ᵥ k.reg.u = twist ccGal k.reg.u := by
  have eq : k.V.jump ccGal = O.c := by
    change (arH k.V).jump ccGal = _
    rw [k.sys]
    exact k.quotient.W'.jump_conj
  have he := k.reg.real_u
  rw [eq] at he
  nth_rw 1 [he]
  ext (_|_) <;> simp [Orbit.c_mulVec_inl, Orbit.c_mulVec_inr]

lemma style_reg :
    k.reg.u - O.c.val *ᵥ k.reg.u =
      k.quotient.proj (k.cable.tr m (style p X' m k.z)) := by
  rw [k.real_u, ← k.sink_vB]
  symm
  refine k.reg.regulator ?_
  change matB a b _ *ᵥ _ = _
  rw [matB_vB, ← regulator_diff _ _ _ _ k.raised_integral, map_sub, vB_bar, raised, vB_B]
  rfl

lemma calibration :
    ∃ W : PureWitness O m (arH k.V), W.PointModel ∧
      ∃ x, W.MinusGenerator x ∧ W.ExactFormula x k.reg.u := by
  obtain ⟨r,hr,h⟩ := project_style p X' m k.z k.cable.tower k.quotient.proj k.weight_ne
  obtain ⟨x,hx,g⟩ := k.quotient.hit r hr
  rw [k.sys]
  refine ⟨_, k.quotient.point, x, hx, g (p.β X' m)
    (p.βDeg _ _) (p.d_β _ _) (p.isBeta _ _) _ ?_⟩
  rw [Params.normTwo, Params.normOne, sq, ← mul_inv] at h
  exact (style_reg k).trans h

lemma ar_reg : ar k.reg.extension :=
  .subquotient (.sum (ar_twistA ..) .unit) k.reg.subquotient

lemma quiet_reg [DAK.TwistCancel] {g} (h : Light X' m g) (hg : g.chi = 1) (hv : k.V.T g = 1) :
    k.reg.extension.T g = 1 := by
  obtain ⟨x,y,hx,hy,hz⟩ := wire_obstruction p X m k.z k.cable h hg
  refine k.reg.extension_trivial (x := vB b x) (δ := vB a y) hv ?_ ?_ ?_
  · change matB b c _ *ᵥ _ = _
    rw [matB_vB,hx]; rfl
  · change matB a b _ *ᵥ _ = _
    rw [matB_vB,hy,map_sub,vB_tac]
  · change k.sink *ᵥ _ = _
    rw [sink_vB,hz,map_zero]

/-- The example, given path generation. -/
lemma example_of_path (path : RegPathTest.Generate (ASys.geom k.reg.extension)) :
    ∃ H : HomologyData O m, (∃ W : PureWitness O m (arH H.V), W.MuModel) ∧
      ∃ x, H.W.MinusGenerator x ∧ Nonempty (Example H x) := by
  obtain ⟨W,hW,x,hx,h⟩ := k.calibration
  refine ⟨⟨k.V,k.one.ar,k.one.one,W,hW⟩, ?_, x,hx,
    ⟨k.reg.u, k.reg.t, k.reg.offset_hod, k.real_u, h, k.ar_reg, path⟩⟩
  change ∃ W : PureWitness O m (arH k.V), W.MuModel
  rw [k.sys]
  exact ⟨_, k.quotient.mu⟩

end Kit
end OAI.NumberTheory.Transcendence.MixedTate.Zeta
