module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Actual
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Source
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysReduction
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PairGenProof
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysMatch
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysDeRham
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Adequacy
import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Closed
import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient

/-! # Proof of applicability -/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate
open Cell Groups Deep Arith.Local

variable [SysTheory] (pp : PP) [pp.Spec]
  {K : IntermediateField ℚ ℂ} [NumberField K] {n : Type} [DecidableEq n] [Fintype n]

theorem actualCell {k : Type} [Field k] {s : k →+* ℂ} (hs : LandsIn s K)
    {X : Cell (SchFT k)} {i : ℤ} (r : X.Frames s i n) :
    ActualCell pp hs r where
  geometric := r.sys_geometric pp (nf_le_qbar K) hs
  comparison := ⟨r.formsBasis_bc, r.formsBasis_dc, r.expresses_period_inv⟩
  weight w := by rw [r.sys_W]; exact (r.vecSpan_WQ w).symm
  filtration a := ⟨congrFun (r.sys_F pp K) a, r.sys_FdR pp K a⟩
  action p σ := by
    intro h b
    refine ⟨r.b.formsBasis.map_bc (X.isBC_geomEtLift ..),
      fun a => (mem_GK _).mp σ.2 _ (hs.mem a), ?_⟩
    rw [Frames.sys_rhoAdic]
    exact X.expresses_etTrans ..
  padic p ι := by
    intro h Y f Z g d b
    refine ⟨?_,?_,?_⟩
    · exact (r.d.formsBasis.map_bc (X.isBC_bcD (algebraMap qbar ℂ) _ _)).map_bc
        (Y.isBC_bcD (pEmbedAlg p ι) _ _)
    · exact (r.b.formsBasis.map_bc (X.isBC_geomEtLift ..)).map_bc
        ((IsBC.iff_bijective_id _).mpr
          ((Y.isCart_bc _).bijective_pullET_of_arch (Sp.pt (pEmbedAlg p ι)) p i))
    · rw [Frames.sys_ppD]
      exact (r.expresses_pPeriod_comp pp f g h.comp_lift (RingHom.ext (pEmbedAlg_ι p ι))).inv
  conjugate σ {L} _ {t} ht r' h hd := by
    refine ⟨Frames.sys_conjugate pp r r' (nf_le_qbar K) (nf_le_qbar L) hs ht h hd, ?_⟩
    intro p g g' b b'
    have e : ∀ a, galCRes σ (g.lift a) = g'.lift a := fun a => Subtype.ext
      ((galCRes_coe ..).trans (DFunLike.congr_fun h a))
    exact ⟨e, X.expresses_etTrans ..⟩

-- As in PairGenProof, but producing a single witness pair.
private lemma single_to_pair {A : SchFT K} {i : ℤ}
    (r : (single A).Frames (algebraMap K ℂ) i n) :
    ∃ (m : FI) (Y : Sys K m),
      (sysRule pp K).PairGen Y ∧ (r.sys pp K).Subquotient Y := by
  let B : SchFT K := ⟨_, Limits.initial.to (Sp _)⟩
  let f : B ⟶ A := ⟨Limits.initial.to A.X, Limits.initial.hom_ext _ _⟩
  have h : IsEmpty B.X := by dsimp [B]; infer_instance
  have : IsEmpty (B.pt (Sp.pt (algebraMap K ℂ))) := ⟨fun x => h.false (x.val.hom default)⟩
  have : Subsingleton ((single B).HB (Sp.pt (algebraMap K ℂ)) ℚ i) :=
    (singleB _ ℚ i B).injective.subsingleton
  obtain ⟨m,⟨s⟩⟩ := (pair f).exists_frames (algebraMap K ℂ) i
  refine ⟨.of (Fin m), _, ⟨A,B,f,i,s,inferInstance,rfl⟩,
    .of_epi ((sysRule_natural pp (nf_le_qbar K)).pull .val (inCone _) s r) ?_⟩
  refine (LinearMap.surjective_toMatrixOver_mulVec ..).mpr (fun x => ?_)
  exact (exact_pullS_pullS _ ℚ (singleMap f) i x).mp (this.elim _ _)

variable [FrameRule.Reduction]

theorem geometric_iff_pair (X : Sys K n) :
    Geometric pp K X ↔ ∃ (m : FI) (Y : Sys K m) (a : ℤ),
      (sysRule pp K).PairGen Y ∧
      X.Subquotient (Y.tateTwist (tateSys.base bot_le) a) := by
  constructor
  · intro hx
    obtain ⟨A,i,a,-,-,m,r,hr⟩ := hx.affine_source
    have hc := Along.isCart_singleCart (A.cart (Sp.map (algebraMap ℚ K)))
    have e := (sysRule_natural pp (nf_le_qbar K)).obj_along hc (Subsingleton.elim ..) .val r
    rw [← e] at hr
    obtain ⟨u,Y,hY,hs⟩ := single_to_pair pp (r.along hc (Subsingleton.elim ..))
    exact ⟨u,Y,a,hY,hr.trans (hs.tateTwist _ _)⟩
  · rintro ⟨m,Y,a,⟨A,B,f,i,r,-,rfl⟩,h⟩
    exact .subquotient ((sysRule pp K).closed.tateTwist (r.sys_geometric pp (nf_le_qbar K) .val)
      (GeometricAt.base (geometric_tateSys pp) bot_le) a) h

theorem ActualSystems.Theorem.assemblyStep : ActualSystems.Theorem := fun pp _ => {
  frames := inferInstance
  cell hs := actualCell pp hs
  natural K _ := sysRule_natural pp (nf_le_qbar K)
  gm {K} _ _ _ {s} hs :=
    ⟨_, Gm.frames_b s, Gm.frames_d s (), gm_dual_sys pp (nf_le_qbar K) hs⟩
  realizations _ hx := by
    refine RSys.Pred.generate_le ?_ RSys.IsDeRham.tensorClosed _ _ _ _ hx
    rintro _ _ _ _ ⟨X,i,r,rfl⟩
    exact r.sys_isDeRham pp .rat .rat
  adequacy := RSys.adequacy
  generated K _ := (sysRule_natural pp (nf_le_qbar K)).pairGen_generate (nf_le_qbar K)
  pair := geometric_iff_pair pp
}

end OAI.NumberTheory.Transcendence.MumfordTate
