module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Twin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FogLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.PortLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PointMarkerAPI.PointLift
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Diagonal

/-!
# Fibers of fixed-pole tickets, and stabilizer volume
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands
open Langlands.AG Space


variable {R : Roster} {S : Shape R}
open Shape

namespace Badge

lemma kin_base {b c : Badge S (baseAlg R.k)} (e : b.data = c.data) :
    ∃ j : R.JAll, j • b = c := by
  have h (i) : R.ratF _ (c.g i * (b.g i)⁻¹) = c.g i * (b.g i)⁻¹ := by
    rw [map_mul,map_inv]
    symm
    nth_rw 1 [show c.g i = _ from c.mark i]
    nth_rw 1 [show b.g i = _ from b.mark i]
    rw [e]; group
  let j : R.JAll := fun i => J.mk _ (h i)
  refine ⟨j,Badge.ext e (funext fun i => ?_)⟩
  rw [smul_g,Ground.ratConst,MonoidHom.comp_apply,fromBase_baseAlg,Ground.ratMap_id]
  exact inv_mul_cancel_right _ _
end Badge

private lemma scarce {k : Type} [Field k] {X Y : Space k} {f : X ⟶ Y}
    (hf : FiniteMap f) (y : Y (baseAlg k)) :
    Finite {x | f.app x = y} := by
  obtain ⟨A,φ,i,h⟩ := hf.affine.exists_sq (ofPoint y)
  obtain rfl := (fromBase_unique φ).symm
  have hp : Module.Finite k A := by
    rw [← RingHom.finite_algebraMap]
    exact hf.ring h
  choose z hz _ using fun x : {x | f.app x = y} =>
    h.exists_app x.1 (𝟙 _) (x.2.trans ((Y.map_id y).symm))
  let g (x) : A →ₐ[k] k := (z x).hom
  refine Finite.of_injective g ?_
  intro a b e
  have hab : z a = z b := CommAlgCat.hom_ext e
  exact Subtype.ext ((hz a).symm.trans (hab ▸ hz b))

namespace Shape

variable {a : ℕ} {t m l : ℕ∞} {Y : Space R.k} {f : Y ⟶ S.poles}
    [MarkerAPI R.p R.k R.n R.E]
    (r : S.PortRange a t m) (hf : S.WithinCores f a)
    (h : S.Fits m l)
include r hf

lemma ridgePoint [PointMarkerAPI R.p R.k R.n R.E]
    {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (d : S.lease t h f (CommAlgCat.of R.k K)) (x : S.atlas ⊤ (CommAlgCat.of R.k K))
    (e : (S.forget le_top).app x = d.1.2) :
    ∃ b, Badge.Seals b d ∧ b.data = x := by
  exact badge_of_all S r hf (fun u i => PointMarkerAPI.lift_full ((r.increase le_top) i)
    _ (S.portFlag_bound hf u i)) x d e
end Shape

namespace Badge

open Topology.Langlands
open MeasureTheory Filter

variable {a t : ℕ} {m l : ℕ∞} {f : pt R.k ⟶ S.poles}

abbrev Dots (t : ℕ) (h : S.Fits m l) (f : pt R.k ⟶ S.poles)
    (b : Badge S (baseAlg R.k)) :=
  {d : S.lease t h f (baseAlg R.k) // b.low l = d.1.2}

variable [S.Tidy] [S.EchoLaw]
    [MarkerAPI R.p R.k R.n R.E] [PointMarkerAPI R.p R.k R.n R.E]

lemma dot_image (r : S.PortRange a t m) (hf : S.WithinCores f a)
    (h : S.Fits m l) (b : Badge S (baseAlg R.k)) (y : b.pole = f.app ()) :
    ∃ p : Dots t h f b → R.JAll,
      let T := fun d => {j | j * (p d)⁻¹ ∈ R.keystone t}
      (b.stabilizer : Set _) = ⋃ d, T d ∧ Pairwise (Function.onFun Disjoint T) := by
  have s : S.Safe t m f := ⟨_,r,hf⟩
  choose p hp using show ∀ d : Dots t h f b, ∃ j : R.JAll, (j • b).Seals d.1 from by
    intro d
    obtain ⟨c,hc,e⟩ := ridgePoint r hf h d.1 b.data d.2
    obtain ⟨j,rfl⟩ := kin_base e.symm
    exact ⟨j,hc⟩

  have key j d : (j • b).Seals d.1 ↔ j * (p d)⁻¹ ∈ R.keystone t := by
    rw [← S.exchange h s _ _ (hp d), ←mul_smul,mul_assoc,inv_mul_cancel,mul_one]
  refine ⟨p, ?_, fun d e he => Set.disjoint_left.mpr fun j hd hg => he (Subtype.ext
    (Seals.ext ((key j d).mpr hd) ((key j e).mpr hg) rfl))⟩
  ext j
  rw [Set.mem_iUnion,SetLike.mem_coe,mem_stabilizer,← pole_smul]
  constructor
  · intro e
    have z := (j • b).seals_stamper (t:=t) (h:=h) _ (e.trans y)
    refine ⟨⟨_,z.low⟩, (key j _).mp z⟩
  · rintro ⟨d,hd⟩
    exact ((key j d).mpr hd).pole.trans y.symm

omit [S.Tidy] [S.EchoLaw] [MarkerAPI R.p R.k R.n R.E] [PointMarkerAPI R.p R.k R.n R.E] in
lemma dots_finite [S.PortLaw] (r : S.PortRange a t m) (hf : S.WithinCores f a)
    (h : S.Fits m l) (b : Badge S (baseAlg R.k)) :
    Finite (Dots t h f b) := by
  have hc : S.WithinCores (S.coreIncl a) a := fun _ z i => (z.1 i).2
  have br : Branch hc.lift := show Branch (𝟙 _) from
    ⟨.of_isIso _, .of_isIso _⟩
  have : Finite {x : S.lease t h (S.coreIncl a) _ // (pb.snd ..).app x = b.low l} :=
    scarce (PortLaw.lease r hc br h).finiteMap (b.low l)
  let g (d : Dots t h f b) :=
    (⟨(S.leaseBase t h _ hf.lift_incl).app d.1,by rw [← comp_app,S.leaseBase_snd]; exact d.2.symm⟩ :
      {x : S.lease t h (S.coreIncl a) _ // (pb.snd ..).app x = b.low l})
  refine Finite.of_injective g (fun _ _ e => Subtype.ext
    ((S.leaseBase_pb t h _ hf.lift_incl).app_ext (congrArg Subtype.val e) rfl))

lemma ridge_volume [R.Valid] [S.PortLaw] (r : S.PortRange a t m)
    (hf : S.WithinCores f a) (h : S.Fits m l)
    (b : Badge S (baseAlg R.k)) (y : b.pole = f.app ()) :
    IsCO b.stabilizer ∧ R.Haar.real b.stabilizer =
      Nat.card (Dots t h f b) * R.Haar.real (R.keystone t) := by
  have := dots_finite r hf h b
  let := Fintype.ofFinite (Dots t h f b)
  obtain ⟨p,e,hp⟩ := dot_image r hf h b y
  let T := fun d => (fun j => j * (p d)⁻¹) ⁻¹' (R.keystone t)
  have op d : IsOpen (T d) := (R.isCO_keystone t).isOpen.preimage (by fun_prop)
  have cp d : IsCompact (T d) :=
    (Homeomorph.mulRight (p d)⁻¹).isCompact_preimage.mpr (R.isCO_keystone t).isCompact
  have vol d : R.Haar (T d) = R.Haar (R.keystone t) := by
    exact measure_preimage_mul_right _ _ _
  constructor
  · exact ⟨e ▸ isCompact_iUnion cp,e ▸ isOpen_iUnion op⟩
  rw [Measure.real,e,measure_iUnion hp (fun d => (op d).measurableSet),tsum_fintype]
  change (∑ d, R.Haar (T d)).toReal = _
  simp [vol, Nat.card_eq_fintype_card,Measure.real]

set_option backward.isDefEq.respectTransparency.types false in
lemma stabilizer_co [R.Valid] [S.PortLaw] (b : Badge S (baseAlg R.k)) :
    IsCO b.stabilizer := by
  let f := (ptIso R.k).hom ≫ ofPoint b.pole
  obtain ⟨a,hf⟩ := S.withinCores_pt f
  exact (ridge_volume (S.portRange_of_le le_rfl le_top) hf S.fits_max b
    (by simp [f])).1

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
