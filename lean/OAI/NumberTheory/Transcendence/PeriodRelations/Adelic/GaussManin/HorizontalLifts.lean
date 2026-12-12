module

public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.OpenDisk
import OAI.NumberTheory.Transcendence.Geo.Log.HolBC
import OAI.NumberTheory.Transcendence.Geo.Log.FormsBC
import OAI.NumberTheory.Transcendence.Geo.An.StalkSmooth
import OAI.NumberTheory.Transcendence.Geo.Analytic.Dolbeault

/-!
# Lifting horizontal classes to absolute de Rham, then to constant cohomology
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

namespace OAI.NumberTheory.Transcendence.CDGACoeffs.JetData

variable {J : Type} [SmallCategory J] {S : Sites J}
variable {A : CDGACoeffs S} {B : CDGACoeffs S} {D : JetData A B}
variable (reg : D.Regular) (W : Cell J) (i : ℤ)

include reg in
theorem abs_lift (x : B.cx.hcell W i)
    (hx : D.conn W i x = 0) :
    ∃ y, D.π.cxHom.hcell W i y = x := by
  have h : Cx.ShortExact (reg.good.unit.cellCx W) (reg.good.q.cellCx W) := by
    apply Coeffs.shortExact_cellCx
    intro j z
    constructor
    · intro k a b e; exact congrArg Prod.fst e
    · intro k a; cases a with | mk a b =>
        change b = 0 ↔ _
        constructor
        · rintro rfl; exact ⟨a, rfl⟩
        · rintro ⟨x,h⟩; exact congrArg Prod.snd h.symm
    · intro k a; exact ⟨(0,a), rfl⟩
  obtain ⟨x, rfl⟩ := (reg.qiso.bijective_hcell W i).surjective x
  rw [conn_p reg] at hx
  obtain ⟨y, rfl⟩ := (h.les.mid i x).mp hx
  exact ⟨y, by rw [← reg.good.p_unit, Coeffs.Hom.hcell_comp]; rfl⟩

end OAI.NumberTheory.Transcendence.CDGACoeffs.JetData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.OpenDisk

open Analytic HolRing Prelog Function

private lemma hol_const_qiso
    {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [HolRing A] [HolRing B]
    (P : Prelog A) (triv : ∀ m, IsUnit (P.α m)) (g : HolRing.Hom A B) (hg : Bijective g)
    (c : ℂ →+* (Diff.hol P).cdga.constants)
    (d : ℂ →+* (Diff.hol (units B)).cdga.constants)
    (hc : ∀ x, (c x).val = (Diff.hol P).base (algebraMap ℂ _ x))
    (hd : ∀ x, (d x).val = (Diff.hol (units B)).base (algebraMap ℂ _ x))
    (qiso : ((Diff.hol (units B)).cdga.singleMap d).Qiso) :
    ((Diff.hol P).cdga.singleMap c).Qiso := by
  let φ : P.Hom (units B) g.toAlgHom.toRingHom := .ofInj
    (fun m => ((triv m).map g).unit) (fun m => ((triv m).map g).unit_spec)
    (fun _ _ e => Units.ext e)
  have bc := Diff.OmegaBC.hol_strict g hg
    (.of_trivial φ (fun m => (triv m).map g) (fun _ => Units.isUnit _))
  have iso : bc.allows.map.cx.Qiso := Cx.Hom.qiso_of_bijective _
    fun i => (bc.piece i).bijective hg
  refine iso.cancel_left ?_
  rw [CDGA.singleMap_naturality _ (.id _) (g := d)]
  · exact qiso
  · intro x
    refine Subtype.ext ?_
    change bc.allows.map.f0 (c x).val = (d x).val
    rw [hc, hd, Diff.Allows.map_base]
    exact congrArg _ (g.toAlgHom.commutes x)

variable (D : OpenDisk)

@[expose] def Trivial : Prop := ∀ j x, (D.F.obj j).total.TrivialAt x

lemma abs_const_qiso (tr : D.Trivial) : D.L.hol.abs_over.constMap.single.Qiso := by
  intro j z
  let x := D.incl j z
  have : Smooth (D.π j) := D.smooth j
  let c := D.L.hol.abs_over.constMap
  let d := (DiffSh.hol_over (holLog ((D.π j).An D.pt))).constMap
  refine @hol_const_qiso ((D.π j).AOs x) (HolOs x) inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance ((D.P.obj j).log.stalk z) (fun m => ?_)
    ((D.π j).anHolOs x) ((D.π j).bijective_anHolOs x)
    ((c.app j).app z) (d.app x)
    (fun _ => rfl) (fun _ => rfl)
    (Form.holConst_qiso _ x)
  exact (tr j ((D.L.obj j).support z) m).map ((D.L.obj j).toO.stalk z)

variable (W : Cell D.J) (i : ℤ)

lemma betti_lift (tr : D.Trivial) (x : D.H W i) (hx : D.conn W i x = 0) :
    ∃ y, D.betti W i y = x := by
  obtain ⟨z, rfl⟩ := D.jet.abs_lift D.regular W i x hx
  obtain ⟨y, rfl⟩ := ((D.abs_const_qiso tr).bijective_hcell W i).surjective z
  have h : D.L.hol.abs_over.constMap.Maps D.c (algebraMap ℂ (HolFunc D.U))
      D.jet.π.arrow :=
    D.quot.maps _ _ _ (fun j c => (D.scalar_complex j c).symm)
  use y
  have e := h.single_hcell W i y
  rw [CDGACoeffs.Map.arrow_cx, ← CDGACoeffs.Map.cxHom_arrow,
    Coeffs.Hom.hcell_arrow, Coeffs.Hom.hcell_arrow] at e
  exact e.symm

open LogFam Katz Betti Geo

lemma total_sft (j : D.J) : IsSFT (D.π j) := by
  have := isAffineHom_of_isAffine (Sp.map D.g)
  have : IsAffineHom D.p.hom := by rw [← D.base]; infer_instance
  have := D.h j
  have := D.smooth j
  exact ⟨⟩

lemma betti_regular [AnRegular] (j : D.J) : BettiRegular (D.Z.obj j) := by
  have := D.total_sft j
  let X : SchFT D.k := ⟨_, D.π j⟩
  exact (X.bettiRegular D.pt).of_isOpenEmbedding (D.isOpenEmbedding_incl j)

attribute [local irreducible] DR katz compare H betti
attribute [local instance] algScalar

variable {ι : Type} [Fintype ι]

lemma horiz_sum (b : ι → hcell D.F W i) (f : ι → HolFunc D.U)
    (C : ι → ι → D.R)
    (hb : ∀ j, katz D.F D.p D.w W i (b j) = ∑ l, C l j • b l)
    (hf : ∀ l, D.σ D.d * HolFunc.derivative (f l) + ∑ j, D.σ (C l j) * f j = 0) :
    D.conn W i (∑ l, f l • D.compare W i (b l)) = 0 := by
  simp_rw [map_sum, D.conn_smul, D.conn_compare, hb, map_sum, LinearMap.map_smulₛₗ,
    Finset.smul_sum, ← mul_smul, mul_comm (f _)]
  rw [Finset.sum_add_distrib, Finset.sum_comm, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun _ _ => ?_
  rw [← Finset.sum_smul, ← add_smul, hf, zero_smul]

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  DMap.hcell Special.eval Katz.Fiber.H Katz.Fiber.betti

theorem solve [AnRegular] (tr : D.Trivial)
    (b : ι → hcell D.F W i) (f : ι → HolFunc D.U)
    (C : ι → ι → D.R)
    (hb : ∀ j, katz D.F D.p D.w W i (b j) = ∑ l, C l j • b l)
    (hf : ∀ l, D.σ D.d * HolFunc.derivative (f l) + ∑ j, D.σ (C l j) * f j = 0) :
    ∃ x : D.B W i, ∀ s : D.Special,
      (W.map s.Y).PeriodNRel (.id _) i
        (∑ l, f l s.z • (W.mapN s.Y i).symm (s.a.hcell W i (b l)))
        ((W.cartAlong s.c).pullB ℂ i s.hz ((W.map D.sft).evB ℂ i D.e s.z rfl x)) := by
  obtain ⟨x', hx⟩ := D.betti_lift W i tr _ (D.horiz_sum W i b f C hb hf)
  refine ⟨(W.mapS D.sft _ ℂ i).symm (W.shBet D.Z ℂ i x'), fun s => ?_⟩
  apply Katz.Fiber.period _ _ _ _ _ _ ((topSites.preMap s.k).restrict W ℂ i x')
  · rw [Cell.Along.mapS_pullB_cartAlong, D.mapS_evB, ← LinearMap.comp_apply, ← Cell.natS_comp,
      LinearEquiv.apply_symm_apply]
    exact ((W.zigs D.Z ℂ i D.betti_regular).zig_shBet x').nat s.k
  · rw [← s.eval_betti, hx]
    simp only [map_sum, map_smul (W.mapN s.Y i),
      LinearEquiv.apply_symm_apply, LinearMap.map_smulₛₗ, Special.eval_compare]
    rfl

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.OpenDisk
