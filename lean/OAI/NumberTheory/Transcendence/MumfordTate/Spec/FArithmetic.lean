module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.FScene
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.FTrip
public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellPBC
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.SmoothSpec
import OAI.NumberTheory.Transcendence.Deep.Lisse.CellArch
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Transport
import OAI.NumberTheory.Transcendence.Deep.Artin.IntegralProof

/-! # Arithmetic data in a marked family

This uses relative comparison and monodromy from Deep.Lisse. As in
Deep.Lisse.CellArch (Pal package for Stage), our marking corresponds
to an integral frame that spreads along all étale paths. In particular:

* complex loops: étale matrices are integral and match Betti loop
  transports.
* decomposition elements: étale matrices match actual Galois matrices
  formed on the corresponding complex fiber.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open AlgebraicGeometry Cell Curves Betti CategoryTheory Module Matrix Groups

local notation "Ipt" => Sp.pt (RingHom.id ℂ)

variable {r : ℕ}

namespace Study

variable {c : Chart r} (S : Study c) {x y : c.U}

abbrev leg (x) : S.total.Leg (c.gp x) :=
  ⟨_,_,S.cartesian x⟩

variable [ArtinKit] [EtCellPBC.{0}]

lemma ready [SmoothGeneric] (i : ℤ) : S.total.FullReady i where
  ready m _ := by
    have : IsNoetherianRing c.R := Algebra.FiniteType.isNoetherianRing ℚ c.R
    have hm : IsUnit (m : c.R) := by
      simpa using ((show (m : ℚ) ≠ 0 by simp [NeZero.ne]).isUnit.map (algebraMap ℚ c.R))
    refine ready_of_smooth (fun _ => S.proper) (fun _ => S.good.smooth) m hm i (S.leg c.a) ?_
    have : Finite ((S.fiber c.a).HB Ipt (ZMod m) i) := Module.finite_of_finite (ZMod m)
    exact Finite.of_injective _ (ArtinKit.EB (S.fiber c.a) Ipt m i).1

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx
  Along.pullHet

variable {i : ℤ}

section
variable [StiffGeometry] (p : πpath x y)

lemma tr_EB {R : Type} [Ring R] (h : S.total.EtReady R i) (a) :
    (S.fiber y).EB Ipt R i (h.trHet (S.leg x) (S.leg y) (c.path p) a) =
      S.trip R i p ((S.fiber x).EB Ipt R i a) := by
  have e (x : c.U) (a) :
      S.loc R i x (S.total.relEB R i (c.base x) ((S.leg x).stalk R i a)) =
        (S.fiber x).EB Ipt R i a :=
    (S.cartesian x).relEB_stalk a
  rw [← e, ← e, trip_loc, ← h.tr_stalk]
  have : LocallyOfFiniteType (Sp.map (algebraMap ℚ c.R)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  apply congrArg (S.loc R i y)
  refine h.relEB_tr (Sp.map (algebraMap ℚ c.R)) c.base (Sp.pt (algebraMap ℚ ℂ))
    (fun x => ?_) S.stiff p _
  rw [Sp.map_pt]
  exact congrArg Sp.pt (Subsingleton.elim ..)

variable {l : ℕ} [Fact l.Prime] (h : S.total.AdicReady l i)

lemma tr_BETZ (a) :
    h.trETZ (S.leg x) (S.leg y) (c.path p) ((S.fiber x).BETZ Ipt l i a) =
      (S.fiber y).BETZ Ipt l i (S.trip ℤ i p a) := by
  symm
  rw [BETZ_eq]
  intro n
  rw [cast_trip, AdicReady.trETZ_apply, tr_EB, EB_BETZ]

lemma tr_BET (a) :
    h.trET (S.leg x) (S.leg y) (c.path p) ((S.fiber x).BET Ipt l i a) =
      (S.fiber y).BET Ipt l i (S.trip ℚ i p a) := by
  induction a using ((S.fiber x).isBaseChange_castB Ipt i ℤ ℚ).inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul _ _ ih => simp only [map_smul, map_rat_smul, ih]
  | tmul a =>
    rw [← cast_trip, BET_castB, BET_castB, AdicReady.trET_toRat, tr_BETZ]

end

namespace Mark

attribute [local instance] View.vpFact

variable {S} {n : Type} (M : S.Mark i n)

def Agrees (P : Pal (S.leg c.a) i n) : Prop :=
  ∀ (l : Nat.Primes) j, P.b l j = (S.fiber c.a).BET Ipt l i (M.b j)

lemma exists_agrees [SmoothGeneric] : ∃ P, M.Agrees P := by
  let X := S.fiber c.a
  let b (l : ℕ) [Fact l.Prime] :=
    (M.b.baseChange ℚ_[l]).map (X.isBaseChange_BET Ipt l i).equiv
  have e (l : ℕ) [Fact l.Prime] (j : n) : b l j = X.BET Ipt l i (M.b j) := by
    unfold b
    rw [Basis.map_apply, Basis.baseChange_apply, IsBaseChange.equiv_tmul, one_smul]
  refine ⟨{
    toFullReady := S.ready i
    b := b
    int := fun l _ => M.integral.transport _ ((X.BET Ipt l i).restrictScalars ℤ)
      (fun x => (X.BET_castB Ipt l i x).symm) ?_ (e l)
    strict := fun l _ => (ArtinKit.integral_and_strict X Ipt l i).2
  }, fun l => e l⟩
  refine top_unique ?_
  rintro x -
  induction x using (X.isBaseChange_BETZ Ipt l i).inductionOn with
  | tmul y => exact Submodule.subset_span (Set.mem_range_self y)
  | add _ _ x y => exact Submodule.add_mem _ x y
  | smul _ _ x => exact Submodule.smul_mem _ _ x

end Mark
end Study
end OAI.NumberTheory.Transcendence.MumfordTate.Spec

namespace OAI.NumberTheory.Transcendence.Cell.Pal

open AlgebraicGeometry Site Matrix MumfordTate.Spec MumfordTate.H.FT
attribute [local instance] View.vpFact

variable {S : Scheme.{0}} {A : Cell (SFT S)} {x y : S.GeomPt} [EtCellPBC.{0}]
  {n : Type} [DecidableEq n] [Fintype n] {i : ℤ} {u : A.Leg x}
  (P : Pal u i n) (l : Nat.Primes)

def rep : EtPath x x →* GL n ℚ_[l] :=
  (GeneralLinearGroup.map (ZHat.localMap l)).comp P.rho

lemma continuous_rep : Continuous (P.rep l) := by
  rw [rep, MonoidHom.coe_comp]
  apply Continuous.comp _ P.continuous_rho
  apply Units.continuous_map
  exact continuous_id.matrix_map (ZHat.continuous_localMap l)

lemma rep_expr (g : EtPath x x) :
    Expresses (P.rep l g).val
      (fun j => (P.adic l).trET u u g (P.b l j)) (P.b l) := by
  rw [show P.rep l g = _ from P.map_rho l g]
  exact Expresses.toMatrix _ _ _

lemma rep_based (p : EtPath x y) (v : A.Leg y) (g : EtPath y y) :
    Expresses (P.rep l (Mon.based p g)).val
      (fun j => (P.adic l).trET v v g (P.basis l v p j)) (P.basis l v p) := by
  apply ((P.rep_expr l (Mon.based p g)).map ((P.adic l).trET u v p).toLinearMap).congr _
    (fun j => (P.basis_apply ..).symm)
  intro j
  rw [LinearEquiv.coe_coe, P.basis_apply, ← AdicReady.trET_trans, ← AdicReady.trET_trans]
  rw [show (Mon.based p g).trans p = p.trans g by
    change ((p.trans g).trans p.symm).trans p = _
    rw [FPath.trans_assoc, FPath.symm_trans, FPath.trans_refl]]

end OAI.NumberTheory.Transcendence.Cell.Pal

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open AlgebraicGeometry Cell Curves Betti CategoryTheory Module Matrix Groups

local notation "Ipt" => Sp.pt (RingHom.id ℂ)

variable {r : ℕ}

namespace Study.Mark.Agrees

attribute [local instance] View.vpFact

variable {c : Chart r} {S : Study c} [ArtinKit] [EtCellPBC.{0}] [StiffGeometry]
  {n : Type} {i : ℤ} {x : c.U} {M : S.Mark i n} {P : Pal (S.leg c.a) i n}
  (ag : M.Agrees P) (l : Nat.Primes) (p : πpath c.a x)

include ag

lemma basis (j) :
    P.basis l (S.leg x) (c.path p) j =
      (S.fiber x).BET Ipt l i (M.basis p j) := by
  rw [Pal.basis_apply, ag l j, tr_BET, basis_apply]

variable [DecidableEq n] [Fintype n]

lemma walk (δ : πpath c.a c.a) :
    P.rep l (c.path δ) = GeneralLinearGroup.map (algebraMap ℚ ℚ_[l]) (M.mon δ) := by
  apply Units.ext
  refine (P.rep_expr ..).unique ?_ (P.b l).linearIndependent
  let b := (S.fiber c.a).BET Ipt l i
  refine ((M.mon_expr δ).mapₛₗ (σ := algebraMap ℚ ℚ_[l])
    { b with map_smul' := fun a x => (b.map_smul a x).trans (IsScalarTower.algebraMap_smul _ _ _).symm
    }).congr ?_ (fun j => (ag l j).symm)
  intro j
  rw [ag l j, tr_BET]
  rfl

variable {K : Type} [Field K] {s : K →+* ℂ} {φ : c.R →+* K} (h : s.comp φ = c.ev x)
  {Z : Cell (SchFT K)} {g : Z.Along S.total (Sp.map φ)}

lemma specialize (σ : GalAt s)
    {z : (S.fiber x).Along Z (Sp.map s)} (hz : z.IsCart)
    (sq : z.base ≫ g.base = (S.localize x).base)
    (a : Z.Frames s i n)
    (ha : ∀ j, z.pullB ℚ i (Geo.hol_pt_comp (RingHom.id_comp s)) (a.b j) = M.basis p j) :
    P.rep l (H.FT.Mon.based (c.path p) (c.embAt h σ).path) = a.etAt l σ := by
  refine Units.ext ((P.rep_based l _ (S.leg x) _).unique ?_ (P.basis l _ _).linearIndependent)
  have hs : Sp.map σ.val.toRingHom ≫ Sp.map s = Sp.map s :=
    congrArg Scheme.pt.hom (galAt_place σ)
  let k := hz.lift z _ hs
  have sq' : k.base ≫ (S.localize x).base = (S.localize x).base := by
    rw [← sq, ← Category.assoc, hz.lift_base]
  let e := Geo.hol_pt_comp (RingHom.id_comp s)
  have eq (j) : z.etLift l i e (a.b j) = P.basis l (S.leg x) (c.path p) j := by
    rw [Along.etLift_apply, ha, ag.basis]
  refine (z.expresses_etAt_two a l σ z e e (fun _ => rfl) k hs
    (hz.lift_comp' ..)).congr (fun j => ?_) eq
  rw [eq]
  exact ((P.adic l).trET_embedding (S.leg x) (S.leg x) (c.embAt h σ) k sq' _).symm

variable [ArchTheory]

lemma fiber (hg : g.IsCart) :
    ∃ a : Z.Frames s i n, (∀ t, a.hod t = (M.sys p).T t) ∧
      ∀ l σ, a.etAt l σ = P.rep l (H.FT.Mon.based (c.path p) (c.embAt h σ).path) := by
  have hz := hg.isCart_lift (S.cartesian x) (Sp.map s) (by rw [← Sp.map_comp, h])
  obtain ⟨a,ha,e⟩ := M.framed p s hz
  exact ⟨a,ha,fun l σ => (ag.specialize l p h σ hz (hg.lift_base ..) a e).symm⟩

lemma nonempty_et : Nonempty (M.Et c.scene) := ⟨{
  rho := P.rep
  continuous := P.continuous_rep
  walk l δ := ag.walk l δ
  fiber p _ _ _ _ h _ g := ag.fiber p h (Along.isCart_singleCart g)
}⟩

end Study.Mark.Agrees

public theorem Study.Mark.et [ArtinKit] [EtCellPBC.{0}] [StiffGeometry] [SmoothGeneric] [ArchTheory]
    {c : Chart r} {S : Study c} {n : Type} [DecidableEq n] [Fintype n] {i : ℤ}
    (M : S.Mark i n) : Nonempty (M.Et c.scene) := by
  obtain ⟨_,ag⟩ := M.exists_agrees
  exact ag.nonempty_et

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
