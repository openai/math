module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.Model
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableStatement
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsTransfer
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsModel

/-! # Gluing traces out of the stable telescope

Permutations act by conjugation on GL; we use a functorial prism
homotopy, hence the permutation average can be removed up to chain
homotopy (in the functor category).

Given stage maps from GL chains into an invariant of commutative
rings, together with additivity homotopies on block sums, we can
produce a comparison from the telescope with strict naturality.

Application to the invariant obtained by applying an `ExactKModel` to
projectives. Defines `ExactKModel.ring`; verifies comparison isomorphisms
(using the stable homology node), scalar loop compatibility, and the
finite free transfer property.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable

open Cx
universe u

section

variable {r : ℕ}

def permNat (R : Type u) [CommRing R] (σ : Equiv.Perm (Rows r)) :
    𝟭 _ ⟶ (permGL R σ).toFunctor where
  app _ := permMatrix R σ
  naturality _ _ g := by
    change permMatrix R σ * g = permGL R σ g * permMatrix R σ
    rw [permGL_eq, inv_mul_cancel_right]

def reset {X Y : Cx} {f g f' g' : X ⟶ Y} (H : Homotopy f g)
    (a : f = f') (b : g = g') : Homotopy f' g' :=
  ⟨H.s, by subst f' g'; exact H.s_d⟩

def glPermHomotopy (σ : Equiv.Perm (Rows r)) :
    HomotopyF (glPerm.{u} σ) (𝟙 _) where
  app R := reset (SC.barPrism (permNat R σ)) rfl SC.barMap_id
  naturality {R S} f {i} x := by
    let m : GL (Rows r) R →* GL (Rows r) S := Matrix.GeneralLinearGroup.map f.hom
    let F := m.toFunctor
    change (SC.barPrism (permNat S σ)).s i ((SC.barMap F).f i x) =
      (SC.barMap F).f _ ((SC.barPrism (permNat R σ)).s i x)
    rw [← SC.barPrism_left, ← SC.barPrism_right]
    have e : F ⋙ (permGL S σ).toFunctor = (permGL R σ).toFunctor ⋙ F :=
      Functor.hext (fun _ => rfl) (fun _ _ g => heq_of_eq (map_permGL f.hom σ g).symm)
    refine DFunLike.congr_fun (SC.barPrism_congr _ _ rfl e ?_) x
    refine NatTrans.ext (funext fun _ => ?_)
    simp only [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.id_comp]
    change 1 * permMatrix S σ = m (permMatrix R σ)
    rw [one_mul]
    exact (map_permMatrix f.hom σ).symm

def glAvgHomotopy (r : ℕ) : HomotopyF (glAvg.{u} r) (𝟙 _) :=
  ((HomotopyF.sum Finset.univ (glPermHomotopy (r := r))).smul
    (Fintype.card (Equiv.Perm (Rows r)) : ℚ)⁻¹).congr (glAvg_eq r).symm
      (Blocks.normalized_sum_const _)

end

/-- Naturals GL to GL. -/
structure Operator (r k : ℕ) where
  group (R : Type u) [CommRing R] : GL (Rows r) R →* GL (Rows k) R
  natural {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (x : GL (Rows r) R) :
    Matrix.GeneralLinearGroup.map f (group R x) =
      group S (Matrix.GeneralLinearGroup.map f x)

namespace Operator

variable {r k : ℕ}

def id (r : ℕ) : Operator r r where
  group _ _ := .id _
  natural _ _ := rfl

def triv (r k : ℕ) : Operator r k where
  group _ _ := 1
  natural _ _ := map_one _

def block (p q : Operator r k) : Operator r (k+1) where
  group R _ := (blockGL R k).comp ((p.group R).prod (q.group R))
  natural f x := (map_blockGL f (p.group _ x) (q.group _ x)).trans (by
    rw [p.natural, q.natural]; rfl)

def chains (p : Operator.{u} r k) : GLChains r ⟶ GLChains k where
  app R := chainsMap (p.group R)
  naturality _ _ f := chainsMap_comm fun x => (p.natural f.hom x).symm

lemma chains_id : (id.{u} r).chains = 𝟙 _ :=
  NatTrans.ext (funext fun R => chainsMap_id (G := GL (Rows r) R))

lemma chains_block_id : (block (id.{u} r) (id r)).chains = glDbl r := rfl

lemma chains_block_stab : (block (id.{u} r) (triv r r)).chains = glStab r := rfl

lemma chains_block_triv : (block (triv.{u} r r) (triv r r)).chains = glTrivial r :=
  NatTrans.ext (funext fun R =>
    show chainsMap _ = chainsMap _ from
      congrArg chainsMap (MonoidHom.ext fun _ => map_one (blockGL R r)))

end Operator

section

variable {K : CommRingCat.{u} ⥤ Cx.{u}} [ScalarF ℚ K] (s : ∀ r, GLChains r ⟶ K)

private lemma balance {M : Type*} [AddCommMonoid M] [Module ℚ M] (x y : M) (r : ℕ) :
    ca r • (x+x) + cb r • (x+y) + cc r • (y+y) = x := by
  rw [← two_smul ℚ, smul_smul, ← two_smul ℚ, smul_smul, smul_add,
    ← add_assoc, ← add_smul, ca_add_cb, add_assoc, ← add_smul, cb_add_cc,
    zero_smul, one_smul, add_zero]

lemma exists_comp_step
    (h : ∀ (r : ℕ) (p q : Operator r r), Nonempty (HomotopyF
      ((p.block q).chains ≫ s (r+1)) ((p.chains ≫ s r) + (q.chains ≫ s r))))
    (r : ℕ) :
    Nonempty (HomotopyF (s r) (glStep r ≫ s (r+1))) := by
  obtain ⟨d⟩ := h r (.id _) (.id _)
  obtain ⟨b⟩ := h r (.id _) (.triv _ _)
  obtain ⟨c⟩ := h r (.triv _ _) (.triv _ _)
  have pre := ((d.smul (ca r)).add (b.smul (cb r))).add (c.smul (cc r))
  rw [glStep_eq]
  refine ⟨HomotopyF.symm ((((glAvgHomotopy _).pre _).post _).trans (pre.congr ?_ ?_))⟩
  · simp only [Category.comp_id, Preadditive.add_comp, rat_smul_comp_nat,
      Operator.chains_block_id, Operator.chains_block_stab, Operator.chains_block_triv]
  · rw [Operator.chains_id, Category.id_comp, balance]

/-- Glue a family of additive traces. -/
lemma exists_trace
    (h : ∀ (r : ℕ) (p q : Operator r r), Nonempty (HomotopyF
      ((p.block q).chains ≫ s (r+1)) ((p.chains ≫ s r) + (q.chains ≫ s r)))) :
    ∃ τ : TelGL ⟶ K, ∀ r, intoTelGL r ≫ τ = s r :=
  ⟨telF.desc s (fun r => (exists_comp_step s h r).some), fun _ => telF.ι_desc ..⟩

end

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory
open Cx Stable

namespace ProjMod

def stages (R : Type) [CommRing R] : AutData (generalLinear R) (ProjMod R) where
  X := stage R
  iso := stageAut R
  b := stageSum R
  iso_block := stageAut_block
  cofinal Y := by
    obtain ⟨r, _, ⟨b⟩⟩ := summand_stage Y
    exact ⟨r, ⟨⟨_, _, b.inl_fst⟩⟩⟩

abbrev action (R : Type) [CommRing R] (r : ℕ) :
    SingleObj (GL (Rows r) R) ⥤ ProjMod R :=
  (stages R).act r

variable {R S : Type} [CommRing R] [CommRing S]

theorem action_bc (f : R →+* S) (r : ℕ) :
    action R r ⋙ baseChange f =
      (Matrix.GeneralLinearGroup.map f).toFunctor ⋙ action S r :=
  Functor.hext (fun _ => rfl)
    (fun _ _ g => heq_of_eq (congrArg Iso.hom (baseChange_glAut f g)))

end ProjMod

open ProjMod

namespace Stable.Operator

variable {r k : ℕ} (p q : Operator r k) (R : Type) [CommRing R]

abbrev act : SingleObj (GL (Rows r) R) ⥤ ProjMod R :=
  (p.group R).toFunctor ⋙ action R k

def inl : p.act R ⟶ (p.block q).act R where
  app _ := (stageSum R k).inl
  naturality _ _ g := by
    change (stageAut R k _).hom ≫ _ =
      _ ≫ (stageAut R (k+1) (blockGL R k (_, _))).hom
    rw [stageAut_block]
    erw [BiprodData.mapIso_hom, BiprodData.inl_map]
    rfl

def snd : (p.block q).act R ⟶ q.act R where
  app _ := (stageSum R k).snd
  naturality _ _ g := by
    change (stageAut R (k+1) (blockGL R k (_, _))).hom ≫ _ =
      _ ≫ (stageAut R k _).hom
    rw [stageAut_block]
    erw [BiprodData.mapIso_hom, BiprodData.map_snd]
    rfl

lemma ses (x) : SES ((p.inl q R).app x) ((p.snd q R).app x) :=
  (stageSum R k).ses

lemma act_bc {S : Type} [CommRing S] (f : R →+* S) :
    p.act R ⋙ baseChange f =
      (Matrix.GeneralLinearGroup.map f).toFunctor ⋙ p.act S := by
  unfold act
  rw [Functor.assoc, action_bc, ← Functor.assoc, ← Functor.assoc]
  exact congrArg (· ⋙ action S k)
    (Functor.hext (fun _ => rfl) (fun _ _ g => heq_of_eq (p.natural f g)))

end Stable.Operator

namespace ExactKModel

variable (M : ExactKModel)

@[implicit_reducible]
def vec : CommRingCat.{0} ⥤ Cx.{0} where
  obj R := M.K (ProjMod R)
  map f := M.map (baseChange f.hom)
  map_id _ := (congrArg _ baseChange_id).trans (M.map_id _)
  map_comp _ _ := (congrArg _ (baseChange_comp ..)).trans
    (M.map_comp (isExactFn_baseChange _) (isExactFn_baseChange _))

instance : ScalarF ℚ M.vec where
  scalar R := M.rational (ProjMod R)
  linear f := Hom.linear_rat (M.map (baseChange f.hom))

def stageTrace (r : ℕ) : GLChains r ⟶ M.vec where
  app R := M.tr (action R r)
  naturality R S f := by
    change SC.barMap (Matrix.GeneralLinearGroup.map f.hom).toFunctor ≫ _ =
      _ ≫ M.map (baseChange f.hom)
    rw [← M.tr_left, ← action_bc, M.tr_right (isExactFn_baseChange _)]

lemma act_trace {r k} (p : Operator r k) (R : CommRingCat) :
    M.tr (p.act R) = (p.chains ≫ M.stageTrace k).app R :=
  M.tr_left ..

private def stageAdd {r k} (p q : Operator r k) :
    HomotopyF ((p.block q).chains ≫ M.stageTrace (k+1))
      ((p.chains ≫ M.stageTrace k) + (q.chains ≫ M.stageTrace k)) where
  app R := Stable.reset (M.sigmaAdd (p.inl q R) (p.snd q R) (p.ses q R))
    (M.act_trace _ _) (congrArg₂ (· + ·) (M.act_trace _ _) (M.act_trace _ _))
  naturality {R S} f {i} x := by
    let L := (Matrix.GeneralLinearGroup.map (n := Rows r) f.hom).toFunctor
    refine (M.sigmaAdd_left L (p.inl q S) _ (p.ses q S) x).symm.trans (Eq.trans ?_
      (M.sigmaAdd_right (isExactFn_baseChange f.hom) (p.inl q R) _ (p.ses q R) x))
    refine DFunLike.congr_fun (M.sigmaAdd_congr _ _ _ _ _ _
      (p.act_bc R f.hom).symm ((p.block q).act_bc R f.hom).symm
      (q.act_bc R f.hom).symm (fun _ => ?_) (fun _ => ?_) _) x
    · change (stageSum S k).inl ≫ 𝟙 _ =
        𝟙 _ ≫ (baseChange f.hom).map (stageSum R k).inl
      exact (Category.comp_id _).trans
        ((congrArg BiprodData.inl (baseChange_stageSum f.hom k).symm).trans
          (Category.id_comp _).symm)
    · change (stageSum S k).snd ≫ 𝟙 _ =
        𝟙 _ ≫ (baseChange f.hom).map (stageSum R k).snd
      exact (Category.comp_id _).trans
        ((congrArg BiprodData.snd (baseChange_stageSum f.hom k).symm).trans
          (Category.id_comp _).symm)

lemma trace_exists : ∃ t : TelGL ⟶ M.vec, ∀ r, intoTelGL r ≫ t = M.stageTrace r :=
  exists_trace _ fun _ p q => ⟨M.stageAdd p q⟩

@[implicit_reducible]
def ring : RingKData where
  K := M.vec
  traceGL := M.trace_exists.choose
  loop {R} _ u := M.loopMap (scalarNatIso u (𝟭 (ProjMod R)))

lemma ring_spec (r : ℕ) : intoTelGL r ≫ M.ring.traceGL = M.stageTrace r :=
  M.trace_exists.choose_spec r

lemma tau_spec (R : Type) [CommRing R] (r : ℕ) :
    (intoTelGL r).app (.of R) ≫ M.ring.tau R = M.tr (action R r) :=
  NatTrans.congr_app (M.ring_spec r) _

abbrev lineAction (R : Type) [CommRing R] : SingleObj Rˣ ⥤ ProjMod R :=
  (Matrix.GeneralLinearGroup.scalar (Rows 0)).toFunctor ⋙ action R 0

lemma eta_spec (R : Type) [CommRing R] : M.ring.eta R = M.tr (lineAction R) := by
  rw [RingKData.eta, RingKData.unitTrace, M.ring_spec, NatTrans.comp_app, unitsToGL_app]
  exact (M.tr_left _ (action R 0)).symm

/-! ## Loop -/

lemma loop_one (R : Type) [CommRing R] : M.ring.loop (1 : Rˣ) = 0 := by
  have : scalarNatIso (1 : Rˣ) (𝟭 _) = Iso.refl _ :=
    Iso.ext (NatTrans.ext (funext fun _ => scalar_one))
  exact (congrArg M.toExactKData.loopMap this).trans (M.loopMap_refl _)

variable {R S : Type} [CommRing R] [CommRing S]

lemma loop_nat (f : R →+* S) (u : Rˣ) :
    M.ring.loop u ≫ M.ring.map f =
      (M.ring.map f).shift 1 ≫ M.ring.loop (Units.map f.toMonoidHom u) := by
  change M.loopMap (scalarNatIso u (𝟭 _)) ≫ M.map (baseChange f) =
    (M.map (baseChange f)).shift 1 ≫ M.loopMap (scalarNatIso _ (𝟭 _))
  rw [← M.loopMap_right .id (isExactFn_baseChange _),
      ← M.loopMap_left (isExactFn_baseChange _) .id]
  exact congrArg _ (Iso.ext (NatTrans.ext (funext fun _ => baseChange_scalar ..)))

section

variable {G : Type} [CommGroup G]

private def mulNat (u : G) : 𝟭 (SingleObj G) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun _ => asIso (SingleObj.toEnd _ u)) (fun x => mul_comm u x)

private lemma prism_mulNat (u : G) {i : ℤ} (x : (Chains G).E i) :
    (SC.barPrism (mulNat u).hom).s i x =
      (barMul G).f (by omega)
        (SC.edge (SingleObj.toEnd _ u)) x := by
  have e : 𝟭 (SingleObj G) =
      (Functor.curry.obj (mulFunctor G)).obj (SingleObj.star _) :=
    (mulFunctor_left _).symm
  rw [barMul, ← SC.barPrism_pair]
  refine DFunLike.congr_fun (SC.barPrism_congr _ _ e e ?_) x
  refine NatTrans.ext (funext fun _ => ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app]
  change 1 * u = (u * 1) * 1
  simp

end

private lemma prism_tr_line (u : Rˣ) {i : ℤ} (x : (Chains Rˣ).E i) :
    (M.prism (scalarNatIso u (𝟭 _))).s i ((M.tr (lineAction R)).f i x) =
      (M.tr (lineAction R)).f _ ((barMul Rˣ).f (by omega)
        (SC.edge (SingleObj.toEnd _ u)) x) := by
  rw [← prism_mulNat, M.tr_barPrism, M.prism_tr _ .id]
  have e : (lineAction R).isoWhiskerLeft (scalarNatIso u (𝟭 _)) =
      Functor.isoWhiskerRight (mulNat u) (lineAction R) :=
    Iso.ext (NatTrans.ext (funext fun _ => congrArg Iso.hom (glAut_scalar u _).symm))
  rw [e]

private lemma loop_tr_line (u : Rˣ) {i j : ℤ} (h : i-1=j) (x : (Chains Rˣ).E i) :
    (M.K (ProjMod R)).reindex h
        (M.loop (scalarNatIso u (𝟭 _)) i ((M.tr (lineAction R)).f i x)) =
      (M.tr (lineAction R)).f _ ((barMul Rˣ).f (by omega) (reducedEdge u) x) := by
  subst j
  have : scalarNatIso (1 : Rˣ) (𝟭 _) = Iso.refl _ :=
    Iso.ext (NatTrans.ext (funext fun _ => scalar_one))
  rw [ExactKData.loop, AddMonoidHom.sub_apply, ← this, prism_tr_line, prism_tr_line,
    reducedEdge, map_sub, map_sub, AddMonoidHom.sub_apply, map_sub]
  rfl

lemma eta_loop (u : Rˣ) :
    (M.ring.eta R).shift 1 ≫ M.ring.loop u = barLoop u ≫ M.ring.eta R := by
  rw [eta_spec]
  ext i x
  rw [comp_f, AddMonoidHom.comp_apply, comp_f, AddMonoidHom.comp_apply, barLoop_f]
  exact loop_tr_line M u _ _

/-! ## Transfer -/

theorem exact_of_additive (F : ProjMod R ⥤ ProjMod S) [F.Additive] :
    IsExactFn F := .of_split F splitExact

def value (i : ℤ) (R : Type) [CommRing R] : ModuleCat ℚ :=
  ModuleCat.of ℚ ((M.K (ProjMod R)).H i)

def invariant (i : ℤ) : ProjInvariant where
  val := M.value i
  map F _ := { (M.map F).H i with map_smul' := map_rat_smul ((M.map F).H i) }
  id _ _ := LinearMap.ext fun x => M.H_id x
  comp F G _ _ := LinearMap.ext fun x =>
    M.H_comp (exact_of_additive F) (exact_of_additive G) x
  iso e := LinearMap.ext fun x => DFunLike.congr_fun (M.map_H_iso e _) x
  sum b := LinearMap.ext fun x =>
    DFunLike.congr_fun (M.biprod (exact_of_additive _) (exact_of_additive _) b i) x

lemma empty (R : Type) [CommRing R] [Subsingleton R] : (M.ring.obj R).Acyclic :=
  fun i => (M.invariant i).subsingleton (R := R)

lemma gal {I : Type} [Fintype I] {f : R →+* S} {σ : I → S →+* S}
    (h : BG.Gal f σ) (i : ℤ) :
    Function.Injective ((M.ring.map f).H i) ∧
      ∀ x, ∃ y, (M.ring.map f).H i y = ∑ j, (M.ring.map (σ j)).H i x := by
  let := f.toAlgebra
  have : Module.Free R S := h.freeSplit.free
  have : Module.Finite R S := h.freeSplit.finite
  refine ⟨(M.invariant i).injective_bc R S h.inj, ?_⟩
  let a : I → S →ₐ[R] S := fun j => { σ j with commutes' := RingHom.congr_fun (h.base j) }
  obtain ⟨e, eq⟩ := h.freeSplit.split
  let K := M.invariant i
  change ∀ x, ∃ y, K.bc (algebraMap R S) y = ∑ j, K.bc (a j).toRingHom x
  intro x
  refine ⟨K.tr R S x, ?_⟩
  rw [← LinearMap.comp_apply, K.bc_tr R S a e.toLinearEquiv eq, LinearMap.sum_apply]

/-! ## The comparison -/

lemma vec_surj (R : Type) [CommRing R] (i : ℤ) :
    Function.Surjective ((M.sigma (ProjMod R)).H i) :=
  (M.split splitExact i).surjective

private theorem high {X : Cx} (h : X.IsLE 0) (i : ℤ) (hi : 0 < i) :
    Subsingleton (X.H i) := by
  constructor
  intro x y
  obtain ⟨a, _, rfl⟩ := cl_surj x
  obtain ⟨b, _, rfl⟩ := cl_surj y
  exact congrArg _ ((h i hi).allEq a b)

lemma tau_bijective (stable : StableIso) (R : Type) [CommRing R] {i : ℤ} (h : i ≠ 0) :
    Function.Bijective ((M.ring.tau R).H i) := by
  obtain h | h := h.lt_or_gt
  · refine stable (stages R) h _ (M.split splitExact _) _ ?_
    intro r x
    have z := congrArg (fun f => f.H i x) (M.tau_spec R r)
    simp only [TraceK.tr, comp_H, AddMonoidHom.comp_apply] at z
    exact z
  have a := high (generalLinear R).tel_isLE i h
  have b : Subsingleton ((SC.bar (Core (ProjMod R))).H i) := high (SC.chain_isLE _ _) i h
  exact ⟨fun _ _ _ => a.allEq .., fun _ => ⟨0, (M.vec_surj R i).subsingleton.allEq ..⟩⟩

/-! ## Degree zero -/

/-- Degree-zero class of an object. -/
def cls (P : ProjMod R) : (M.ring.obj R).H 0 :=
  (M.sigma (ProjMod R)).H 0 (SC.point ⟨P⟩)

variable {P Q Z : ProjMod R}

lemma cls_iso (e : P ≅ Q) : M.cls P = M.cls Q :=
  congrArg ((M.sigma (ProjMod R)).H 0) (SC.point_eq (show Core.mk P ⟶ Core.mk Q from ⟨e⟩))

lemma cls_sum (b : BiprodData P Q Z) : M.cls Z = M.cls P + M.cls Q := by
  let J := SingleObj Rˣ
  let F : ProjMod R ⥤ J ⥤ ProjMod R := Functor.const J
  have : F.Additive := ⟨NatTrans.ext (funext fun _ => rfl)⟩
  have := (M.split splitExact 0).additive (b.push F) (SC.point (SingleObj.star Rˣ))
  rw [SC.barMap_point, SC.barMap_point, SC.barMap_point] at this
  exact this

lemma cls_map (f : R →+* S) (P : ProjMod R) :
    (M.ring.map f).H 0 (M.cls P) = M.cls ((baseChange f).obj P) := by
  change (M.map (baseChange f)).H 0 ((M.sigma _).H 0 (SC.point ⟨P⟩)) = _
  rw [← AddMonoidHom.comp_apply, ← comp_H, M.sigma_map (isExactFn_baseChange f),
    comp_H, AddMonoidHom.comp_apply, SC.barMap_point]
  rfl

lemma cls_free (R : Type) [CommRing R] (n : ℕ) :
    M.cls (free R n) = n • M.cls (line R) := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact (add_eq_left.mp (M.cls_sum (freeSum R
      (m := 0) (n := 0) finSumFinEquiv)).symm)
  | succ n ih =>
    rw [M.cls_sum (freeSum R (m := n) (n := 1) finSumFinEquiv), ih, add_smul, one_smul]

def gen (R : Type) [CommRing R] : (TelGL.obj (.of R)).H 0 :=
  ((intoTelGL 0).app (.of R)).H 0 (point (GL (Rows 0) R))

lemma tau_gen (R : Type) [CommRing R] : (M.ring.tau R).H 0 (gen R) = M.cls (line R) := by
  rw [gen, ← AddMonoidHom.comp_apply, ← comp_H, tau_spec, TraceK.tr, comp_H,
    AddMonoidHom.comp_apply, Stable.point, SC.barMap_point]
  rfl

lemma gen_spans (x : (TelGL.obj (.of R)).H 0) : ∃ q : ℚ, q • gen R = x := by
  obtain ⟨y, rfl⟩ := (bijective_intoTelGL_zero 0 _).2 x
  obtain ⟨q, rfl⟩ := point_spans (G := GL (Rows 0) R) y
  exact ⟨q, (map_rat_smul _ _ _).symm⟩

lemma cls_desc (d : ProjMod R → ℚ)
    (iso : ∀ ⦃P Q⦄, (P ≅ Q) → d P = d Q)
    (add : ∀ ⦃P Q Z⦄, BiprodData P Q Z → d Z = d P + d Q) :
    ∃ D : (M.ring.obj R).H 0 →+ ℚ, ∀ P, D (M.cls P) = d P := by
  let g := SC.pointDesc (C := Core (ProjMod R)) (fun x : Core (ProjMod R) => d x.of) (fun _ _ e => iso e.1)
  have : IsAdditive g := by
    intro J _ F G H b x
    induction x using SC.point_induction with
    | zero => simp
    | add x y ih jh =>
      simp only [map_add, ih, jh]
      exact add_add_add_comm ..
    | point x q =>
      simp only [map_rat_smul, SC.barMap_point, g, SC.pointDesc_point, ← smul_add]
      exact congrArg (q • ·) (add (b.app x))
  obtain ⟨D, h⟩ := (M.split splitExact _).desc g this
  exact ⟨D, fun P => (h (SC.point ⟨P⟩)).trans (SC.pointDesc_point ..)⟩

lemma cls_line_ne_field (k : Type) [Field k] : M.cls (line k) ≠ 0 := by
  obtain ⟨D, h⟩ := M.cls_desc (fun P : ProjMod k => Module.finrank k ((includeProj k).obj P))
    (fun _ _ e => by
      rw [(Presented.asLinearEquiv ((includeProj k).mapIso e)).finrank_eq])
    (fun _ _ _ b => by
      rw [(b.push (includeProj k)).linEquiv.finrank_eq, Module.finrank_prod, Nat.cast_add])
  apply ne_zero_of_map (f := D)
  rw [h]
  change (Module.finrank k (line k).obj : ℚ) ≠ 0
  rw [(lineEquiv k).finrank_eq, Module.finrank_self, Nat.cast_one]
  exact one_ne_zero

lemma cls_line_ne (R : Type) [CommRing R] [Nontrivial R] : M.cls (line R) ≠ 0 := by
  obtain ⟨I, _⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field I
  apply ne_zero_of_map (f := (M.ring.map (Ideal.Quotient.mk I)).H 0)
  rw [cls_map]
  exact M.cls_line_ne_field (R ⧸ I)

lemma tau_inj_zero (R : Type) [CommRing R] [Nontrivial R] :
    Function.Injective ((M.ring.tau R).H 0) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨q, rfl⟩ := gen_spans x
  rw [map_rat_smul, tau_gen] at hx
  rw [(smul_eq_zero.mp hx).resolve_right (M.cls_line_ne R), zero_smul]

@[elab_as_elim]
lemma cls_induction {p : (M.ring.obj R).H 0 → Prop}
    (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (cls : ∀ (P : ProjMod R) (q : ℚ), p (q • M.cls P))
    (x : (M.ring.obj R).H 0) : p x := by
  obtain ⟨y, rfl⟩ := M.vec_surj R 0 x
  induction y using SC.point_induction with
  | zero => rw [map_zero]; exact zero
  | add x y ih jh => rw [map_add]; exact add _ _ ih jh
  | point x q => rw [map_rat_smul]; exact cls x.of q

lemma locally_scalar (x : (M.ring.obj R).H 0) (p : Ideal R) [p.IsPrime] :
    ∃ (a : p.primeCompl) (q : ℚ),
      ∀ (T : Type) [CommRing T] (f : R →+* T), IsUnit (f a) →
        (M.ring.map f).H 0 x = q • M.cls (line T) := by
  induction x using M.cls_induction with
  | zero => exact ⟨1, 0, fun _ _ _ _ => by rw [map_zero, zero_smul]⟩
  | add x y ih jh =>
    obtain ⟨a, r, hx⟩ := ih
    obtain ⟨b, s, hy⟩ := jh
    refine ⟨a*b, r+s, fun T _ f h => ?_⟩
    rw [Submonoid.coe_mul, map_mul, IsUnit.mul_iff] at h
    rw [map_add, hx T f h.1, hy T f h.2, add_smul]
  | cls P q =>
    obtain ⟨a, ha, n, l⟩ := Presented.links_free P.property p
    refine ⟨⟨a, ha⟩, q*n, fun T _ f h => ?_⟩
    obtain ⟨e⟩ := iso_free_of_links (P := P) l f h
    rw [map_rat_smul, cls_map, M.cls_iso e, cls_free, mul_smul, Nat.cast_smul_eq_nsmul]

lemma tau_lift (x : (M.ring.obj R).H 0) (p : PrimeSpectrum R) :
    ∃ a : R, a ∉ p.asIdeal ∧
      ∃ y, (M.ring.tau (Localization.Away a)).H 0 y =
        (M.ring.map (BG.toD a)).H 0 x := by
  obtain ⟨a, q, h⟩ := M.locally_scalar x p.asIdeal
  exact ⟨a, a.property, q • gen _, by
    rw [map_rat_smul, tau_gen, h _ _ (BG.toD_unit _)]⟩

lemma tau_qiso (stable : StableIso) (R : Type) [CommRing R] [IsLocalRing R] :
    (M.ring.tau R).Qiso := by
  intro i
  by_cases hi : i = 0
  · subst i
    exact ⟨M.tau_inj_zero _, M.ring.tau_surj_local M.tau_lift⟩
  exact M.tau_bijective stable R hi

end ExactKModel
end OAI.NumberTheory.Transcendence.MixedTate.KTheory
