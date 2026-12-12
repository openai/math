module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Et
public import OAI.NumberTheory.Transcendence.Deep.Artin.Cross
public import OAI.NumberTheory.Transcendence.Geo.PD.ProbeClass
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.AdicTrans

/-! # Comparison for cycle classes -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Transcendence

open MumfordTate

attribute [local irreducible] CxSh.god CxSh.Arrow.rg
attribute [local implicit_reducible] SFT.forget SFT.baseChangeFunctor

namespace Cell

variable {k : Type} [Field k] (X : Cell (SchFT k)) {s : k →+* ℂ}
    (hs : LandsIn s qbar) (p : ℕ) [Fact p.Prime] (i : ℤ) [ArtinKit]

attribute [local irreducible] Cx.Hom.H

variable {X} {Y : Cell (SchFT k)}

attribute [local irreducible] Cell.coh

lemma geomBETIsoZ_pullB (a : X ⟶ Y) (x) :
    X.geomBETIsoZ hs p i (pullB (Sp.pt s) ℤ_[p] i a x) =
      geomETZpull hs.lift p i a (Y.geomBETIsoZ hs p i x) := by
  rw [geomBETIsoZ_apply, geomBETIsoZ_apply,
    ← (Along.comm_bc _ a).pullB ℤ_[p] i (geom_pt hs), BETIsoZ_pullB]
  rfl

variable {i} {j : ℤ}

variable (X) in
lemma geomBETIsoZ_shiftB {d : ℤ} (e : d+j=i) (x) :
    X.geomBETIsoZ hs p j (X.shiftB (Sp.pt s) ℤ_[p] e x) =
      X.geomETZshift hs.lift p e ((X.shift d).geomBETIsoZ hs p i x) := by
  rw [geomBETIsoZ_apply, geomBETIsoZ_apply, geomETZshift_apply, ← Along.shiftB_pullB,
    BETIsoZ_shiftB, Along.shift_bc, Along.pullB_lcomp, BETIsoZ_pullB]

lemma geomBETIsoZ_δB (a : X ⟶ Y) (e : i+1=j) (x) :
    (cone a).geomBETIsoZ hs p j (δB (Sp.pt s) ℤ_[p] a e x) =
      geomETZδ hs.lift p a e (X.geomBETIsoZ hs p i x) := by
  obtain ⟨x, rfl⟩ := (X.shiftB (Sp.pt s) ℤ_[p] ((add_comm 1 i).trans e)).surjective x
  rw [geomBETIsoZ_shiftB, geomETZδ_shift, ← geomBETIsoZ_pullB, ← map_neg]
  exact congrArg _ (coneδ_HShift _ a e x)

open Deep

lemma single_geomBETIsoZ (V : SchFT k) (i : ℤ) (x) :
    single_geomETZ hs.lift p V i ((single V).geomBETIsoZ hs p i x) =
      Arch.BETIsoZ _ _ p i (Betti.pullH ℤ_[p] ((V.cart _).an (geom_pt hs)) i
        (singleB (Sp.pt s) ℤ_[p] i V x)) := by
  rw [← Along.singleB_pullB_cart, Arch.BETIsoZ_singleB, Along.singleCart_bc,
    Along.pullB_lcomp, BETIsoZ_pullB]
  have e := congrArg ATower.Hom.lim (singleEtTowerX_mapEtTowerX
    (SFT.baseChangeFunctor (Sp.map hs.lift)) (SFT.forget _) p i V)
  erw [ATower.Hom.comp_lim, ATower.Hom.comp_lim] at e
  have h := DFunLike.congr_fun e.symm ((single V).geomBETIsoZ hs p i x)
  rw [geomBETIsoZ_apply] at h ⊢
  exact h

end Cell

namespace EtCycle

open Cell Betti

variable {k : Type} [Field k] {s : k →+* ℂ} (hs : LandsIn s qbar)
  (p : ℕ) [Fact p.Prime] {X Y D E : SchFT k} {i j l : ℤ}

section

variable [ArtinKit]

def cmp (X : SchFT k) (i : ℤ) :
    cohom ℤ_[p] (X.pt (Sp.pt s)) i ≃ₗ[ℤ_[p]] H hs.lift p X i :=
  (singleB _ _ i X).symm.trans ((Cell.single X).geomBETIsoZ hs p i)

def cmpPair (a : D ⟶ X) (i : ℤ) :
    relCohom ℤ_[p] (a.an (Sp.pt s)) i ≃ₗ[ℤ_[p]] Pair hs.lift p a i :=
  (pairB _ _ i a).symm.trans ((Cell.pair a).geomBETIsoZ hs p i)

lemma cmp_singleB (i : ℤ) (x) :
    cmp hs p X i (singleB (Sp.pt s) ℤ_[p] i X x) = (Cell.single X).geomBETIsoZ hs p i x := by
  rw [cmp, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

lemma cmpPair_pairB (a : D ⟶ X) (i : ℤ) (x) :
    cmpPair hs p a i (pairB (Sp.pt s) ℤ_[p] i a x) = (Cell.pair a).geomBETIsoZ hs p i x := by
  rw [cmpPair, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

attribute [local irreducible] Cell.coh Cx.Hom.H

lemma cmp_pull (f : X ⟶ Y) (i : ℤ) (x) :
    cmp hs p X i (pullH ℤ_[p] (f.an (Sp.pt s)) i x) =
      pull hs.lift p f (cmp hs p Y i x) := by
  obtain ⟨x, rfl⟩ := (singleB (Sp.pt s) ℤ_[p] i Y).surjective x
  rw [← singleB_pullB, cmp_singleB, cmp_singleB, geomBETIsoZ_pullB]
  rfl

lemma cmp_square {a : D ⟶ X} {b : E ⟶ Y} {f : X ⟶ Y} {g : D ⟶ E}
    (h : a ≫ f = g ≫ b) (i : ℤ) (x) :
    cmpPair hs p a i (relPullH ℤ_[p] _ _ _ _ (SFT.an_comm (Sp.pt s) h) i x) =
      square hs.lift p h (cmpPair hs p b i x) := by
  obtain ⟨x, rfl⟩ := (pairB (Sp.pt s) ℤ_[p] i b).surjective x
  rw [← pairB_pullB (Sp.pt s) ℤ_[p] (w := h.symm), cmpPair_pairB, cmpPair_pairB, geomBETIsoZ_pullB]
  rfl

lemma cmp_test (f : X ⟶ Y) {Z : Closeds X.X} {W : Closeds Y.X} (h : f.preclosed W ≤ Z)
    (i : ℤ) (x) :
    cmpPair hs p _ i (f.pullSupp h x) =
      test hs.lift p f h (cmpPair hs p _ i x) :=
  cmp_square hs p (f.mapCompl_imm h).symm i x

lemma cmp_boundary (a : D ⟶ X) (h : i+1=j) (x) :
    cmpPair hs p a j (δH ℤ_[p] _ h x) =
      boundary hs.lift p a h (cmp hs p D i x) := by
  obtain ⟨x, rfl⟩ := (singleB (Sp.pt s) ℤ_[p] i D).surjective x
  rw [← pairB_δB, cmpPair_pairB, cmp_singleB, geomBETIsoZ_δB]
  rfl

lemma cmp_forget (a : D ⟶ X) (i : ℤ) (x) :
    cmp hs p X i (πH ℤ_[p] _ i x) =
      forgetPair hs.lift p a (cmpPair hs p a i x) := by
  obtain ⟨x, rfl⟩ := (pairB (Sp.pt s) ℤ_[p] i a).surjective x
  rw [πH_pairB, cmp_singleB, cmpPair_pairB, geomBETIsoZ_pullB]
  rfl

lemma raw_cmp (i : ℤ) (x) :
    single_geomETZ hs.lift p X i (cmp hs p X i x) =
      Arch.BETIsoZ _ _ p i (Betti.pullH ℤ_[p] ((X.cart _).an (geom_pt hs)) i x) := by
  obtain ⟨x, rfl⟩ := (singleB (Sp.pt s) ℤ_[p] i X).surjective x
  rw [cmp_singleB, single_geomBETIsoZ]

lemma cmp_cup (h : i+j=l) (x y) :
    cmp hs p X l (cupH h x y) = cup hs.lift p h (cmp hs p X i x) (cmp hs p X j y) := by
  apply (single_geomETZ hs.lift p X l).injective
  rw [raw_cup, raw_cmp, raw_cmp, raw_cmp, pullH_cupH, Arch.BETIsoZ_cupH]

lemma cmp_one :
    cmp hs p X 0 (constClass _ 1) = one hs.lift p X := by
  apply (single_geomETZ hs.lift p X 0).injective
  rw [raw_one, raw_cmp, pullH_constClass, Arch.BETIsoZ_constClass]
  rfl

/-! ### Kummer normalization -/

lemma absolute_kummer (ι : qbar →+* k) [IsAlgClosed k] (s : (Sp k).pt ℂ)
    (h : ∀ n : ℕ, s.toRingHom (ι (tateRoot (p^n))) = tateRoot (p^n)) :
    Arch.BETIsoZ (Gm k) s p 1 ((Gm.bettiEquiv s).symm 1) =
      Et.kummerZ ((Gm k).π ≫ Sp.map ι) p (Gm.coord k) := by
  let x := Gm.hbBasis s ℤ ()
  have e : (Gm.bettiEquiv s).symm (1 : ℤ_[p]) =
      singleB s ℤ_[p] 1 (Gm k) ((Cell.single (Gm k)).castB s 1 ℤ ℤ_[p] x) := by
    rw [show (Cell.single _).castB s 1 ℤ ℤ_[p] x = Gm.hbBasis s ℤ_[p] () from
      Gm.post_hbBasis s (algebraMap ℤ ℤ_[p]) ()]
    exact (Gm.bettiEquiv s).symm_apply_eq.mpr (Gm.hbEquiv_hbBasis s ()).symm
  rw [e, Arch.BETIsoZ_singleB, BETIsoZ_castB, Gm.BETZ_eq_kummerZ ι p s h,
    Gm.singleETZX_kummerZ]

lemma absolute_unit (s : (Sp qbar).pt ℂ) (h : s = Sp.pt (algebraMap qbar ℂ))
    {X : SchFT qbar} (u : Γ(X.X, ⊤)ˣ) :
    Arch.BETIsoZ X s p 1
      (pullH ℤ_[p] ((Gm.ofCoord u).an s) 1 ((Gm.bettiEquiv s).symm 1)) =
      Et.kummerZ X.π p u := by
  rw [Arch.BETIsoZ_pullH, absolute_kummer p (RingHom.id _) s,
    Et.pullZ_kummerZ, Sp.map_id, Category.comp_id, SFT.Hom.over, Gm.ofCoord_coord]
  intro
  rw [h, Sp.toRingHom_pt]; rfl

lemma cmp_kummer :
    cmp hs p (Gm k) 1 ((Gm.bettiEquiv (Sp.pt s)).symm 1) =
      kummer hs.lift p (Gm.coord k) := by
  apply (single_geomETZ hs.lift p (Gm k) 1).injective
  rw [raw_cmp, raw_kummer,
    ← absolute_unit p (Sp.pt (algebraMap qbar ℂ)) rfl]
  congr 1
  have e {k : Type} [Field k] (t : (Sp k).pt ℂ) :
      (Gm.bettiEquiv t).symm (1 : ℤ_[p]) =
        pullH ℤ_[p] (Gm.anHomeomorph t) 1 (windClass 1) :=
    Gm.bettiEquiv_symm_apply t 1
  rw [e, e, ← pullH_comp_apply, ← pullH_comp_apply]
  congr 2
  exact ContinuousMap.ext fun x => (Gm.ptEquiv_ofCoord_pt (((Gm k).cart _).hom.unitMap (Gm.coord k)) x).symm

/-! ### The projective line -/

open SFT PlineH

lemma square_bijective :
    Function.Bijective (square hs.lift p (i := 2) (pline_overlap_comm k)) := by
  have e :
      square hs.lift p (i := 2) (pline_overlap_comm k) ∘ cmpPair hs p _ 2 =
      cmpPair hs p _ 2 ∘ excise (Sp.pt s) ℤ_[p] 2 :=
    funext fun x => (cmp_square hs p (pline_overlap_comm k) 2 x).symm
  rw [← Function.Bijective.of_comp_iff _ (cmpPair hs p _ 2).bijective,
    e]
  exact (cmpPair hs p _ 2).bijective.comp (excise _ _ 2).bijective

lemma canonical_sq_bijective (s : k →+* qbar) :
    Function.Bijective (square s p (i := 2) (pline_overlap_comm k)) :=
  square_bijective (s := (algebraMap qbar ℂ).comp s)
    (fun a => (s a).prop) p

lemma isOrigin (s : k →+* qbar) : IsOrigin s p (origin s p) :=
  Classical.epsilon_spec ((canonical_sq_bijective p s).surjective _)

lemma origin_iff (s : k →+* qbar) (x) :
    IsOrigin s p x ↔ x = origin s p :=
  ⟨fun h => (canonical_sq_bijective p s).injective (h.trans (isOrigin p s).symm),
    fun h => h.symm ▸ isOrigin p s⟩

lemma cmp_generator :
    cmp hs p _ 2 (PlineH.generator (Sp.pt s) ℤ_[p] 1) =
      EtCycle.generator hs.lift p := by
  obtain ⟨x, hx⟩ := (cmpPair hs p _ 2).surjective (origin hs.lift p)
  have e : excise (Sp.pt s) ℤ_[p] 2 x =
      PlineH.boundary (Sp.pt s) ℤ_[p]
        ((loopEquiv (Sp.pt s) ℤ_[p]).symm 1) := by
    apply (cmpPair hs p _ 2).injective
    rw [excise_apply, cmp_square hs p (pline_overlap_comm k), hx]
    refine Eq.trans ?_ (cmp_boundary hs p (Gm.toA1 k) (show (1:ℤ)+1=2 from rfl)
      ((Gm.bettiEquiv (Sp.pt s)).symm 1)).symm
    rw [cmp_kummer]
    exact isOrigin p hs.lift
  rw [PlineH.generator, LinearEquiv.trans_apply, ofGm_of_boundary _ _ e,
    forgetSupport_apply, cmp_forget, hx]
  rfl

/-! ### Products -/

variable [Purity] [AnRegular]

lemma cmp_product (a : ℕ) :
    cmp hs p _ (2*a) (probeClass (Sp.pt s) ℤ_[p] a) =
      product hs.lift p a := by
  induction a with
  | zero =>
    rw [probeClass_zero, product_zero]
    exact cmp_one hs p
  | succ a ih =>
    rw [product_succ, probeClass_succ]
    change cmp hs p ((pline _).prod _) _ _ = _
    rw [cmp_cup, cmp_pull, cmp_pull, ih, cmp_generator]

lemma point_forget_unique (a : ℕ)
    (x : Supported hs.lift p (probe (Sp k) a) (probeSupport _ _) (2*a)) :
    forgetPair hs.lift p _ x = product hs.lift p a ↔
      x = cmpPair hs p _ _ ((thomPair_probeZero (Sp k) a).theta (Sp.pt s) ℤ_[p]) := by
  obtain ⟨x, rfl⟩ := (cmpPair hs p _ _).surjective x
  rw [← cmp_forget, ← cmp_product hs]
  exact (LinearEquiv.injective _).eq_iff.trans ((probe_injective _ _ _).eq_iff.trans
    (LinearEquiv.injective (cmpPair hs p _ _)).eq_iff.symm)

lemma cmp_point (a : ℕ) :
    cmpPair hs p _ _ ((thomPair_probeZero (Sp k) a).theta (Sp.pt s) ℤ_[p]) =
      point hs.lift p a :=
  have e : ∃ x : Supported hs.lift p (probe (Sp k) a) (probeSupport _ _) (2*a),
      forgetPair hs.lift p _ x = product hs.lift p a :=
    ⟨_, (point_forget_unique hs p a _).mpr rfl⟩
  ((point_forget_unique hs p a _).mp
    (Classical.epsilon_spec e)).symm

lemma point_iff (s : k →+* qbar) (a : ℕ)
    (x : Supported s p (probe (Sp k) a) (probeSupport _ _) (2*a)) :
    forgetPair s p _ x = product s p a ↔ x = point s p a :=
  have hs : LandsIn ((algebraMap qbar ℂ).comp s) qbar := fun t => (s t).prop
  (point_forget_unique hs p a x).trans (iff_of_eq (congrArg _ (cmp_point hs p a)))

/-! ### Classes -/

end

open SFT

variable {a : ℕ} {Z : Closeds X.X}

abbrev coeff (j : D ⟶ X) (i : ℤ) :=
  relPostH (j.an (Sp.pt s)) (algebraMap ℤ ℤ_[p]).toSemilinearMap i

lemma coeff_pullSupp (f : X ⟶ Y) {W : Closeds Y.X} (h : f.preclosed W ≤ Z) (x) :
    coeff (s := s) p _ i (f.pullSupp h x) = f.pullSupp h (coeff p _ i x) :=
  relPostH_relPullH ..

lemma coeff_pairB (j : D ⟶ X) (x) :
    coeff p j i (pairB (Sp.pt s) ℤ i j x) =
      pairB _ ℤ_[p] i j ((Cell.pair j).castB _ i ℤ ℤ_[p] x) :=
  (pairS_postS _ _ j (algebraMap ℤ ℤ_[p]).toAddMonoidHom x).symm

section
variable [Purity] [AnRegular] [ArtinKit] [CycleBettiBase] [Smooth X.π]

set_option maxHeartbeats 1000000 in
lemma cmp_class_iff (c : X.Cycles a) (hz : X.CodimGE a Z) (x) :
    c.IsEtClass hs.lift p Z x ↔ x = cmpPair hs p _ _ (coeff p _ _ (c.bettiClass s Z)) := by
  have h : c.IsEtClass hs.lift p Z (cmpPair hs p _ _ (coeff p _ _ (c.bettiClass s Z))) := by
    intro t
    rw [← cmp_test, ← coeff_pullSupp, c.probe_bettiClass s hz t (thomPair_probeZero _ _),
      map_zsmul, coeff_pullSupp]
    rw [show coeff p _ _ _ = _ from
      (thomPair_probeZero (Sp k) a).relPostH_theta (Sp.pt s) (algebraMap ℤ ℤ_[p]),
      map_zsmul, cmp_test, cmp_point]
  refine ⟨?_, fun e => e.symm ▸ h⟩
  obtain ⟨x, rfl⟩ := (cmpPair hs p _ _).surjective x
  intro h'
  refine congrArg _ (ProbeDetect.ext hz fun t => (cmpPair hs p _ _).injective ?_)
  rw [cmp_test, cmp_test, h' t, h t]

lemma cmp_class (c : X.Cycles a) (hz : X.CodimGE a Z) :
    cmpPair hs p _ _ (coeff p _ _ (c.bettiClass s Z)) = c.etClass hs.lift p Z :=
  ((cmp_class_iff hs p c hz _).mp
    (Classical.epsilon_spec ⟨_, (cmp_class_iff hs p c hz _).mpr rfl⟩)).symm

lemma class_iff (s : k →+* qbar) (c : X.Cycles a) (hz : X.CodimGE a Z) (x) :
    c.IsEtClass s p Z x ↔ x = c.etClass s p Z :=
  have hs : LandsIn ((algebraMap qbar ℂ).comp s) qbar := fun t => (s t).prop
  (cmp_class_iff hs p c hz x).trans (iff_of_eq (congrArg _ (cmp_class hs p c hz)))

lemma compare (c : X.Cycles a) (hz : X.CodimGE a Z) :
    (Cell.pair (X.complImm Z)).geomBETZ hs p (2*a)
      ((pairB (Sp.pt s) ℤ (2*a) _).symm (c.bettiClass s Z)) = c.etClass hs.lift p Z := by
  rw [← cmp_class hs p c hz]
  obtain ⟨y,hy⟩ := (pairB (Sp.pt s) ℤ (2*a) (X.complImm Z)).surjective (c.bettiClass s Z)
  rw [← hy, LinearEquiv.symm_apply_apply, coeff_pairB, cmpPair_pairB, geomBETIsoZ_castB]

end

end EtCycle

/-! ## Transport -/

namespace EtCycle

open Cell SFT Arith.Local

attribute [local irreducible] Cell.coh Cx.Hom.H

variable {k : Type} [Field k] {s t : k →+* qbar}
    (p : ℕ) [Fact p.Prime] (σ : GQ) (h : ∀ x, σ (s x) = t x)
    {X Y D E : SchFT k} {i j l : ℤ} {a : ℕ} {Z : Closeds X.X}

def T (a : ℕ) {C : Cell (SchFT k)} :
    C.geomETZ s p i →ₗ[ℤ_[p]] C.geomETZ t p i :=
  (cycQ p σ).val ^ a • C.geomETZconj σ h p i

lemma T_pullCore (a : ℕ) {C D : Cell (SchFT k)} (f : C ⟶ D) (x) :
    T p σ h a (geomETZpull s p i f x) =
      geomETZpull t p i f (T p σ h a x) := by
  simp [T, geomETZpull_conj]

lemma T_pull (a : ℕ) (f : X ⟶ Y) (x : H s p Y i) :
    T p σ h a (pull s p f x) = pull t p f (T p σ h a x) :=
  T_pullCore ..

lemma T_forget (a : ℕ) (d : D ⟶ X) (x : Pair s p d i) :
    T p σ h a (forgetPair s p d x) = forgetPair t p d (T p σ h a x) :=
  T_pullCore ..

lemma T_square (a : ℕ) {d : D ⟶ X} {e : E ⟶ Y} {f : X ⟶ Y} {g : D ⟶ E}
    (w : d ≫ f = g ≫ e) (x : Pair s p e i) :
    T p σ h a (square s p w x) = square t p w (T p σ h a x) :=
  T_pullCore ..

lemma T_test (a : ℕ) {W : Closeds Y.X} (f : X ⟶ Y) (g : f.preclosed W ≤ Z)
    (x : Supported s p Y W i) :
    T p σ h a (test s p f g x) = test t p f g (T p σ h a x) :=
  T_square ..

lemma T_boundary (a : ℕ) (d : D ⟶ X) (e : i+1=j) (x) :
    T p σ h a (boundary s p d e x) = boundary t p d e (T p σ h a x) := by
  simp [T, boundary, geomETZδ_conj]

lemma raw_T (a : ℕ) (x : H s p X i) :
    single_geomETZ t p X i (T p σ h a x) =
      (cycQ p σ).val ^ a •
        Et.pullZ p i (geomCart σ h X).hom (single_geomETZ s p X i x) := by
  rw [T, LinearMap.smul_apply, map_smul, single_geomETZ_conj]

lemma T_one :
    T p σ h 0 (one s p X) = one t p X := by
  apply (single_geomETZ t p X 0).injective
  rw [raw_T, raw_one, raw_one, pow_zero, one_smul]
  exact Et.pullTower_oneZ ..

lemma T_cup (a b : ℕ) (e : i+j=l) (x : H s p X i) (y) :
    T p σ h (a+b) (cup s p e x y) =
      cup t p e (T p σ h a x) (T p σ h b y) := by
  apply (single_geomETZ t p X l).injective
  rw [raw_T, raw_cup, raw_cup, raw_T, raw_T, map_smul, map_smul, LinearMap.smul_apply,
    smul_smul, pow_add, mul_comm]
  exact congrArg _ ((Et.pullTower_cupTower p (geomCart σ h X).hom e).lim _ _)

lemma T_kummer (u : Γ(X.X, ⊤)ˣ) :
    T p σ h 1 (kummer s p u) = kummer t p u := by
  apply (single_geomETZ t p X 1).injective
  rw [raw_T, raw_kummer, raw_kummer, pow_one,
    Et.pullZ_kummerZ, ← Scheme.Hom.comp_unitMap, geomCart_fac, Cart.over,
    Et.kummerZ_twist]

variable [ArtinKit]

lemma T_origin :
    T p σ h 1 (origin s p) = origin t p := by
  rw [← origin_iff, IsOrigin, ← T_square, isOrigin p s]
  change T p σ h 1 (boundary s p _ (show (1:ℤ)+1=2 from rfl) _) = _
  rw [T_boundary, T_kummer]

lemma T_generator :
    T p σ h 1 (generator s p) = generator t p := by
  rw [generator, T_forget, T_origin]
  rfl

lemma T_product (a : ℕ) :
    T p σ h a (product s p a) = product t p a := by
  induction a with
  | zero => rw [product_zero, product_zero]; exact T_one p σ h
  | succ a ih =>
    rw [product_succ, product_succ, show T p σ h (a+1) = (_ : _ →ₗ[ℤ_[p]] _) from
      congrArg (fun n => T p σ h n) (add_comm a 1)]
    change T p σ h _ (cup (X := (pline _).prod _) _ _ _ _ _) = _
    rw [T_cup, T_pull, T_pull, T_generator, ih]

variable [Betti.Purity] [Betti.AnRegular]

lemma T_point (a : ℕ) :
    T p σ h a (point s p a) = point t p a := by
  rw [← point_iff, ← T_forget, (point_iff ..).mpr rfl, T_product]

lemma T_class [CycleBettiBase] [Smooth X.π] (c : X.Cycles a) (hz : X.CodimGE a Z) :
    T p σ h a (c.etClass s p Z) = c.etClass t p Z := by
  rw [← class_iff p t c hz]
  intro w
  rw [← T_test, (class_iff p s c hz _).mpr rfl w, map_zsmul, T_test, T_point]

end EtCycle

theorem CycleEtKit.assemblyStep [ArtinKit] [Betti.Purity] [Betti.AnRegular]
    [CycleBettiBase] : CycleEtKit where
  origin_iff s p _ _ := EtCycle.origin_iff p s _
  point_iff s p _ _ _ := EtCycle.point_iff p s _ _
  class_iff c s p _ _ hz x := EtCycle.class_iff p s c hz x
  compare c _ hs p _ _ hz := EtCycle.compare hs p c hz
  transport c _ _ σ h p _ _ hz := EtCycle.T_class p σ h c hz

end OAI.NumberTheory.Transcendence
