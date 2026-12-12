module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.ESpecialize
public import OAI.NumberTheory.Transcendence.Modularity.LLC.ESpec
import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob
import OAI.NumberTheory.Transcendence.Deep.Et.OneTorsion


@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Residue

open AtTrait Arith Arith.Local OAI.NumberTheory.Transcendence.Modularity.LLC.Fiber OLGeo

variable {p q : Nat.Primes} {n : ℕ}

abbrev finAmbient (p q : Nat.Primes) (χ : ℤ_[p] →+* ZMod n) :
    MazurAmbient (ZMod n) q where
  V := G q n
  pull := mv
  gal m σ := χ (cycQ p (loc q σ)).val • pull n (gal (X m) (Qpbar q) σ)

section

variable (p q) (χ : ℤ_[p] →+* ZMod n)

lemma inertia_iff (hp : q ≠ p) {m} (x : G q n m) :
    (∀ g ∈ inertia q, (finAmbient p q χ).gal m g x = x) ↔ Inert x :=
  forall₂_congr fun g hg => by
    have h : cycQ p (loc q g) = 1 :=
      cycQ_inertia _ hg (fun e => hp (Subtype.ext e))
    simp [finAmbient,h]

lemma fin_fixed (hp : q ≠ p) {m} (x : G q n m) :
    (finAmbient p q χ).Fixed x ↔ Inert x ∧ IWfix x := by
  rw [← inertia_iff p q χ hp]
  constructor
  · intro h
    exact ⟨h.inertia, fun a ha => h.iw a.val ha⟩
  · rintro ⟨hi,hw⟩
    exact ⟨hi,fun a ha => hw ⟨a,GLq.K0_le _ _ ha⟩ ha⟩

lemma fin_frob (hp : q ≠ p) {m} (x : G q n m) :
    (finAmbient p q χ).gal m (Frob q) x =
      q.val • pull n (gal _ _ (Frob q)) x := by
  change χ (cycQ p (FrobQ q)).val • pull n (gal _ _ (Frob q)) x = _
  rw [cycQ_FrobQ hp, map_natCast, Nat.cast_smul_eq_nsmul]

end

section Fricke

variable {m l : Lvl}

open Et.SchPair

lemma swap_plus {g g'} (h : Dom m l g) (h' : Dom m l g') (x y : Rel q n m)
    (P : OLm q l → Prop)
    (f : ∀ s ∈ O q l, label (specialMove q h s) = 1 ↔ P (label s))
    (f' : ∀ s ∈ O q l, label (specialMove q h' s) = 1 ↔ ¬ P (label s))
    (e : rmv h x = rmv h' y) :
    rmv h (plus x) + rmv h' (plus y) = rmv h x := by
  refine sub_eq_zero.mp (detect_parts _ (fun a => ?_))
  rw [map_sub, map_add, sub_eq_zero]
  by_cases ha : P a
  · have pos : part a (rmv h (plus x)) = part a (rmv h x) :=
      Hom.cut_pull_cut_of _ (pmv q h) (piece a) (piece 1)
        (fun s hs hm => ⟨hm,(f s hs.1).mpr (hs.2.symm ▸ ha)⟩) _ _
    have neg : part a (rmv h' (plus y)) = 0 :=
      Hom.cut_pull_cut_disjoint _ (pmv q h') (piece a) (piece 1)
        (fun s hs hm => (f' s hs.1).mp hm.2 (hs.2.symm ▸ ha)) _ _
    rw [pos,neg,add_zero]
  · have pos : part a (rmv h' (plus y)) = part a (rmv h' y) :=
      Hom.cut_pull_cut_of _ (pmv q h') (piece a) (piece 1)
        (fun s hs hm => ⟨hm,(f' s hs.1).mpr (hs.2.symm ▸ ha)⟩) _ _
    have neg : part a (rmv h (plus x)) = 0 :=
      Hom.cut_pull_cut_disjoint _ (pmv q h) (piece a) (piece 1)
        (fun s hs hm => ha (hs.2 ▸ (f s hs.1).mp hm.2)) _ _
    rw [pos,neg,e,zero_add]

variable [Strata] (hm : Safe q m)
include hm

lemma ss_frob (e : m ≤ l) (hd : m.depth q < l.depth q) (x : SS q l) :
    (x.move (Scaled.single_fricke e hd).dom).gal (Frob q) = x.move (.one e) := by
  rw [frob_move_fricke hm e hd, ← gMap_frob_kBar (isGeoFrob_Frob q)]
  have h (y : SS q m) : y.map (gMap _ (Frob q)) = y.gal (Frob q)⁻¹ := by
    rw [SS.gal, inv_inv]
  rw [h, ← SS.gal_mul, inv_mul_cancel, SS.gal_one]

variable [EtIntegralBC.{0}]

lemma swap_bd (e : m ≤ l) (hd : m.depth q < l.depth q)
    (hd1 : m.depth q = 1) (f : SS q m → ZMod n) :
    rmv (.one e) (plus (bd f)) +
      rmv (Scaled.single_fricke e hd).dom (rgal (Frob q) (plus (bd f))) =
      rmv (.one e) (bd f) := by
  rw [← plus_gal]
  refine swap_plus _ _ _ _ (fun a => OL.reduce hd.le a = 1) ?_ ?_ ?_
  · intro s _
    rw [label_move_of_one hm (.one e) rfl]
  · intro s hs
    rw [label_move_fricke hm e hd hd1 hs, label_move_of_one hm (.one e) rfl]
  · rw [rgal_bd,rmv_bd,rmv_bd]
    exact congrArg _ (funext fun x => (congrArg f (ss_frob hm e hd x)).symm)

end Fricke

/-! ## The two-piece description -/

variable {n' : ℕ}

section

variable (m : DLvl q 1)

abbrev Inputs (n) := Fin 2 → Rel q n m.low

abbrev liftLow : Rel q n m.low →ₗ[ZMod n] Rel q n m := rmv (.one m.low_le)

def fuse : Inputs m n →ₗ[ZMod n] Rel q n m :=
  let u (i : Fin 2) : Inputs m n →ₗ[ZMod n] Rel q n m :=
    liftLow m ∘ₗ LinearMap.proj i
  u 1 + plus ∘ₗ (u 0 - u 1)

lemma fuse_apply (x : Inputs m n) :
    fuse m x =
      liftLow m (x 1) + plus (liftLow m (x 0) - liftLow m (x 1)) := rfl

lemma fuse_const (y : Rel q n m.low) : fuse m (fun _ => y) = liftLow m y := by
  rw [fuse_apply, sub_self, map_zero, add_zero]

lemma fuse_post (φ : ZMod n →+ ZMod n') (x : Inputs m n) :
    fuse m (fun i => rpost φ (x i)) = rpost φ (fuse m x) := by
  simp only [fuse_apply, map_add, rpost_plus, map_sub, liftLow, rpost_rmv]

variable {m} {l : DLvl q 1} {g : GLAd}

lemma rmv_raise (h : Dom m l g) (hk : g q ∈ GLq.K q) (x : Rel q n m.low) :
    rmv h (liftLow m x) = liftLow l (rmv (h.low hk) x) := by

  have e : (pmv q h).trans (pmv q (.one m.low_le)) =
      (pmv q (.one l.low_le)).trans (pmv q (h.low hk)) := by
    apply Et.SchPair.Hom.ext
    simp only [Et.SchPair.Hom.trans_map,pmv,specialMove,← xmap_comp,move_comp]
    exact congrArg _ (move_congr ((mul_one g).trans (one_mul g).symm))
  unfold liftLow rmv
  rw [← LinearMap.comp_apply, ← Et.SchPair.Hom.pull_trans, e, Et.SchPair.Hom.pull_trans]
  rfl

variable [Strata]

lemma fuse_mv (h : Dom m l g) (hg : g q = 1) (x : Inputs m n) :
    fuse l (fun i => rmv (h.low (hg.symm ▸ one_mem _)) (x i)) =
      rmv h (fuse m x) := by
  rw [fuse_apply, fuse_apply, map_add, ← plus_rmv m.safe h hg (by simp), map_sub (rmv h),
    rmv_raise h (hg.symm ▸ one_mem _), rmv_raise h (hg.symm ▸ one_mem _)]

end

variable [EtProperBaseChange.{0}] [NeZero n]

lemma proj_rpost [NeZero n'] {m} (φ : ZMod n →+ ZMod n') (x : Rel q n m) :
    proj (rpost φ x) = post φ (proj x) := by
  rw [proj, LinearMap.comp_apply, down_rpost]
  exact (post_spec ..).symm

lemma proj_rgal {m} (σ : GQp q) (x : Rel q n m) :
    proj (rgal σ x) = pull n (gal _ _ σ) (proj x) := by
  rw [proj, LinearMap.comp_apply, down_rgal]
  exact spec_gal ..

variable (m : DLvl q 1)

abbrev Logo (n : ℕ) := G q n m × (Fin 2 → G q n m.low)

def rel : Submodule (ZMod n) (Logo m n) :=
  (LinearMap.prod (proj ∘ₗ fuse m) (LinearMap.pi (fun i => proj ∘ₗ LinearMap.proj i))).range

lemma rel_mem {x y} : (x,y) ∈ rel (n := n) m ↔
    ∃ u : Inputs m n, proj (fuse m u) = x ∧ (fun i => proj (u i)) = y :=
  exists_congr fun _ => Prod.ext_iff

variable {m} {l : DLvl q 1} {g : GLAd}

lemma rel_post [NeZero n'] (φ : ZMod n →+ ZMod n') {x y}
    (h : (x,y) ∈ rel m) :
    (post φ x, fun i => post φ (y i)) ∈ rel m := by
  obtain ⟨u,rfl,rfl⟩ := (rel_mem _).mp h
  exact (rel_mem _).mpr ⟨fun i => rpost φ (u i),
    by rw [fuse_post, proj_rpost], funext fun _ => proj_rpost ..⟩

lemma rel_mv [Strata] (h : Dom m l g) (hg : g q = 1) {x y}
    (hr : (x,y) ∈ rel (n := n) m) :
    (mv h x, fun i => mv (h.low (hg.symm ▸ one_mem _)) (y i)) ∈ rel l := by
  obtain ⟨u,rfl,rfl⟩ := (rel_mem _).mp hr
  exact (rel_mem _).mpr ⟨fun i => rmv (h.low (hg.symm ▸ one_mem _)) (u i),
    by rw [fuse_mv h hg, proj_rmv], funext fun _ => proj_rmv ..⟩

variable [EtIntegralBC.{0}]

/-- Graph classes. -/
def cl (m : DLvl q 1) : (SS q m → ZMod n) →ₗ[ZMod n] G q n m :=
  proj ∘ₗ plus ∘ₗ bd

lemma cl_apply (f : SS q m → ZMod n) : cl m f = proj (plus (bd f)) := rfl

lemma cl_post [NeZero n'] (φ : ZMod n →+ ZMod n') (f) :
    post φ (cl m f) = cl m (fun x => φ (f x)) := by
  rw [cl_apply, cl_apply, ← proj_rpost, rpost_plus, rpost_bd]

variable [Strata]

lemma cl_mv (h : Dom m l g) (hg : g q = 1) (f : SS q m → ZMod n) :
    mv h (cl m f) = cl l (fun x => f (x.move h)) := by
  rw [cl_apply, cl_apply, ← proj_rmv,
    ← plus_rmv m.safe h hg (by simp), rmv_bd]

lemma cl_frob (hp : q ≠ p) (χ : ℤ_[p] →+* ZMod n) (f : SS q m → ZMod n) :
    mv (m.dom_fricke one_lt_two).inv ((finAmbient p q χ).gal m (Frob q) (cl m f)) =
      -(q.val • mv (.one (m.le_setDepth one_lt_two.le)) (cl m f)) := by
  have e := m.le_setDepth one_lt_two.le
  have hd : m.lvl.depth q < (m.setDepth 2).lvl.depth q := by simp
  have h := congrArg proj (swap_bd m.safe e hd m.depth f)
  rw [map_add, proj_rmv, proj_rmv, proj_rmv, proj_rgal, proj_bd, map_zero] at h
  rw [fin_frob p q χ hp, map_nsmul, ← smul_neg, cl_apply]
  have k := (Scaled.single_fricke e hd).dom
  suffices mv (n := n) (q := q) (m.dom_fricke one_lt_two).inv = mv k by
    rw [this, eq_neg_of_add_eq_zero_right h]
  unfold mv
  rw [move_congr (hh := k) (map_inv ..).symm]

variable [Moves]

lemma graph_rep (f : SS q m → ZMod n) :
    ∃ u : Inputs m n, proj (fuse m u) = cl m f ∧ (fun i => proj (u i)) = 0 ∧
      u 1 = 0 ∧ liftLow m (u 0) = bd f := by
  obtain ⟨t,ht⟩ := bd_low m.safe f
  refine ⟨![bd t, 0], ?_, ?_, rfl, ht⟩
  · rw [fuse_apply, cl_apply]
    change liftLow m (bd t) = _ at ht
    rw [← ht]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, sub_zero, zero_add]
  · funext i
    fin_cases i
    · exact proj_bd t
    · exact map_zero _

lemma rel_cl (f : SS q m → ZMod n) : (cl m f, 0) ∈ rel m := by
  obtain ⟨u,ha,hb,-⟩ := graph_rep f
  exact (rel_mem _).mpr ⟨u,ha,hb⟩

variable [Model] [EtLocalBC.{0}]

lemma proj_fuse_zero (u : Inputs m n) (h : proj (fuse m u) = 0) :
    ∃ t, u = fun _ => bd t := by
  obtain ⟨f,hf⟩ := proj_zero m.safe _ h
  obtain ⟨t,ht⟩ := bd_low m.safe f
  have inj : Function.Injective (fuse (n := n) m) :=
    (relDouble n m.safe m.depth).paste_injective
  exact ⟨t, inj (((fuse_const m _).trans ht).trans hf).symm⟩

lemma rel_unique {y} (h : (0,y) ∈ rel (n := n) m) : y = 0 := by
  obtain ⟨u,hu,rfl⟩ := (rel_mem _).mp h
  obtain ⟨t,rfl⟩ := proj_fuse_zero u hu
  exact funext fun _ => proj_bd t

lemma cl_zero (f : SS q m → ZMod n) (hf : cl m f = 0) : bd f = 0 := by
  obtain ⟨u,e,-,h1,h0⟩ := graph_rep f
  obtain ⟨t,rfl⟩ := proj_fuse_zero u (e.trans hf)
  rw [← h0,h1,map_zero]

omit [Moves] in
lemma rel_kernel {x} (h : (x,0) ∈ rel (n := n) m) :
    ∃ f, x = cl m f := by
  obtain ⟨u,rfl,e⟩ := (rel_mem _).mp h
  have hz (i) : proj (liftLow m (u i)) = 0 := by
    rw [liftLow, proj_rmv, show proj (u i) = 0 from congrFun e i, map_zero]
  obtain ⟨f,hf⟩ := proj_zero m.safe (liftLow m (u 0) - liftLow m (u 1))
    (by rw [map_sub,hz,hz,sub_self])
  exact ⟨f, by rw [cl_apply,fuse_apply,map_add,hz,zero_add,hf]⟩

/-- Domain: Iwahori fixed, in the specialization image. -/
lemma dom_iff (x : G q n m) :
    (∃ y, (x,y) ∈ rel m) ↔ IWfix x ∧ x ∈ sp.range := by
  have D := relDouble n m.safe m.depth
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨u,rfl,rfl⟩ := (rel_mem _).mp hy
    refine ⟨fun k hk => ?_, ⟨down (fuse m u),rfl⟩⟩
    rw [← proj_rmv]
    exact congrArg proj (D.paste_fixed u k hk)
  · rintro ⟨hi,v,rfl⟩
    obtain ⟨r,rfl⟩ := down_surj v
    have h : ∀ k ∈ IW q, rotR k r - r ∈ Set.range (liftLow m) := by
      intro k hk
      obtain ⟨f,hf⟩ := proj_zero m.safe (rotR k r - r) (by
        change IWfix (proj r) at hi
        rw [map_sub, rotR, proj_rmv, hi k hk, sub_self])
      obtain ⟨t,ht⟩ := bd_low m.safe f
      exact ⟨bd t,ht.trans hf⟩
    obtain ⟨u,e⟩ : ∃ u, fuse m u = r := D.decompose r h
    subst r
    exact ⟨_, (rel_mem _).mpr ⟨u,rfl,rfl⟩⟩

variable (hp : q ≠ p) (χ : ℤ_[p] →+* ZMod n)

include hp

lemma rel_fixed {x y} (h : (x,y) ∈ rel m) : (finAmbient p q χ).Fixed x := by
  obtain ⟨hi,v,rfl⟩ := (dom_iff _).mp ⟨y,h⟩
  exact (fin_fixed p q χ hp _).mpr ⟨inert_spec _,hi⟩

/-- The graph-class package at finite coefficients. -/
def finiteGraph : GraphData (finAmbient p q χ) where
  cl := cl
  fixed f := rel_fixed hp χ (rel_cl f)
  pull := cl_mv
  kernel h ha f hf x := bd_volume (cl_zero f hf) _ _ (by
    rw [SS.pt_move, SS.pt_move, vol_move, vol_move, ha,map_one])

/-- The Mazur equation at finite coefficients. -/
def finiteData (hn : ¬ q.val ∣ n) : MazurData (finAmbient p q χ) where
  graph := rel
  unique := rel_unique
  fixed_graph := rel_fixed hp χ
  pull_graph := rel_mv
  fricke_graph h := by
    obtain ⟨f,rfl⟩ := rel_kernel h
    exact cl_frob hp χ f
  reflects_graph {m l} h _ _ hx hr := by
    obtain ⟨hin,hi⟩ := (fin_fixed p q χ hp _).mp hx
    exact (dom_iff _).mpr ⟨hi, reflects_sp m.safe m.depth hn _ hin hi h l.depth
      ((dom_iff _).mp ⟨_,hr⟩).2⟩

  variation_graph {m l g} h hg ha _ hx := by
    obtain ⟨hin,hi⟩ := (fin_fixed p q χ hp _).mp hx
    exact (dom_iff _).mpr ⟨(hi.away h hg).sub (hi.away (.one h.le) rfl),
      variation_sp m.safe m.depth hn _ hin hi h (by simp) hg ha⟩

end OAI.NumberTheory.Transcendence.Modularity.LLC.Residue

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

/-- Transport to an isomorphic ambient situation. -/
def MazurAmbient.Extension.ofEquiv {k : Type*} [Field k] {q : Nat.Primes}
    {A : MazurAmbient k q} {B : MazurAmbient k q} (f : ∀ m, A.V m ≃ₗ[k] B.V m)
    (hp : ∀ {m n g} (h : Dom m n g) (x), B.pull h (f m x) = f n (A.pull h x))
    (hg : ∀ m g x, B.gal m g (f m x) = f m (A.gal m g x)) :
    A.Extension B where
  f m := (f m).toLinearMap
  pull := hp
  gal := hg
  span m := top_unique fun x _ => Submodule.subset_span ((f m).surjective x)
  detect m {n c} hc x h i := by
    apply (f m).injective
    rw [map_zero]
    refine (Module.forall_dual_apply_eq_zero_iff k _).mp (fun l => ?_)
    change ∑ j, c j • f m (x j) = 0 at h
    apply_fun l at h
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h
    refine Fintype.linearIndependent_iff.mp hc (fun j => l (f m (x j))) ?_ i
    simpa only [smul_eq_mul, mul_comm] using h

namespace Residue

open AtTrait Arith Arith.Local OAI.NumberTheory.Transcendence.Modularity.LLC.Fiber

variable {p : Nat.Primes} (q : Nat.Primes) {P : GalPat p}
variable (C : P.Cmp)
variable [EtProperBaseChange.{0}]

def globalModEquiv (m : Lvl) :
    (mazurPar (ZMod p) P.mod q).V m ≃ₗ[ZMod p] G q p m :=
  (C.mod m).symm.trans (LinearEquiv.ofBijective (pull p (bmap _ (embed q)))
    (bmap_bijective ..))

lemma globalModEquiv_pull {m l g} (h : Dom m l g) (x) :
    globalModEquiv q C l ((mazurPar _ P.mod q).pull h x) =
      mv h (globalModEquiv q C m x) := by
  change pull _ _ ((C.mod _).symm (Pat.Par.pull _ h.2 x)) =
    pull _ _ (pull _ _ ((C.mod _).symm x))

  rw [C.mod_symm_pull h, ← pull_comp, xmap_bmap, ← bmap_xmap, pull_comp]
  rfl

lemma globalModEquiv_gal (m σ x) :
    globalModEquiv q C m ((mazurPar _ P.mod q).gal m σ x) =
      (finAmbient p q PadicInt.toZMod).gal m σ (globalModEquiv q C m x) := by
  change pull _ _ ((C.mod _).symm (P.mod _ _ _)) =
    PadicInt.toZMod (cycQ p _).val • pull p (gal _ (Qpbar q) σ) (pull _ _ ((C.mod _).symm x))
  rw [C.mod_symm_gal, map_smul, ← pull_comp, gal_embed, pull_comp]
  rfl

def globalModExt :
    (finAmbient p q PadicInt.toZMod).Extension (mazurPar _ P.mod q) :=
  .ofEquiv (fun m => (globalModEquiv q C m).symm)
    (fun {m l g} h x => by
      apply (globalModEquiv q C l).injective
      rw [globalModEquiv_pull q C h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
    (fun m σ x => by
      apply (globalModEquiv q C m).injective
      rw [globalModEquiv_gal, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])

omit [EtProperBaseChange] in
lemma not_dvd_of_ne (h : q ≠ p) : ¬ q.val ∣ p.val :=
  fun e => h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp e))

variable [EtIntegralBC.{0}] [Strata] [Moves] [Model] [EtLocalBC.{0}]

/-- The mod-p Mazur equation in parabolic guise. -/
def parMazur (hp : q ≠ p) : MazurData (mazurPar _ P.mod q) :=
  (finiteData hp _ (not_dvd_of_ne q hp)).extend (globalModExt q C)

end Residue
end OAI.NumberTheory.Transcendence.Modularity.LLC

/-! ## Extension of graph classes -/

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Residue.GraphData

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

open Classical

section

variable (R S) {ι : Type*}

def changeCoeffs : (ι → R) →ₛₗ[algebraMap R S] (ι → S) where
  toFun f i := algebraMap R S (f i)
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' _ _ := funext fun _ => map_mul ..

abbrev single (i : ι) : ι → R := Pi.single i 1

lemma change_single (i : ι) :
    changeCoeffs R S (single R i) = single S i := by
  ext j
  change algebraMap R S (single R i j) = single S i j
  rw [single,single,Pi.single_apply,Pi.single_apply]; split <;> simp

lemma sum_single [Fintype ι] (f : ι → R) :
    (∑ i, f i • single R i) = f := by
  ext i
  simp [Finset.sum_apply, single, Pi.single_apply]

lemma span [Finite ι] (f : ι → S) :
    f ∈ Submodule.span S (Set.range (changeCoeffs R S)) := by
  let := Fintype.ofFinite ι
  rw [← sum_single S f]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, change_single ..⟩))

end

variable {q : Nat.Primes} {A : MazurAmbient R q} {B : MazurAmbient S q}
    (D : GraphData A) (e : A.Extension B)

def clExt (m : DLvl q 1) : (SS q m → S) →ₗ[S] B.V m :=
  let := Fintype.ofFinite (SS q m)
  { toFun := fun f => ∑ i, f i • e.f m (D.cl m (single R i))
    map_add' := fun _ _ => by simp [add_smul,Finset.sum_add_distrib]
    map_smul' := fun _ _ => by simp [Finset.smul_sum,smul_smul] }

lemma clExt_change (m : DLvl q 1) (u) :
    D.clExt e m (changeCoeffs R S u) = e.f m (D.cl m u) := by
  let := Fintype.ofFinite (SS q m)
  conv_rhs => rw [← sum_single R u]
  simp only [map_sum, map_smul, (e.f m).map_smulₛₗ]
  rfl

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.IsTorsionFree R S]

def extend : GraphData B where
  cl := D.clExt e
  fixed {m} f := by
    obtain ⟨n,c,u,hc,rfl⟩ := MazurData.independent_expansion _ (span R S f)
    simp only [map_sum,map_smul,D.clExt_change]
    exact (e.fixed_sum_iff m hc _).mpr (fun _ => D.fixed _)

  pull {m l g} h hg f := by
    obtain ⟨n,c,u,hc,rfl⟩ := MazurData.independent_expansion _ (span R S f)
    have eq : (fun x : SS q l => (∑ i, c i • changeCoeffs R S (u i)) (x.move h)) =
        ∑ i, c i • changeCoeffs R S (fun x => u i (x.move h)) := by
      funext x
      rw [Finset.sum_apply, Finset.sum_apply]
      rfl
    rw [eq]
    simp only [map_sum,map_smul,D.clExt_change,e.pull,D.pull h hg]
  kernel {m l g} h ha f hf x := by
    obtain ⟨n,c,u,hc,rfl⟩ := MazurData.independent_expansion _ (span R S f)
    simp only [map_sum,map_smul,D.clExt_change] at hf
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun r => c i • algebraMap R S r)
      (D.kernel h ha _ (e.detect _ hc _ hf i) x)

end OAI.NumberTheory.Transcendence.Modularity.LLC.Residue.GraphData

/-! ## Trial bound and char-zero consequence -/

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Residue

open Arith Arith.Local

variable {q : Nat.Primes} {R : Type*} [CommRing R]

def TrialLaw (A : MazurAmbient R q) : Prop :=
  ∀ (m : Lvl), Safe q m → ∀ (N : ℕ) (x : A.V m),
    (∀ σ ∈ inertia q, A.gal m σ x = x) →
    (∀ g, ∑ i ∈ Finset.range N, A.pull (domK m (up q ^ i * g)) x = 0) →
    charge q m N • x = 0

lemma trialLaw_fin [EtIntegralBC.{0}] [Strata] [Model] [EtProperBaseChange.{0}]
    [EtLocalBC.{0}] {n} [NeZero n] {p : Nat.Primes}
    (hp : q ≠ p) (χ : ℤ_[p] →+* ZMod n) (hn : ¬ q.val ∣ n) :
    TrialLaw (finAmbient p q χ) :=
  fun _ hm N x hx ht =>
    trial_kill hm hn N x ((inertia_iff p q χ hp _).mp hx) ht

lemma TrialLaw.extend {A : MazurAmbient R q} (h : TrialLaw A)
    {S : Type*} [CommRing S] [Algebra R S]
    [IsDomain R] [IsPrincipalIdealRing R] [Module.IsTorsionFree R S]
    {B : MazurAmbient S q} (e : A.Extension B) :
    TrialLaw B := by
  intro m hm N x hx ht
  obtain ⟨n,c,u,hc,rfl⟩ := MazurData.independent_expansion (e.f m)
    (x := x) (by rw [e.span]; trivial)
  have hu (i) : charge q m N • u i = 0 := by
    refine h m hm N _ (fun σ hσ => ?_) (fun g => ?_)
    · exact e.detect_eq _ hc (fun j => A.gal m σ (u j)) u
        (by simpa only [map_sum,map_smul,e.gal] using hx σ hσ) i
    · refine e.detect _ hc
        (fun j => ∑ k ∈ Finset.range N, A.pull (domK m (up q ^ k * g)) (u j)) ?_ i
      simp only [map_sum,Finset.smul_sum]
      rw [Finset.sum_comm]
      simpa only [map_sum,map_smul,e.pull] using ht g
  rw [Finset.smul_sum]
  exact Finset.sum_eq_zero (fun i _ => by rw [smul_comm, ← map_nsmul, hu, map_zero, smul_zero])

lemma uniform_length (V : Rep ℂ (GLq.K q)) (d : ℕ)
    (x : V) (hx : ∀ k : GLq.K q, k.val ∈ GLq.Kp q d → V.ρ k x = x)
    (h : x ∈ Ksup V) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ g, ∑ i ∈ Finset.range N, V.ρ (up q ^ i * g) x = 0 := by
  let := Fintype.ofFinite (Lines.Gk q d)
  choose n hn hs using fun a : Lines.Gk q d => h a.out
  refine ⟨∏ a, n a, Finset.prod_ne_zero_iff.mpr (fun a _ => hn a), fun g => ?_⟩
  let a : Lines.Gk q d := g
  have he := QuotientGroup.eq.mp (show (a.out : Lines.Gk q d) = g from QuotientGroup.out_eq' a)
  have hk := hx (a.out⁻¹ * g) he
  have he : V.ρ g x = V.ρ a.out x := by
    conv_rhs => rw [← hk]
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  simp only [map_mul, Module.End.mul_apply, he]
  exact up_sum_zero_of_dvd _ (hs a) (Finset.dvd_prod_of_mem _ (Finset.mem_univ a))

lemma Includes.ksup {p} {A : MazurAmbient ℂ q} (I : Includes p A)
    (h : TrialLaw A) (x : H p) (hx : x ∈ Ksup (HK p q)) (hi : Inertial p q x) :
    x = 0 := by
  obtain ⟨l,_,hl⟩ := K_basis.mem_iff.mp (H_smooth p x)
  obtain ⟨m,e,hm⟩ := Lvl.exists_ge_safe q l
  have fix : x ∈ ((H p).pull (MonoidHom.inl _ _)).Fixed (K m) :=
    (Rep.mem_Fixed _).mpr (fun _ hg => hl (K_anti e hg))
  obtain ⟨N,hN,t⟩ := uniform_length (HK p q) (m.depth q) x (fun k hk =>
    (Rep.mem_Fixed _).mp fix (GLAd.single q k.val) ((single_mem_K ..).mpr hk)) hx
  obtain ⟨y,rfl⟩ := (I.range m).ge fix
  have hy (g) : ∑ i ∈ Finset.range N, A.pull (domK m (up q ^ i * g)) y = 0 := by
    apply I.inj m
    rw [map_sum,map_zero, ← t g]
    exact Finset.sum_congr rfl fun i _ => (I.pull _ _).symm
  have hz := h m hm N y ((I.inertial_iff _ _).mp hi) hy
  rw [← Nat.cast_smul_eq_nsmul ℂ] at hz
  have hc : (charge q m N : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (charge_pos (Nat.pos_of_ne_zero hN)).ne'
  rw [(smul_eq_zero.mp hz).resolve_left hc, map_zero]

end OAI.NumberTheory.Transcendence.Modularity.LLC.Residue

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Residue

open Deep AtTrait Arith Arith.Local OAI.NumberTheory.Transcendence.Modularity.LLC.Fiber
open scoped CScalar

variable (p q : Nat.Primes)

abbrev finiteAmbient (k : ℕ) := finAmbient p q (PadicInt.toZModPow k)

abbrev tow (m) := Et.tower (Geo q (X m)) p 1

abbrev towMv {m l g} (h : Dom m l g) :
    (tow p q m).Hom (tow p q l) :=
  Et.pullTower p 1 (xmap _ (move h))

abbrev towGal (m) (σ : GQp q) :
    (tow p q m).Hom (tow p q m) :=
  (cycQ p (loc q σ)).val • Et.pullTower p 1 (gal _ _ σ)

abbrev adic : MazurAmbient ℤ_[p] q where
  V m := (tow p q m).Lim
  pull h := (towMv p q h).lim
  gal m σ := (towGal p q m σ).lim

abbrev cx : MazurAmbient ℂ q where
  V m := (tow p q m).CX
  pull h := (towMv p q h).cx
  gal m σ := (towGal p q m σ).cx

variable {p q}
variable {m l : Lvl} {g : GLAd}

abbrev eval (k) : (adic p q).V m →ₛₗ[PadicInt.toZModPow (p := p.val) k]
    G q (p.val ^ k) m where
  toFun x := x k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma eval_ext {x y : (adic p q).V m}
    (h : ∀ k, eval k x = eval k y) : x = y :=
  ATower.Lim.ext h

lemma eval_pull (h : Dom m l g) (x : (adic p q).V m) (k) :
    eval k ((adic p q).pull h x) = (finiteAmbient p q k).pull h (eval k x) := rfl

lemma eval_gal (σ) (x : (adic p q).V m) (k) :
    eval k ((adic p q).gal m σ x) = (finiteAmbient p q k).gal m σ (eval k x) := rfl

lemma adic_fixed (x : (adic p q).V m) :
    (adic p q).Fixed x ↔ ∀ k, (finiteAmbient p q k).Fixed (eval k x) := by
  constructor
  · intro h k
    exact ⟨fun σ hσ => congrArg (eval k) (h.inertia σ hσ),
      fun g hg => congrArg (eval k) (h.iw g hg)⟩
  · intro h
    exact ⟨fun σ hσ => eval_ext fun k => (h k).inertia σ hσ,
      fun g hg => eval_ext fun k => (h k).iw g hg⟩

variable (hp : q ≠ p)
include hp

lemma q_not_dvd (k : ℕ) : ¬ q.val ∣ p.val ^ k :=
  fun h => not_dvd_of_ne q hp (q.prop.dvd_of_dvd_pow h)

variable [EtProperBaseChange.{0}] [EtLocalBC.{0}] [EtIntegralBC.{0}] [Strata] [Model]

lemma trial_adic : TrialLaw (adic p q) := by
  intro m hm N x hx ht
  refine eval_ext (fun k => ?_)
  rw [map_nsmul,map_zero]
  refine trialLaw_fin hp (PadicInt.toZModPow k) (q_not_dvd hp k) m hm N _
    (fun σ hσ => congrArg (eval k) (hx σ hσ)) (fun g => ?_)
  have he := congrArg (eval k) (ht g)
  rw [map_sum,map_zero] at he
  exact he

variable [Moves]

abbrev finData (k : ℕ) : MazurData (finiteAmbient p q k) :=
  finiteData hp _ (q_not_dvd hp k)

omit hp in
def adicRel (p) (m : DLvl q 1) :
    Submodule ℤ_[p.val] ((adic p q).V m × (Fin 2 → (adic p q).V m.low)) where
  carrier := {z | ∀ k, (eval k z.1, fun i => eval k (z.2 i)) ∈ rel m}
  zero_mem' _ := zero_mem _
  add_mem' hx hy k := add_mem (hx k) (hy k)
  smul_mem' a _ hx k := (rel m).smul_mem (PadicInt.toZModPow k a) (hx k)

/-- If an integral adic x is in the domain at all finite coefficients,
then it is in the adic domain, by uniqueness. -/
lemma lift_rel {m : DLvl q 1} (x : (adic p q).V m)
    (h : ∀ k, ∃ y, (eval k x,y) ∈ rel m) :
    ∃ y, (x,y) ∈ adicRel p m := by
  choose y hy using h
  have e {j k} (d : j ≤ k) :
      (fun i => post ((ATower.base p.val).map d) (y k i)) = y j := by
    have h' := rel_post ((ATower.base p.val).map d) (hy k)
    have ex : post ((ATower.base p.val).map d) (eval k x) = eval j x := x.compat d
    rw [ex] at h'
    exact (finData hp j).graph_unique h' (hy j)
  exact ⟨fun i => ⟨fun k => y k i, fun d => congrFun (e d) i⟩, hy⟩

def adicData : MazurData (adic p q) where
  graph := adicRel p
  unique h := funext fun i => eval_ext fun k => congrFun ((finData hp k).unique (h k)) i
  fixed_graph h := (adic_fixed _).mpr fun k => (finData hp k).fixed_graph (h k)
  pull_graph h hg _ _ hr k := (finData hp k).pull_graph h hg (hr k)
  reflects_graph h _ _ hx hr :=
    lift_rel hp _ (fun k => (finData hp k).reflects_graph h ((adic_fixed _).mp hx k) (hr k))
  variation_graph h hg ha _ hx :=
    lift_rel hp _ (fun k => (finData hp k).variation_graph h hg ha ((adic_fixed _).mp hx k))
  fricke_graph h := eval_ext fun k => (finData hp k).fricke_graph (h k)

omit hp in
def adicCl (p) (m : DLvl q 1) :
    (SS q m → ℤ_[p.val]) →ₗ[ℤ_[p.val]] (adic p q).V m where
  toFun u :=
    ⟨fun k => cl m (fun x => PadicInt.toZModPow k (u x)),
     fun {j k} d => (cl_post ((ATower.base p.val).map d) _).trans
       (congrArg _ (funext fun x => PadicInt.cast_toZModPow j k d (u x)))⟩
  map_add' u v := eval_ext fun k => (congrArg (cl m)
    (funext fun x => map_add (PadicInt.toZModPow k) (u x) (v x))).trans (map_add ..)
  map_smul' a u := eval_ext fun k => (congrArg (cl m)
    (funext fun x => map_mul (PadicInt.toZModPow k) a (u x))).trans
      (map_smul (cl m) (PadicInt.toZModPow k a) (fun x => PadicInt.toZModPow k (u x)))

def adicGraph : GraphData (adic p q) where
  cl := adicCl p
  fixed u := (adic_fixed _).mpr (fun k =>
    (finiteGraph hp (PadicInt.toZModPow k)).fixed (fun x => PadicInt.toZModPow k (u x)))
  pull h hg u := eval_ext (fun k => cl_mv h hg (fun x => PadicInt.toZModPow k (u x)))
  kernel h ha u hu x := PadicInt.ext_of_toZModPow.mp (fun k =>
    (finiteGraph hp (PadicInt.toZModPow k)).kernel h ha
      (fun x => PadicInt.toZModPow k (u x)) (congrArg (eval k) hu) x)

end OAI.NumberTheory.Transcendence.Modularity.LLC.Residue

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Residue Deep Arith Arith.Local OAI.NumberTheory.Transcendence.Modularity.LLC.Fiber
open scoped CScalar

namespace Residue

variable (p q : Nat.Primes)

def toCx (m) : (adic p q).V m →ₛₗ[algebraMap ℤ_[p] ℂ] (cx p q).V m where
  toFun := (tow p q m).toCX
  map_add' := map_add _
  map_smul' c x := (map_smul _ c x).trans (IsScalarTower.algebraMap_smul ℂ c _).symm

def extCx : (adic p q).Extension (cx p q) where
  f := toCx p q
  pull h x := (towMv p q h).cx_toCX x
  gal m σ x := (towGal p q m σ).cx_toCX x
  span m := top_unique fun x _ => by
    obtain ⟨n,c,u,-,rfl⟩ := (tow p q m).exists_cx x
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨u i,rfl⟩))
  detect m _ _ hc := by
    have : Module.IsTorsionFree ℤ_[p] (tow p q m).Lim := Et.torsionFree_one ..
    exact (tow p q m).sum_smul_toCX_eq_zero hc

variable [EtProperBaseChange.{0}]

def locEq (m) : (etOne p (X m)).CX ≃ₗ[ℂ] (cx p q).V m :=
  localOneC ..

lemma locEq_pull {m l g} (h : Dom m l g) (x) :
    locEq p q l ((Et.pullTower p 1 (xmap _ (move h))).cx x) =
      (cx p q).pull h (locEq p q m x) :=
  localOneC_pull ..

lemma locEq_gal (m σ x) :
    locEq p q m (galOneC p (X m) (loc q σ) x) =
      (cx p q).gal m σ (locEq p q m x) := by
  change localOneC _ _ _ _ = (_ • _ : (tow p q m).Hom (tow p q m)).cx _
  rw [ATower.Hom.smul_cx, localOneC_gal]
  rfl

variable [HLevel]

def inclusion : Includes p (cx p q) where
  i m := iH p m ∘ₗ (locEq p q m).symm.toLinearMap
  pull {m l g} h x := by
    obtain ⟨x,rfl⟩ := (locEq p q m).surjective x
    rw [← locEq_pull p q h]
    simpa using ad_iH p h x
  gal m σ x := by
    obtain ⟨x,rfl⟩ := (locEq p q m).surjective x
    rw [← locEq_gal]
    simpa using gal_iH p m (loc q σ) x
  inj m := (iH_injective p m).comp (locEq p q m).symm.injective
  range m := by
    rw [← iH_range]
    simp [LinearMap.range_comp]

end Residue

/-- The residues/Mazur input to local-global compatibility. -/
theorem ResKit.assemblyStep
    [EtProperBaseChange.{0}] [EtLocalBC.{0}] [EtIntegralBC.{0}]
    [Model] [Moves] [Strata] [HLevel] :
    ResKit := by
  intro p q hp
  exact
    { graph := (inclusion p q).graph ((adicGraph hp).extend (extCx p q))
      fricke := (inclusion p q).fricke ((adicData hp).extend (extCx p q))
      ksup := (inclusion p q).ksup ((trial_adic hp).extend (extCx p q))
      mazur := fun C => ⟨parMazur q C hp⟩ }

end OAI.NumberTheory.Transcendence.Modularity.LLC
