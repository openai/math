module

public import OAI.NumberTheory.Langlands.LatticeModifications.BSSpace
public import OAI.NumberTheory.Langlands.Carpet
public import OAI.NumberTheory.Langlands.AG.Bev.Cuts
public import OAI.NumberTheory.Langlands.HasRankLinearMap

import OAI.NumberTheory.Langlands.IsBC.LiftEquiv
import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.AG.QC.LocalTest

/-!
# Graph conormal comparison

* C→Y→X closed immersions into schemes. Allow families of generators
  of the Y-ideal on X and of the C-ideal on Y; if ranks add up to rank
  of conormal of C in X, get a BK identity via conormal right exact
  sequence and rank count.
* To write the flag diagonal as a zero locus compare two flags by *mixed*
  strictly lowering operators. Equality is exactly annihilation by trace.
* Together get a graph formula, applied later to the BS graph.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Linen
open AG Space _root_.CategoryTheory Limits

variable {k : Type} [CommRing k]
variable {X Y C : Space k} [IsScheme X]

open QC

private lemma rise {M N : QC X} {m : M ⟶ unit X} {n : N ⟶ unit X}
    (mono : Mono n) (h : imageIdeal m ≤ imageIdeal n) :
    ∃ f : M ⟶ N, f ≫ n = m := by
  obtain ⟨_, _, w, lim⟩ := normalMonoOfMono n
  obtain ⟨f, hf⟩ := KernelFork.IsLimit.lift' lim m (hom_ext fun A x t => by
    obtain ⟨u, hu⟩ := (imageIdeal_le ..).mp h x t
    exact (congrArg _ hu.symm).trans (congrArg (fun g => Hom.app g x u) w))
  exact ⟨f,hf⟩

lemma award {M N : QC X} {m : M ⟶ unit X} {n : N ⟶ unit X}
    (mono : Mono n) (h : imageIdeal m = imageIdeal n) :
    ∃ f : M ⟶ N, Surjective f := by
  obtain ⟨f,rfl⟩ := rise mono h.le
  refine ⟨f,(epi_iff _).mp ((epi_iff_chart _).mpr (fun A x hx t => ?_))⟩
  obtain ⟨s,hs⟩ := (imageIdeal_le ..).mp h.ge x t
  exact ⟨s, (mono_iff_chart _).mp mono x hx hs⟩

variable {j : Y ⟶ X}

private lemma inc {J : QIdeal X} (hj : J.Defines j)
    {M N : QC Y} {f : M ⟶ N}
    (h : ∀ {A B} (x : X A), IsChart x → ∀ (y : Y B) (φ : A ⟶ B),
      X.map φ x = j.app y → Function.Surjective φ → RingHom.ker φ.hom = J.val x →
      Function.Injective (f.app y)) :
    Mono f := by
  refine ⟨fun {K} p q e => hom_ext_local (fun R _ t _ => ?_)⟩
  have := hj.mono
  obtain ⟨A,x,hx,ψ,hψ⟩ := (zar_factors_chart (j.app t)).localRing
  rw [X.map_id] at hψ
  obtain ⟨B,φ,hφ,ker⟩ := exists_quotient (J.val x)
  obtain ⟨r,rfl⟩ : ∃ r, φ ≫ r = ψ := by
    rw [← ker_le_iff_factor hφ, ker, ← ideal_map_bot_iff, ← J.naturality, hψ]
    exact (hj.mem _).mp ⟨_,rfl⟩
  obtain ⟨y,hy⟩ : ∃ y, j.app y = X.map φ x := by
    rw [hj.mem, J.naturality, ideal_map_bot_iff, ker]
  have hrt : Y.map r y = t := by
    apply app_injective j
    rw [j.naturality, hy, ← X.map_comp, hψ]
  suffices p.appL t = q.appL t from LinearMap.congr_fun this _
  refine (K.isBC r hrt).ext fun a => ?_
  have : p.app y a = q.app y a :=
    h x hx y φ hy.symm hφ ker (congrArg (fun g => Hom.app g y a) e)
  rw [mapL_apply, Hom.appL_apply, Hom.appL_apply, p.naturality, q.naturality, this]

variable {M N : QC X} {m : M ⟶ unit X} {n : N ⟶ unit X}

/-- Quotient by the generators becomes an ideal *on* Y. -/
private lemma shrink (hj : (imageIdeal m).Defines j) (mn : Mono n)
    (h : imageIdeal m ≤ imageIdeal n) :
    ∃ l : (pull j).obj M ⟶ (pull j).obj N, ∃ d : cokernel l ⟶ unit Y,
      Mono d ∧ imageIdeal d = (imageIdeal n).pull j := by
  obtain ⟨l,rfl⟩ := rise mn h
  have z : (pull j).map l ≫ (pull j).map n = 0 := by
    rw [← Functor.map_comp]
    refine hom_ext fun _ y v => ?_
    have t : (l ≫ n).app (j.app y) v ∈ (imageIdeal (l ≫ n)).val (j.app y) := ⟨_,rfl⟩
    rw [(hj.mem _).mp ⟨_,rfl⟩] at t
    exact t
  let d := cokernel.desc _ _ z
  have eq : cokernel.π _ ≫ d = (pull j).map n := cokernel.π_desc ..
  refine ⟨_, d, inc hj ?_, ?_⟩
  · intro A B x hx y φ e hφ ker
    change Function.Injective (d.appL y)
    refine (injective_iff_map_eq_zero _).mpr fun t ht => ?_
    obtain ⟨v,rfl⟩ := surjective_cokernel_app _ y t
    obtain ⟨v,rfl⟩ := (N.isBC φ e).surjective_of_ringHom hφ v
    have hz : n.app (j.app y) (N.map φ e v) = 0 := by
      change (cokernel.π _ ≫ d).app y _ = 0 at ht
      rw [eq] at ht
      exact ht
    rw [n.naturality] at hz
    have hmem : n.app x v ∈ (imageIdeal (l ≫ n)).val x := by
      rw [← ker]; exact hz
    obtain ⟨u,hu⟩ := hmem
    have : l.app x u = v := (mono_iff_chart _).mp mn x hx hu
    exact (exact_cokernel_app _ y _).mpr
      ⟨M.map φ e u, (l.naturality φ e u).trans (congrArg _ this)⟩
  · rw [← imageIdeal_pull, ← eq]
    exact (Surjective.imageIdeal_comp (surjective_of_epi _) _).symm

private lemma length_count {R U V W T : Type} [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [AddCommGroup T] [Module R T] {p q : ℕ}
    (hu : HasRank R U p) (hv : HasRank R V (p+q)) (hw : HasRank R W q)
    (f : U →ₗ[R] V) (g : V →ₗ[R] T) (h : W →ₗ[R] T)
    (e : Function.Exact f g) (s : Function.Surjective g) (t : Function.Surjective h) :
    ShortSeq f g ∧ Function.Bijective h := by
  have := hw.projective
  obtain ⟨b, hb⟩ := Module.projective_lifting_property g h s
  have inj : Function.Injective (f.coprod b) := by
    refine (hu.prod hw).injective_of_surjective hv fun v => ?_
    obtain ⟨w,hw⟩ := t (g v)
    obtain ⟨u,hu⟩ := (e (v - b w)).mp
      (by rw [map_sub]; exact sub_eq_zero.mpr (DFunLike.congr_fun hb w |>.trans hw).symm)
    exact ⟨(u,w), eq_sub_iff_add_eq.mp hu⟩
  refine ⟨⟨fun x y he => congrArg Prod.fst (inj (a₁ := (x,0)) (a₂ := (y,0))
      (by simp [he])), e, s⟩, (injective_iff_map_eq_zero h).mpr (fun w hw => ?_), t⟩
  obtain ⟨u,hu⟩ := (e (b w)).mp (DFunLike.congr_fun hb w |>.trans hw)
  exact congrArg Prod.snd (inj (a₁ := (0,w)) (a₂ := (u,0)) (by simp [hu]))

lemma conormal_cl [IsScheme Y] {P : QC Y} {p : P ⟶ unit Y}
    {i : C ⟶ X} {s : C ⟶ Y} (w : s ≫ j = i)
    (hj : (imageIdeal m).Defines j)
    (hs : (imageIdeal p).Defines s)
    (hi : Bev.Cuts i n) {r t : ℕ}
    (hM : ((pull i).obj M).HasRank r)
    (hP : ((pull s).obj P).HasRank t)
    (hN : ((pull i).obj N).HasRank (r+t)) :
    BK.cl ⟨_, hN.isBundle⟩ = BK.cl ⟨_, hM.isBundle⟩ + BK.cl ⟨_, hP.isBundle⟩ := by
  subst i
  have h : imageIdeal m ≤ imageIdeal n := by
    rw [← QIdeal.zeros_le_iff, ← hj.range, ← hi.defines.range]
    rintro _ _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  obtain ⟨l,d,mono,e⟩ := shrink hj hi.mono h
  have := hj.mono
  have eq : imageIdeal p = imageIdeal d := by
    rw [e]
    refine hs.unique ⟨hs.mono, fun y => ?_⟩
    change _ ↔ (imageIdeal n).val (j.app y) = _
    rw [← hi.defines.mem]
    exact exists_congr fun _ => (app_injective j).eq_iff.symm
  obtain ⟨u,surj⟩ := award mono eq
  let v := (pull s).map u
  have cnt {A} (c : C A) := length_count (hM c) (hN c) (hP c)
    (((pull s).map l).appL c) (((pull s).map (cokernel.π l)).appL c) (v.appL c)
    (exact_cokernel_app l (s.app c)) (surjective_cokernel_app l (s.app c)) (surj (s.app c))
  have : IsIso v := isIso_of_app_bijective _ fun _ c => (cnt c).2
  have ht : ((pull s).obj (cokernel l)).HasRank t :=
    fun _ c => (hP c).equiv (LinearEquiv.ofBijective (v.appL c) (cnt c).2)
  rw [show BK.cl ⟨_, hP.isBundle⟩ = BK.cl ⟨_, ht.isBundle⟩ from BK.iso (asIso v)]
  exact BK.seq (f := (pull s).map l) (g := (pull s).map (cokernel.π l))
    (fun _ c => (cnt c).1)

end OAI.NumberTheory.Langlands.LatticeModifications.Linen

namespace OAI.NumberTheory.Langlands.LatticeModifications.Linen
open AG _root_.CategoryTheory

section
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {m : ℕ} {w : Fin m → ℕ} (x y : FlagPoint R M w)

open FlagShape

def piece (v : Fin (m + 1)) : Submodule R (M →ₗ[R] M) where
  carrier := {t | (∀ i : Fin m, ∀ a ∈ x.F i.castSucc, t a ∈ y.F i.succ) ∧
    ∀ a ∈ x.F v, t a = 0}
  zero_mem' := ⟨fun i _ _ => (y.F i.succ).zero_mem, fun _ _ => rfl⟩
  add_mem' {t u} ht hu := ⟨fun i a ha => add_mem (ht.1 i a ha) (hu.1 i a ha),
    fun a ha => show t a + u a = 0 by rw [ht.2 a ha, hu.2 a ha, add_zero]⟩
  smul_mem' c t ht := ⟨fun i a ha => Submodule.smul_mem _ _ (ht.1 i a ha),
    fun a ha => show c • t a = 0 by rw [ht.2 a ha, smul_zero]⟩

abbrev comparand := piece x y (Fin.last m)

lemma box (v) {t : M →ₗ[R] M} (image : ∀ a, t a ∈ y.F v)
    (ker : ∀ a ∈ x.F v, t a = 0) : t ∈ piece x y v := by
  refine ⟨fun i a ha => ?_, ker⟩
  rcases le_or_gt v i.castSucc with h | h
  · rw [ker a (x.anti h ha)]
    exact zero_mem _
  · exact y.anti (show i.succ ≤ v from h) (image a)

-- Two-flag variant of the rank proof in FlagPoint.Lower
lemma piece_split (v) :
    HasRank R (piece x y v) (Fin.partialSum (fun i => w i * rem w i.succ) v) ∧
    LeftSplit (piece x y v).subtype := by
  induction v using Fin.induction with
  | zero =>
    have e : piece x y 0 = ⊥ :=
      bot_unique fun _ ht => LinearMap.ext fun a => ht.2 a (x.zero.symm ▸ trivial)
    rw [e, Fin.partialSum_zero]
    refine ⟨?_, .of_subsingleton⟩
    simpa only [Nat.card_eq_fintype_card, Fintype.card_empty] using HasRank.of_basis
      (Module.Basis.empty (ι := Empty) (R := R) (M := (⊥ : Submodule R (M →ₗ[R] M))))
  | succ i ih =>
    rw [Fin.partialSum_succ]
    obtain ⟨p, hp⟩ := x.leftSplit_F i.castSucc
    obtain ⟨r, hr⟩ := y.leftSplit_F i.succ
    change ∀ z, p z.val = z at hp
    have I := (x.grade i).hasRank
    have := I.projective
    let q := (x.grade i).kernel.mkQ
    obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id (x.grade i).kernel.mkQ_surjective
    have hs' a : q (s a) = a := DFunLike.congr_fun hs _
    let f := (LinearMap.lcomp R M ((x.F _).subtype.comp s)).compr₂ r
    have inclusion : piece x y i.castSucc ≤ piece x y i.succ :=
      fun _ ht => ⟨ht.1, fun a ha => ht.2 a (x.step i ha)⟩
    let P := piece x y i.succ
    have e (t : P) (a : x.F i.castSucc) : (f t.val (q a)).val = t.val a := by
      have h : t.val ((s (q a) - a).val) = 0 :=
        t.property.2 _ (show s (q a)-a ∈ (x.grade i).kernel from (Submodule.Quotient.mk_eq_zero _).mp
          (show q (s (q a)-a) = 0 by rw [map_sub, hs', sub_self]))
      rw [Submodule.coe_sub, map_sub, sub_eq_zero] at h
      change (r (t.val (s (q a)))).val = _
      rw [h]
      exact congrArg Subtype.val (hr ⟨_, t.property.1 _ _ a.property⟩)
    have seq : ShortSeq (Submodule.inclusion inclusion) (f.comp P.subtype) := by
      refine ⟨Submodule.inclusion_injective _, fun t => ⟨fun h => ?_, ?_⟩, fun u => ?_⟩
      · change f t.val = 0 at h
        refine ⟨⟨_, t.property.1, fun a ha => ?_⟩, rfl⟩
        simpa [h] using (e t ⟨a,ha⟩).symm
      · rintro ⟨t, rfl⟩
        refine LinearMap.ext fun a => ?_
        change r (t.val (s a)) = 0
        rw [t.property.2 _ (s a).property, map_zero]
      · let t := (y.F _).subtype.comp (u.comp (q.comp p))
        refine ⟨⟨t, box x y _ (fun a => (u (q (p a))).property) ?_⟩, LinearMap.ext fun a => ?_⟩
        · intro a ha
          have z : q (p a) = 0 := by
            rw [show p a = _ from hp ⟨a,x.step _ ha⟩]
            exact (Submodule.Quotient.mk_eq_zero _).mpr ha
          change (u (q (p a))).val = 0
          rw [z, map_zero]
          rfl
        · change r (u (q (p (s a)))) = _
          rw [hp (s a), hs']
          exact hr _
    have J := I.linearMap (y.hasRank_F i.succ)
    have := J.projective
    exact ⟨seq.hasRank ih.1 J, seq.leftSplit_middle ih.2 f (fun _ => rfl)⟩

lemma rank_comparand : HasRank R (comparand x y) (dim w) := by
  rw [dim, ← sum_last]
  exact (piece_split ..).1

lemma comparand_map {S N : Type} [CommRing S] [AddCommGroup N] [Module S N]
    {σ : R →+* S} {f : M →ₛₗ[σ] N} (hf : IsBC f)
    (t : comparand x y) : hf.mapHom f t.val ∈ comparand (x.map hf) (y.map hf) := by
  refine ⟨fun i => ?_, by rw [(x.map hf).last]; simp⟩
  change spanMap f (x.F i.castSucc) ≤ (spanMap f (y.F i.succ)).comap _
  refine spanMap_le.mpr (fun a ha => ?_)
  change (hf.mapHom f t.val) (f a) ∈ spanMap f (y.F i.succ)
  rw [IsBC.mapHom_apply]
  exact mem_spanMap (t.property.1 i a ha)

end

variable {R : Type} [CommRing R] {n m : ℕ} {w : Fin m → ℕ}
    (x y : FlagPoint R (Fin n → R) w)

def tr : Module.End R (Fin n → R) →ₗ[R] R where
  toFun t := ∑ i, t (Pi.single i 1) i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := (Finset.mul_sum ..).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma tr_comm (s t : Module.End R (Fin n → R)) : tr (s ∘ₗ t) = tr (t ∘ₗ s) := by
  have e (u : Module.End R (Fin n → R)) : tr u = (LinearMap.toMatrix' u).trace := by
    simp [tr, Matrix.trace, LinearMap.toMatrix'_apply]
  rw [e, e, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, Matrix.trace_mul_comm]

lemma tr_rank_one (f : (Fin n → R) →ₗ[R] R) (a) : tr (f.smulRight a) = f a := by
  calc
    _ = ∑ i, (a i) • f (Pi.single i 1) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by
      simp only [← map_smul, ← map_sum]
      congr
      ext i
      simp [Finset.sum_apply, Pi.single_apply]

lemma trace_test : (∀ t : comparand x y, tr t.val = 0) ↔ x = y := by
  constructor
  · intro h
    ext1
    funext v
    obtain ⟨r, hr⟩ := x.leftSplit_F v
    have sub : y.F v ≤ x.F v := by
      intro a ha
      let p := LinearMap.id - ((x.F v).subtype.comp r)
      have g : p a = 0 := by
        ext i
        let f := (LinearMap.proj i).comp p
        change f a = 0
        rw [← tr_rank_one]
        have t : f.smulRight a ∈ piece x y v := by
          refine box x y v (fun b => (y.F v).smul_mem (f b) ha) (fun b hb => ?_)
          change p b i • a = 0
          have : p b = 0 := sub_eq_zero.mpr (congrArg Subtype.val (hr ⟨_,hb⟩)).symm
          simp [this]
        exact h ⟨_, t.1, by rw [x.last]; simp⟩
      rw [show a = _ from sub_eq_zero.mp g]
      exact (r a).property
    let i := Submodule.inclusion sub
    have split : LeftSplit i := by
      obtain ⟨r', hr'⟩ := y.leftSplit_F v
      exact ⟨r'.comp (x.F v).subtype, hr'⟩
    refine le_antisymm (fun a ha => ?_) sub
    obtain ⟨b, hb⟩ := (split.bijective (y.hasRank_F v) (x.hasRank_F v)).2 ⟨a,ha⟩
    rw [← show b.val = a from congrArg Subtype.val hb]
    exact b.property
  · rintro rfl
    suffices x.lower ≤ LinearMap.ker tr by exact fun t => this t.property
    refine x.lower_le_box fun v t ht => ?_
    obtain ⟨r, hr⟩ := x.leftSplit_F v
    let p := (x.F v).subtype.comp r
    have e : t = p ∘ₗ t := LinearMap.ext fun a =>
      (congrArg Subtype.val (hr ⟨_,ht.1 a⟩)).symm
    have e' : t ∘ₗ p = 0 := LinearMap.ext fun a => ht.2 _ (r a).property
    change tr t = 0
    rw [e, tr_comm, e', map_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Linen
namespace OAI.NumberTheory.Langlands.LatticeModifications.Linen
open AG Space _root_.CategoryTheory
variable {n : ℕ} {E : Type} {w : List (Step n E)} {a : Mosaic w}
  {k : Type} [CommRing k] {X Y : Space k}
  (f g : X ⟶ a.velvet k)

abbrev endMat (X : Space k) (n : ℕ) : QC X :=
  (Bund.homObj
    ⟨QC.column X (Fin n), (QC.hasRank_column ..).isBundle⟩
    ⟨QC.column X (Fin n), (QC.hasRank_column ..).isBundle⟩).obj
abbrev comparandAt (b : a.Block) {A} (x : X A) :
    Submodule A ((endMat X n).obj x) :=
  comparand (f.app x b) (g.app x b)

def seam (b : a.Block) : QC X :=
  QC.mk' (fun x => ModuleCat.of _ (comparandAt f g b x))
    (fun {_ _ x y} φ h => ((endMat X n).mapL φ h).restrict (by
      subst y
      intro t ht
      unfold comparandAt
      rw [f.naturality, g.naturality]
      exact comparand_map _ _ ((QC.column X (Fin n)).isBC φ rfl) ⟨_,ht⟩))
    (fun x t => Subtype.ext ((endMat X n).map_id x t.val))
    (fun φ ψ h h' t => Subtype.ext ((endMat X n).map_map φ ψ h h' t.val))
    (fun {_ _ x y} φ h =>
      (piece_split ..).2.isBC (rank_comparand ..) (rank_comparand ..)
        ((endMat X n).isBC φ h) (comparandAt f g b y).subtype (fun _ => rfl))

def poke (b : a.Block) : seam f g b ⟶ QC.unit X :=
  QC.Hom.mk' (fun x => tr ∘ₗ (comparandAt f g b x).subtype)
    (by
      intro A B x y φ h t
      symm
      change φ.hom (tr t.val) = tr ((endMat X n).mapL φ h t.val)
      simp only [tr, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
      let v : (Fin n → A) →ₛₗ[φ.hom.toRingHom] (Fin n → B) := (QC.column X (Fin n)).mapL φ h
      refine Finset.sum_congr rfl fun i _ => ?_
      let r : Module.End A (Fin n → A) := t.val
      let m : Module.End B (Fin n → B) := (endMat X n).mapL φ h t.val
      have e : v (Pi.single i 1) = Pi.single i 1 := by
        ext j
        change φ.hom ((Pi.single i 1 : Fin n → A) j) = _
        simp [Pi.single_apply]
      have w : m (v (Pi.single i 1)) =
          v (r (Pi.single i 1)) :=
        ((QC.column X (Fin n)).isBC φ h).mapHom_apply ..
      rw [e] at w
      exact congrFun w.symm i)

def binder : QC X := QC.qsum (seam f g)

lemma rank_binder : (binder f g).HasRank a.dim :=
  QC.HasRank.qsum_of_family fun _ _ _ => rank_comparand ..

lemma binder_pull (p : Y ⟶ X) :
    (QC.pull p).obj (binder f g) = binder (p ≫ f) (p ≫ g) := rfl

def tug : binder f g ⟶ QC.unit X := QC.sumDesc (poke f g)

lemma tug_zero {A} (x : X A) : (∀ t, (tug f g).app x t = 0) ↔ f.app x = g.app x := by
  constructor
  · intro h
    refine funext fun b => (trace_test ..).mp fun t => ?_
    change (poke f g b).app x t = _
    rw [← QC.incl_sumDesc (poke f g) b]
    exact h _
  · intro h t
    unfold tug
    erw [QC.sumDesc_app]
    exact Finset.sum_eq_zero fun b _ => (trace_test ..).mpr (congrFun h b) _

end OAI.NumberTheory.Langlands.LatticeModifications.Linen
namespace OAI.NumberTheory.Langlands.LatticeModifications.Linen
open AG Space _root_.CategoryTheory

variable {k : Type} [CommRing k]
variable {n : ℕ} {E : Type} {w : List (Step n E)} {a : Mosaic w} {C D : Space k}

open QC

/-- Conormal of the bare flag: sum of strictly lowering bundles. -/
def pile (f : C ⟶ a.velvet k) : Bund C :=
  ⟨binder f f, (rank_binder ..).isBundle⟩

lemma graph_cl [IsScheme (a.velvet k ×ₛ C)] [IsScheme (a.velvet k ×ₛ D)]
    (f : C ⟶ a.velvet k) (g : C ⟶ D)
    {M : QC D} {m : M ⟶ unit D} (hg : Bev.Cuts g m)
    {N : QC (a.velvet k ×ₛ D)} {p : N ⟶ unit _} (hi : Bev.Cuts (prod.lift f g) p)
    {r : ℕ} (hM : ((pull g).obj M).HasRank r)
    (hN : ((pull (prod.lift f g)).obj N).HasRank (r+a.dim)) :
    BK.cl ⟨_, hN.isBundle⟩ = BK.cl ⟨_, hM.isBundle⟩ + BK.cl (pile f) := by
  let Y := a.velvet k ×ₛ C
  let j : Y ⟶ a.velvet k ×ₛ D := prod.map (𝟙 _) g
  let s := prod.lift f (𝟙 C)
  let kMap := tug (a := a) prod.fst (prod.snd ≫ f)
  have := hg.defines.mono
  have hj : (imageIdeal ((pull prod.snd).map m)).Defines j := by
    rw [imageIdeal_pull]
    refine ⟨(Space.mono_iff_injective _).mpr (fun A x y e =>
      Prod.ext (by have this := congrArg Prod.fst e; exact this) (app_injective g (congrArg Prod.snd e))), fun x => ?_⟩
    change _ ↔ (imageIdeal m).val x.2 = _
    rw [← hg.defines.mem]
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨y,e⟩
      exact ⟨(x.1,y),Prod.ext rfl e⟩
  have hs : (imageIdeal kMap).Defines s := by
    refine ⟨(Space.mono_iff_injective _).mpr (fun _ _ _ => congrArg Prod.snd), fun x => ?_⟩
    rw [← le_bot_iff]
    constructor
    · rintro ⟨x,rfl⟩ _ ⟨t,rfl⟩
      exact (tug_zero ..).mpr rfl t
    · intro h
      exact ⟨x.2, Prod.ext ((tug_zero ..).mp (fun t => h ⟨t,rfl⟩)).symm rfl⟩
  exact conormal_cl rfl hj hs hi hM (rank_binder ..) hN

end OAI.NumberTheory.Langlands.LatticeModifications.Linen
