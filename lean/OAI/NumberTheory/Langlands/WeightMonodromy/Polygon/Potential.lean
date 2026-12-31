module

public import OAI.NumberTheory.Langlands.CrisAPI
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.InertiaAPI
public import OAI.ArithmeticGeometry.Langlands.LocalAvatar.LocalAPI
public import OAI.ArithmeticGeometry.Langlands.UnramifiedComparison.Unramified
public import OAI.NumberTheory.Langlands.PolygonMore

import OAI.ArithmeticGeometry.Langlands.AvatarLocal.Prescription
import OAI.NumberTheory.Langlands.FRep.ContinuousOpen
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.FRepExact
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.FRep.LocalBasic
import OAI.NumberTheory.Langlands.FRep.LocalGeometric.ResAPI
import OAI.NumberTheory.Langlands.FRep.UnramifiedBasic
import OAI.NumberTheory.Langlands.IndexTower
import OAI.NumberTheory.Langlands.WD.Endpoints
import OAI.NumberTheory.Langlands.ChosenFrobenius

/-!
# Local structure of a tied interval
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

open Analysis.Langlands ArithmeticGeometry.Langlands Extensions
open LocalWeil WeilDegree FRep _root_.Multiset Filter Topology

section
variable {G k : Type} [Group G] [Field k] {C : FRep k G}

private lemma cancel (Y : FRep k G) (hc : C.dim = 1) :
    Y.Iso (C.tensor (C.dual.tensor Y)) := by
  have e : (C.tensor C.dual).Iso 1 :=
    ((iso_line hc).tensor ((iso_line hc).dual.trans (dual_line _))).trans
      ((line_tensor_line ..).trans (by simp [line_one]))
  exact ((C.tensor_assoc C.dual Y).symm.trans ((e.tensor (.refl _)).trans (one_tensor Y))).symm

private lemma action (hc : C.dim = 1) (g : G) (h : C.char g = 1) :
    C.ρ g = 1 := by
  rw [(iso_line hc).char, char_line] at h
  rw [ρ_of_dim_one hc, h, one_smul]; rfl

private lemma clear (s : Multiset k) (h : ∀ x ∈ s, IsOfFinOrder x) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ s, x^n = 1 := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @cons x s ih =>
    simp only [mem_cons, forall_eq_or_imp] at h
    obtain ⟨n,hn,en⟩ := ih h.2
    obtain ⟨m,hm,em⟩ := isOfFinOrder_iff_pow_eq_one.mp h.1
    refine ⟨m*n,Nat.mul_pos hm hn,fun y hy => ?_⟩
    rcases mem_cons.mp hy with rfl|hy
    · rw [pow_mul,em,one_pow]
    · rw [mul_comm,pow_mul,en y hy,one_pow]

open _root_.Polynomial in
private lemma nil [IsAlgClosed k] (g : G) (h : ∀ x ∈ C.roots g, x = 1) :
    IsNilpotent (C.ρ g - 1) := by
  have cp : C.charpoly g = (X-1)^C.dim := by
    rw [← charpoly_one_group C]
    rw [charpoly_eq_iff]
    rw [roots_one_group, eq_replicate_card.mpr h, FRep.card_roots]
  refine ⟨C.dim, ?_⟩
  have : aeval (C.ρ g) (C.charpoly g) = 0 := LinearMap.aeval_self_charpoly _
  rwa [cp,map_pow,map_sub,aeval_X,map_one] at this

end

variable {K L : Type}
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  {p : ℕ} [Fact p.Prime]

private lemma near {U : FRep (QpBar p) (AbsGal K)}
    (hu : U.IsContinuous) (h : (U.ρ '' (AbsGal.inertia K : Set (AbsGal K))).Finite) :
    ∀ᶠ w in 𝓝 (1 : LocalWeil K), deg w = 0 → U.ρ (toGalois K w) = 1 := by
  let s := U.ρ '' (AbsGal.inertia K : Set (AbsGal K)) \ {1}
  have hf : IsClosed {x | U.ρ x ∈ s} := by
    rw [show {x | U.ρ x ∈ s} = ⋃ a ∈ s, {x | U.ρ x = a} by ext;simp]
    exact h.sdiff.isClosed_biUnion fun a _ => hu.isClosed_fiber a
  filter_upwards [((toGalois K).continuous.continuousAt)
    (hf.isOpen_compl.mem_nhds (by simp [s]))] with w hw
  intro hd
  by_contra ne
  refine hw ⟨⟨_, ?_,rfl⟩,ne⟩
  apply Multiplicative.toAdd.injective
  change (AbsGal.degree K (toGalois K w)).toAdd = _
  rw [degree_toGalois]
  change (degree K w).toAdd = 0 at hd
  rw [hd]; simp

private lemma extend {U : FRep (QpBar p) (AbsGal K)}
    (hu : U.IsContinuous) (h : (U.ρ '' (AbsGal.inertia K : Set (AbsGal K))).Finite)
    (g : LocalWeil K) (hg : 0 < deg g) :
    ∃ E : Extension g, (U.galRes E.i).Unramified := by
  obtain ⟨E,_,he⟩ := exists_extension hg ⊤ (by trivial) (near hu h)
  refine ⟨E, fun x hx => ?_⟩
  change AbsGal.degree _ x = 1 at hx
  obtain ⟨w,rfl,hd⟩ := exists_lift_na x 0 (by simp [hx])
  change U.ρ (E.i.galMap (toGalois _ w)) = 1
  rw [← toGalois_map E.i E.iso.continuous]
  exact he w hd (by rw [deg_map, show deg w = 0 from hd, mul_zero])

variable [PeriodRings] [LocalWDData] [GeoAPI] [LocalWDTheory]
  {g : LocalWeil K} (hg : deg g = 1)
  (hp : (resChar K).val = p)
  {Y U C : FRep (QpBar p) (AbsGal K)}

include hp hg

private lemma baseChange [UnramifiedComparison] [PeriodRingFacts] [LocalWDCrisAPI]
    (hc : C.LocalGeometric) (d : C.dim = 1)
    (h : ∀ w, deg w = 0 → C.localWD.r.char w = 1)
    (hu : U.LocalGeometric) (hu' : (U.ρ '' (AbsGal.inertia K : Set (AbsGal K))).Finite)
    (ht : ∀ x ∈ U.localWD.r.roots g, IsOfFinOrder x)
    (iso : Y.Iso (C.tensor U)) :
    Y.Potentially fun Z => Z.CrisTimesUnipotent := by
  obtain ⟨n,hn,hr⟩ := clear _ ht
  obtain ⟨E,he⟩ := extend hu.isContinuous hu' (g ^ n) (by rw [deg_pow,hg]; positivity)
  have pE : (resChar E.L).val = p := by
    let := normedAlgebraOfIsometry _ E.iso
    rwa [resChar_extension K E.L]
  have c := hc.galRes E.i E.iso
  have u := hu.galRes E.i E.iso
  refine ⟨E.L, inferInstance, inferInstance, inferInstance, E.i, E.iso,
    pE, C.galRes E.i, U.galRes E.i, c.isContinuous, d, ?_,
    u.isContinuous, he, ?_, iso.comp E.i.galMap.toMonoidHom⟩
  · apply (c.localWDCris _ (isometry_pClosure _ p pE)).unramified.mp
    have d' := c.localWD_dim.trans d
    constructor
    · simpa only [d',pow_one] using (C.galRes E.i).localWD.N_pow_dim
    intro w hw
    apply action d'
    rw [(hc.localWD_galRes E.i E.iso).r.char]
    apply h
    change deg (LocalWeil.map E.i E.iso.continuous w) = 0
    rw [deg_map,show deg w = 0 from hw,mul_zero]
  · obtain ⟨_,_,e,_⟩ := UnramifiedComparison.compare pE u.isContinuous he
    have re := congrFun (e.symm.trans (hu.localWD_galRes E.i E.iso).r).roots E.w
    rw [he.eq_of_degree (g' := toGalois E.L E.w) (by
      rw [AbsGal.degree_aFrob]
      apply Multiplicative.toAdd.injective
      rw [degree_toGalois,show (degree E.L E.w).toAdd = 1 from E.dw]; simp)]
    apply nil
    change (U.galRes E.i).roots (toGalois E.L E.w) =
      U.localWD.r.roots (LocalWeil.map E.i E.iso.continuous E.w) at re
    rw [re,E.mw,roots_pow]
    simpa

public lemma potential [PeriodRingFacts] [GeoInertiaAPI] [LocalWDCrisAPI]
    [UnramifiedComparison] [LocalAvatar]
    (hy : Y.LocalGeometric) (hd : 0 < Y.dim)
    (ht : ∀ x ∈ Y.localWD.r.roots g, ∀ y ∈ Y.localWD.r.roots g, IsOfFinOrder (x / y))
    (a : PEmbedding p K → ℤ)
    (ha : ∀ τ, Y.localHT τ = replicate Y.dim (a τ))
    (hb : ∀ x ∈ Y.localWD.r.roots g,
      ‖x‖ = ‖(classArith K g : K)‖ ^ (∑ᶠ τ, a τ)) :
    Y.Potentially (fun Z => Z.CrisTimesUnipotent) := by
  obtain ⟨x,hx⟩ : ∃ x, x ∈ Y.localWD.r.roots g :=
    card_pos_iff_exists_mem.mp (by rwa [card_roots,hy.localWD_dim])
  have hn : x ≠ 0 := norm_pos_iff.mp (by
    rw [hb _ hx]; exact zpow_pos (norm_pos_iff.mpr (Units.ne_zero _)) _)
  obtain ⟨C,d,c,ca,hc⟩ := AvatarLocal.prescribe (unramChar _ (Units.mk0 _ hn))
    ((isOpen_ker_unramChar _ _).mem_nhds (map_one _)) a g
    (show 0 < deg g by omega) (by simpa [hg] using hb x hx)
  let U := C.dual.tensor Y
  have hu : U.LocalGeometric := c.dual.tensor hy
  have iso : Y.Iso (C.tensor U) := cancel Y d
  refine baseChange hg hp c d (by intro w hw; simp [hc, hw]) hu (hu.finite_inertia hp ?_) ?_ iso
  · intro τ i
    rw [c.dual.localHT_tensor hy,c.localHT_dual,ca,ha]
    simp [mem_replicate]
  · intro y hy'
    have hm : x * y ∈ Y.localWD.r.roots g := by
      rw [(hy.localWD_iso (c.tensor hu) iso).r.roots,(c.localWD_tensor hu).r.roots,
        WD.r_tensor,roots_tensor]
      have cra : C.localWD.r.roots g = {x} := by
        obtain ⟨z,hz⟩ := card_eq_one.mp (show (C.localWD.r.roots g).card = 1 by
          rw [card_roots,c.localWD_dim,d])
        have hs := C.localWD.r.sum_roots g
        rw [hz,sum_singleton,hc] at hs
        simpa [hs,hg] using hz
      rw [cra,Multiset.tensor,singleton_bind]
      exact mem_map_of_mem _ hy'
    simpa [mul_div_cancel_left₀ _ hn] using ht _ hm _ hx

end OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

open Langlands
open Langlands.FRep

section
variable {k G : Type} [Field k] [Group G] {X Y Z : FRep k G}

private lemma map_dim (i : X.Hom Y) (hi : Function.Injective i) (S : X.Subrep) :
    (Y.sub (S.map i)).dim = (X.sub S).dim :=
  (S.toSubmodule.equivMapOfInjective i.toLinearMap hi).finrank_eq.symm

private lemma glue (e : X.SES Y Z) (hx : X.HasFullFlag) (hz : Z.HasFullFlag) :
    Y.HasFullFlag := by
  obtain ⟨i,p,h⟩ := e
  have cross (T : Z.Subrep) (x : X) : i x ∈ T.comap p :=
    show p (i x) ∈ T by rw [h.zero]; exact T.toSubmodule.zero_mem
  have pull (T : Z.Subrep) : X.SES (Y.sub (T.comap p)) (Z.sub T) := by
    refine ⟨i.codRestrict _ (cross T), p.mapSub _ _ le_rfl,
      ⟨fun _ _ he => h.injective (congrArg Subtype.val he),
        p.mapSub_surjective (T.map_comap_eq_of_surjective h.surjective), fun y => ⟨?_,?_⟩⟩⟩
    · intro hy
      obtain ⟨x,hx⟩ := (h.exact y.val).mp (congrArg Subtype.val hy)
      exact ⟨x,Subtype.ext hx⟩
    · rintro ⟨x,rfl⟩
      exact Subtype.ext (h.zero x)
  obtain ⟨s,sm,sd⟩ := hx
  obtain ⟨t,tm,td⟩ := hz
  refine ⟨fun a => if a ≤ X.dim then (s a).map i else (t (a-X.dim)).comap p, ?_,?_⟩
  · intro a b hab
    dsimp
    split_ifs
    · exact Subrepresentation.map_mono (sm hab)
    · rintro _ ⟨x,_,rfl⟩; exact cross _ _
    · omega
    · exact Subrepresentation.comap_mono (tm (by omega))
  · intro a ha
    dsimp; split_ifs with he
    · rw [map_dim i h.injective,sd _ he]
    · rw [h.ses.dim] at ha
      rw [(pull _).dim,td _ (by omega)]
      omega

private lemma small (h : X.dim ≤ 1) : X.HasFullFlag := by
  refine ⟨fun a => if a = 0 then ⊥ else ⊤, ?_, fun i hi => ?_⟩
  · intro a b hab
    dsimp
    split_ifs <;> first | exact bot_le | exact le_top | omega
  · dsimp; split_ifs with he
    · subst i; simp
    · exact ((X.dim_sub_eq _).mpr rfl).trans (by omega)

variable [IsAlgClosed k]

private def abel (X : FRep k G) := ∀ g h, X.ρ (g*h) = X.ρ (h*g)

private lemma simple_dim (hs : X.Simple) (ha : abel X) : X.dim = 1 := by
  have := hs.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  let S : X.Subrep := ⟨Submodule.span k {x}, fun g y hy => by
    obtain ⟨a,e⟩ := hs.exists_smul_of_commutes (X.ρ g) fun h => by
      rw [Commute, SemiconjBy, ←map_mul, ←map_mul]; exact ha g h
    rw [e]; exact Submodule.smul_mem _ a hy⟩
  have d : (X.sub S).dim = 1 := finrank_span_singleton hx
  rcases (X.simple_iff.mp hs).2 S with h|h
  · exact absurd ((X.dim_sub_eq_zero _).mpr h) (by omega)
  · rw [← (X.dim_sub_eq _).mpr h]; exact d

private lemma abel_flag (ha : abel X) : X.HasFullFlag := by
  induction h : X.dim using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hn : 0 < X.dim
    · obtain ⟨S,hs⟩ := X.exists_simple_sub hn
      apply glue (X.ses_sub_quot S)
      · exact small (simple_dim hs (fun g h =>
          LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (ha g h) x.val))).le
      · refine ih (X.quot S).dim ?_ (fun g h => LinearMap.ext fun x => ?_) rfl
        · have := (X.ses_sub_quot S).dim; have := hs.dim_pos; omega
        · obtain ⟨x,rfl⟩ := X.mkQ_surjective S x
          rw [ρ_quot, ρ_quot, ha]
    · exact small (by omega)

end

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime]
    {Y : FRep (QpBar p) (AbsGal K)}

private lemma comm_unram (hu : Y.Unramified) : abel Y :=
  fun g h => hu.eq_of_degree (by rw [map_mul,map_mul,mul_comm])

private lemma comm_cris [PeriodRings] (hc : Y.CrisTimesUnipotent) : abel Y := by
  obtain ⟨_,C,U,_,d,_,_,hu,_,⟨e⟩⟩ := hc
  have ac : abel C := by
    intro g h
    rw [ρ_of_dim_one d,ρ_of_dim_one d,map_mul,map_mul,mul_comm]
  intro g h
  have a : (C.tensor U).ρ (g*h) = (C.tensor U).ρ (h*g) := by
    change TensorProduct.map (C.ρ (g*h)) (U.ρ (g*h)) = _
    rw [ac, comm_unram hu]; rfl
  exact LinearMap.ext fun x => e.injective ((e.isIntertwining _ _ _ _).trans
    ((LinearMap.congr_fun a _).trans (e.isIntertwining _ _ _ _).symm))

/-- Flags on all sufficiently small restrictions. -/
@[expose] public def SmallFlags (Y : FRep (QpBar p) (AbsGal K)) :=
  ∃ V : OpenSubgroup (AbsGal K), ∀ (G : Type) [Group G] (f : G →* AbsGal K),
    (∀ g, f g ∈ V) → (Y.comp f).HasFullFlag

public lemma SmallFlags.potential (hy : SmallFlags Y) :
    Y.Potentially (fun Z => Z.HasFullFlag) := by
  obtain ⟨V,h⟩ := hy
  obtain ⟨L,l,m,n,f,hf,e⟩ := ClosureHom.exists_local_range V
  refine ⟨L,l,m,n,f,hf,h _ f.galMap.toMonoidHom fun g => ?_⟩
  change _ ∈ V.toSubgroup
  rw [← e]; exact ⟨g,rfl⟩

omit [LocalFld K] [IsUltrametricDist K] in
public lemma SmallFlags.small (d : Y.dim ≤ 1) : SmallFlags Y :=
  ⟨⊤,fun _ _ _ _ => Polygon.small d⟩

omit [LocalFld K] [IsUltrametricDist K] in
public lemma SmallFlags.glue {X Z : FRep (QpBar p) (AbsGal K)}
    (e : X.SES Y Z) (hx : SmallFlags X) (hz : SmallFlags Z) :
    SmallFlags Y := by
  obtain ⟨U,h⟩ := hx
  obtain ⟨V,i⟩ := hz
  exact ⟨U ⊓ V,fun _ _ f hf => Polygon.glue (e.comp f)
    (h _ f fun g => (hf g).1) (i _ f fun g => (hf g).2)⟩

open Langlands.LocalWeil Langlands.WeilDegree

omit [IsUltrametricDist K] in
private lemma smaller {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (i : ClosureHom K L) (hi : Isometry i.base) (h : abel (Y.galRes i)) :
    SmallFlags Y := by
  refine ⟨i.openRange (i.base.finite_of_continuous_local hi.continuous),
    fun _ _ f hf => abel_flag (fun g g' => ?_)⟩
  change Y.ρ (f (g*g')) = Y.ρ (f (g'*g))
  obtain ⟨x,hx⟩ := hf g
  obtain ⟨y,hy⟩ := hf g'
  rw [map_mul,map_mul f,←hx,←hy,←map_mul,←map_mul]
  exact h x y

public lemma flags [PeriodRings] [LocalWDData] [LocalWDTheory]
    (hy : Y.LocalGeometric) (hn : Y.localWD.N = 0)
    (hc : (resChar K).val = p → Y.Potentially (fun Z => Z.CrisTimesUnipotent)) :
    SmallFlags Y := by
  by_cases hp : (resChar K).val = p
  · obtain ⟨_,_,_,_,i,h,h'⟩ := hc hp
    exact smaller i h (comm_cris h')
  · obtain ⟨E,e⟩ := extend hy.isContinuous ((hy.localWD_N_eq_zero_iff hp).mp hn)
      (frob _) (by simp)
    exact smaller E.i E.iso (comm_unram e)

end OAI.NumberTheory.Langlands.WeightMonodromy.Polygon
