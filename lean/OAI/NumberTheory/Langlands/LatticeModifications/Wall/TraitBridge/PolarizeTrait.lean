module

public import OAI.NumberTheory.Langlands.TwoSides
import OAI.NumberTheory.Langlands.AG.PerfGCD.GCD
import OAI.NumberTheory.Langlands.MeadowOpen
import OAI.NumberTheory.Langlands.AG.Space.External
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Broad
import OAI.NumberTheory.Langlands.AG.Factorial

/-!
# Obtaining vertical polarization over the trait
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

open Langlands

open _root_.CategoryTheory Langlands.AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

open ThinPatch

private lemma meadow_field (G : Ground) (K : G.Alg) (hf : IsField K)
    [PerfectRing K G.p] (ι : Type) : GCDAffine (Spec K ×ₛ G.meadow ι) := by
  let A := AffSpace.Poly K ι
  let f : (Spec K ×ₛ G.meadow ι) ⟶ AffSpace (Spec K) ι :=
    { app := fun x => (x.1,fun i => core.proj G.p _ (x.2 i))
      naturality := fun φ x => Prod.ext rfl (funext fun i =>
        congrArg (fun g => g.hom (x.2 i)) (core.map_proj G.p φ)) }
  have h : PerfectEquiv G.p f := by
    intro B _
    obtain ⟨inj,sur⟩ := ConcreteCategory.bijective_of_isIso (core.proj G.p B)
    constructor
    · intro x y e
      have e₁ := congrArg Prod.fst e
      have e₂ := congrArg Prod.snd e
      exact Prod.ext e₁ (funext fun i => inj (congrFun e₂ i))
    · rintro ⟨a,v⟩
      choose w hw using fun i => sur (v i)
      exact ⟨(a,w),Prod.ext rfl (funext hw)⟩
  obtain ⟨B,⟨b⟩⟩ := IsAffine.of_pullback (prod.isPullback ..)
    (.spec K) (G.meadow_affine ι) .pt
  have : IsPerfect G.p (pt G.k) :=
    ⟨fun _ => Function.bijective_iff_has_inverse.mpr ⟨fun _ => (), fun _ => rfl, fun _ => rfl⟩⟩
  have := (prod.isPullback (Spec K) (G.meadow ι)).isPerfect G.p
  have : PerfectRing B G.p :=
    (isPerfect_spec G.p _).mp ((OpenImm.of_isIso b.hom).isPerfect G.p)
  refine ⟨B,fun _ => ?_,⟨b⟩⟩
  let i : Spec A ⟶ _ := AffSpace.ofSpec K ι
  obtain ⟨g,e⟩ := Spec.map_surjective (b.hom ≫ f ≫ inv i)
  have he : PerfectEquiv G.p (Spec.map g) := by
    rw [e]
    exact (PerfectEquiv.of_isIso _ _).comp (h.comp (PerfectEquiv.of_isIso _ _))
  let := hf.toField
  have : IsDomain A := inferInstanceAs (IsDomain (MvPolynomial ι K))
  have : IsGCDMonoid A := inferInstanceAs (IsGCDMonoid (MvPolynomial ι K))
  exact PerfGCD.of_perf he

private lemma atlas_field (S : Shape R) (K : R.Alg) (hf : IsField K)
    [PerfectRing K R.p] (l : ℕ) : GCDAffine (Spec K ×ₛ S.atlas l) := by
  rcases eq_or_ne l 0 with rfl|h
  · rw [Nat.cast_zero]
    have := S.atlas_zero_iso
    have := (prod.isPullback (Spec K) (S.atlas 0)).isIso_fst_of_isIso
    let := hf.toField
    exact ⟨K,fun _ => ⟨inferInstance,inferInstance⟩,⟨(asIso prod.fst).symm⟩⟩
  have : NeZero l := ⟨h⟩
  have e := reed_open (S := S) (l := l)
  exact (meadow_field R.toGround K hf _).openImm (e.2.base (prod.map_snd_pb _ _))
    (.of_pullback (prod.isPullback _ _) (.spec _) e.1 .pt)

variable {b : TraitPoint S}

private lemma away_field (hb : b.Admissible) : IsField (AwayAlg b.π) := by
  have := hb.domain
  have m : Submonoid.powers b.π ≤ nonZeroDivisors b.B := by
    rintro _ ⟨n,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hb.nonzero)
  have := IsLocalization.isDomain_of_le_nonZeroDivisors (AwayAlg b.π) m
  refine ⟨⟨0,1,zero_ne_one⟩,mul_comm, fun {a} ha => ?_⟩
  obtain ⟨⟨x,s⟩,e⟩ := IsLocalization.surj (Submonoid.powers b.π) a
  let φ := algebraMap b.B (AwayAlg b.π)
  have hx : x ≠ 0 := by
    intro hz
    have ne : φ s ≠ 0 := (IsLocalization.map_units (AwayAlg b.π) s).ne_zero
    exact mul_ne_zero ha ne (e.trans (by change φ x = _; rw [hz,map_zero]))
  obtain ⟨n,d⟩ := hb.division x hx
  have u : IsUnit (φ (b.π ^ n)) := by rw [map_pow]; exact (isUnit_toAway _).pow _
  obtain ⟨y,hy⟩ : a ∣ 1 :=
    dvd_trans (dvd_trans (show a ∣ φ x from ⟨_,e.symm⟩) (map_dvd φ d)) u.dvd
  exact ⟨y,hy.symm⟩

variable {Y : Relative O b.backdrop} {A : R.Alg}

private def view (Y : Relative O b.backdrop) :
    Y.space ⟶ Spec b.B ×ₛ S.atlas O.level :=
  prod.lift Y.base (Y.over ≫ O.base)

private lemma realize (o : O.Valid) (h : Y.Projective)
    (z : (Spec b.B ×ₛ S.atlas O.level) A) (hz : IsUnit ((show b.B ⟶ A from z.1).hom b.π)) :
    ∃! y, (view Y).app y = z := by
  let t := b.backdrop.param.app z.1
  have s (p) : point t p ∈ R.generic := by
    rw [generic_dial]
    exact (in_locus _ _).mpr ((dial R).map z.1 b.t ▸ hz) p
  have hx := o.iso (A := A) (t,z.2) (fun p => by
    erw [Set.mem_preimage,ptMap_point]; exact s p)
  obtain ⟨x,ex⟩ := hx.exists
  have xt : O.t.app x = t := congrArg Prod.fst ex
  let w : b.backdrop.locus O A := ⟨(x,z.1),xt⟩
  have hw := h.iso w (fun p => by
    rw [Set.mem_preimage,ptMap_point,Layer.generic,Set.mem_preimage,ptMap_point]
    exact show point (O.t.app x) p ∈ _ by rw [xt]; exact s _)
  obtain ⟨y,ey⟩ := hw.exists
  refine ⟨y,?_,?_⟩
  · change ((Y.map.app y).val.2,O.base.app (Y.map.app y).val.1) = z
    rw [ey]
    have k := congrArg Prod.snd ex
    exact Prod.ext rfl k
  intro y' e
  have e₁ : (Y.map.app y').val.2 = z.1 := congrArg Prod.fst e
  have e₂ : O.base.app (Y.map.app y').val.1 = z.2 := congrArg Prod.snd e
  refine hw.unique (Subtype.ext (Prod.ext (hx.unique ?_ ex) e₁)) ey
  exact Prod.ext ((Y.map.app y').property.trans (congrArg b.backdrop.param.app e₁)) e₂

set_option backward.isDefEq.respectTransparency.types false in
private lemma generic_frame_point (hb : b.Admissible) (o : O.Valid) (h : Y.Projective) :
    ∃ (C : R.Alg) (y : Y.space C), (Nontrivial C → IsDomain C ∧ IsGCDMonoid C) ∧
      ∀ {A} (x : Y.space A), IsUnit ((dial R).val (O.t.app (Y.over.app x))) →
        ∃! f, Y.space.map f y = x := by
  let K := AwayAlg b.π
  have := hb.perfect
  have : PerfectRing K R.p := (isPerfect_spec ..).mp ((openImm_toAway _).isPerfect _)
  obtain ⟨C,g,⟨e⟩⟩ := atlas_field S K (away_field hb) O.level
  let i : Spec C ⟶ (Spec b.B ×ₛ S.atlas O.level) :=
    e.hom ≫ prod.lift (prod.fst ≫ Spec.map (toAway b.π)) prod.snd
  have inj {A} (f f' : C ⟶ A) (h : i.app f = i.app f') : f = f' :=
    app_injective e.hom <| Prod.ext ((cancel_epi (toAway b.π)).mp (congrArg Prod.fst h))
      (by have t := congrArg Prod.snd h; exact t)
  obtain ⟨y,ey⟩ := (realize o h (i.app (𝟙 C)) (isUnit_comp_toAway b.π _)).exists
  refine ⟨C,y,g,?_⟩
  intro A x hx
  let z := (view Y).app x
  have hy (f : C ⟶ A) : (view Y).app (Y.space.map f y) = i.app f := by
    rw [(view Y).naturality,ey,← i.naturality]
    change i.app (𝟙 C ≫ f) = _
    rw [Category.id_comp]
  have u : IsUnit ((show b.B ⟶ A from z.1).hom b.π) := by
    change IsUnit ((dial R).val (O.t.app (Y.map.app x).val.1)) at hx
    rw [(Y.map.app x).property] at hx
    exact ((dial R).map z.1 b.t).symm ▸ hx
  obtain ⟨a,ha⟩ := exists_liftAway b.π z.1 u
  let f : C ⟶ A := e.inv.app (a,z.2)
  have eq : i.app f = z := by
    have ef : e.hom.app f = (a,z.2) := by simp [f]
    change (toAway b.π ≫ (e.hom.app f).1,(e.hom.app f).2) = z
    rw [ef]
    exact Prod.ext ha rfl
  refine ⟨f,(realize o h z u).unique ((hy f).trans eq) rfl,fun d hd => ?_⟩
  exact inj d f (by rw [eq,← hy,hd])

lemma Relative.Projective.polarize (hb : b.Admissible) (o : O.Valid) (h : Y.Projective) :
    ThinPatch.Projective R.p (((dial R).over O.t).over (pb.fst ..)) Y.map := by
  refine ⟨h.perfect,?_,h.closed,(isoUnit_iff ..).mpr ?_⟩
  · obtain ⟨C,p,g,r⟩ := generic_frame_point hb o h
    obtain ⟨L,a⟩ := h.ample
    obtain ⟨u⟩ := gcdFrame L p g
    choose f e using fun {A} x hx => (r (A := A) x hx).exists
    refine ⟨⟨stillLine L, (fun x hx => u.map (f x hx) (e x hx)),?_,?_⟩,a⟩
    · intro A B x y φ z hx hy
      have w : f x hx ≫ φ = f y hy :=
        (r y hy).unique (by erw [Space.map_comp,e,z]) (e y hy)
      change L.sheaf.map φ z (u.map (f x hx) _).vec = (u.map (f y hy) _).vec
      rw [← QC.Line.Frame.vec_map, QC.Line.Frame.map_map]
      simp only [w]
    · rintro _ _ _ _ ⟨rfl,rfl⟩ _ _; rfl
  · rw [locus_over,locus_over,← generic_dial]
    exact h.iso

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
