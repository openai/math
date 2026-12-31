module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AxlePlumb
public import OAI.NumberTheory.Langlands.AG.QIdeal.Basic
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.MeadowOpen

/-!
# Uniform exponent for the tax ideal on a slice
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Paint

set_option autoImplicit false
open _root_.CategoryTheory Filter AG Space Layer Shape

variable {R : Roster} {S : Shape R}

section

variable {X : Space R.k} {ι : Type} {A B : R.Alg}

@[expose] public def pigment (z : R.meadow ι A) : Ideal A :=
  Ideal.span (Set.range (fun i => core.proj R.p A (z i)))

lemma map_color (f : A ⟶ B) (z : R.meadow ι A) (i : ι) :
    f.hom (core.proj R.p A (z i)) = core.proj R.p B ((R.meadow ι).map f z i) :=
  ConcreteCategory.congr_hom (core.map_proj R.p f).symm _

lemma map_pigment (f : A ⟶ B) (z : R.meadow ι A) :
    Ideal.map f.hom (pigment z) = pigment ((R.meadow ι).map f z) := by
  unfold pigment
  rw [Ideal.map_span, ← Set.range_comp, Function.comp_def]
  simp only [map_color]

lemma test (p : PrimeSpectrum A) :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (f : A ⟶ B),
      RingHom.ker f.hom = p.asIdeal := by
  obtain ⟨B,pf,g,hg⟩ := exists_perfect_homeomorph R.p (residueAlg p)
  obtain ⟨q,hq⟩ := hg.surjective ⊥
  have ker (x : residueAlg p) : g x = 0 ↔ x = 0 := by
    constructor
    · intro hx
      change x ∈ (⊥ : PrimeSpectrum (residueAlg p)).asIdeal
      rw [← hq]
      change g x ∈ q.asIdeal
      rw [hx]
      exact q.asIdeal.zero_mem
    · rintro rfl
      exact map_zero g.hom
  refine ⟨B,pf,toResidue p ≫ g,?_⟩
  ext x
  refine (ker (toResidue p x)).trans ?_
  change x ∈ (primeMap (toResidue p) ⊥).asIdeal ↔ _
  rw [primeMap_toResidue]

variable (J : QIdeal (X ×ₛ R.meadow ι))

lemma between (x : X A) (z : R.meadow ι A) :
    J.val (x,z) ≤ (J.val (x, fun _ => 0) ⊔ pigment z).radical := by
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro P ⟨leP,hP⟩
  obtain ⟨B,pf,f,hf⟩ := test (R := R) (A := A) ⟨P,hP⟩
  change _ = P at hf
  subst P
  obtain ⟨a,b⟩ := sup_le_iff.mp leP
  erw [← Ideal.map_eq_bot_iff_le_ker, ← J.naturality] at a ⊢
  refine Eq.trans (congrArg J.val ?_) a
  refine Prod.ext rfl (funext fun i => ?_)
  show core.map _ f (z i) = core.map _ f 0
  rw [show core.map R.p f 0 = 0 from map_zero (core.map R.p f).hom]
  apply (ConcreteCategory.bijective_of_isIso (core.proj R.p B)).1
  dsimp
  exact ((map_color f z i).symm.trans (show _ = 0 from b (Ideal.subset_span ⟨i,rfl⟩))).trans
    (map_zero (core.proj R.p B).hom).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma saturate (fg : J.FG) (hX : IsAffine X) :
    ∃ n : ℕ, n > 0 ∧ ∀ {A} (x : X A) (z : R.meadow ι A),
       J.val (x, fun _ => 0) = ⊥ → (J.val (x,z)) ^ n ≤ pigment z := by
  obtain ⟨B,⟨e⟩⟩ := IsAffine.of_pullback (prod.isPullback ..) hX
    (R.meadow_affine ι) IsAffine.pt
  let u := e.hom.app (𝟙 B)
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (between J u.1 u.2) (fg u)
  refine ⟨n+1, n.succ_pos, ?_⟩
  intro A x z hx
  let f := e.inv.app (x,z)
  have h : (X ×ₛ R.meadow ι).map f (u.1,u.2) = (x,z) := by
    refine Eq.trans (e.hom.naturality f (𝟙 B)).symm ?_
    simp [f]
  have h1 := congrArg Prod.fst h
  have h0 : (X ×ₛ R.meadow ι).map f (u.1,fun _ => 0) = (x,fun _ => 0) :=
    Prod.ext h1 (funext fun _ => map_zero (core.map R.p f).hom)
  have h2 : (R.meadow ι).map f u.2 = z := congrArg Prod.snd h
  have H := Ideal.map_mono (f := f.hom) hn
  rw [Ideal.map_pow,Ideal.map_sup,map_pigment,← J.naturality,← J.naturality,h,h2,h0] at H
  refine (Ideal.pow_le_pow_right (Nat.le_succ _)).trans (H.trans (sup_le ?_ le_rfl))
  exact hx.le.trans bot_le

end

@[expose] public def stripe {A : R.Alg} (t : R.line A) (z : R.meadow S.Rung A) :
    R.meadow (Option S.Rung) A := fun
  | none => t
  | some i => z i

variable {l : ℕ}

/-- Parametrized plumb slice. -/
def swatch (S : Shape R) (l : ℕ) :
    S.atlas l ×ₛ R.meadow (Option S.Rung) ⟶ S.atlas l ×ₛ (plain S l).space where
  app v := (v.1,v.2 none, (show S.Matrices _ from v.1) *
    (show S.Matrices _ from (S.reedRise l).app (v.2 ∘ some)))
  naturality f v := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change _ = Matrices.map _ (_ * _)
    rw [map_mul]
    exact congrArg₂ (fun x y : S.Matrices _ => x * y) rfl
      ((S.reedRise _).naturality f (v.2 ∘ some))

lemma swatch_zero (x : S.atlas l R.home) :
    (swatch S l).app (x, fun _ => 0) = (x, (0 : R.Coord R.home), x) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (show S.Matrices _ from x) * Matrices.map _ (rise 0) = (show S.Matrices _ from x)
  rw [rise_zero,map_one,mul_one]

public lemma brush [NeZero l] (I : QIdeal (S.atlas l ×ₛ (plain S l).space)) (fg : I.FG) :
    ∃ n : ℕ, 0 < n ∧ ∀ (b : Badge S R.home),
      I.val (b.low l,(0 : R.Coord R.home),b.low l) = ⊥ →
      ∀ {A} (t : R.line A) (z : R.meadow S.Rung A),
        I.val ((S.atlas l).map (fromBase A) (b.low l),
          t,(S.forget le_top).app (b.plumb.app z)) ^ n ≤ pigment (stripe t z) := by
  let J := I.pull (swatch S l)
  obtain ⟨n,p,h⟩ := saturate J (fg.pull _) reed_open.1
  refine ⟨n,p,?_⟩
  intro b hb A t z
  rw [b.plumb_low]
  apply h ((S.atlas l).map (fromBase A) (b.low l)) (stripe t z)
  have h0 : J.val (b.low l, fun _ => 0) = ⊥ := by
    exact (congrArg I.val (swatch_zero _)).trans hb
  have e := J.naturality (fromBase A) (b.low l,fun _ => 0)
  rw [h0,Ideal.map_bot] at e
  refine Eq.trans (congrArg J.val ?_) e
  exact Prod.ext rfl (funext fun _ => (map_zero (core.map R.p (fromBase A)).hom).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Paint
