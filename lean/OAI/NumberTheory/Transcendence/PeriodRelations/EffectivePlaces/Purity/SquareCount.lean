module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Profiles

/-!
# Counting in squares

Adapting Deep.Weil.SquareCount: work over the field directly.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity

universe u v w

open SFT CycleClass
open Deep.Weil.Profile SpecCycle
open Deep.Weil (Profile amp)
open Deep.Weil.Pencil hiding Geometry

namespace Counting

open Filter
variable {k : Type} [Field k] {A B C D : SchFT k}
  {a : A ⟶ A} {b : B ⟶ B} {c : C ⟶ C} {d : D ⟶ D}

abbrev Pts (A : SchFT k) := A.pt (⟨𝟙 (Sp k)⟩ : (Sp k).pt k)
abbrev act (a : A ⟶ A) : Pts A → Pts A := a.pt
abbrev Fixed (a : A ⟶ A) := {x : Pts A // act a x = x}
abbrev count (a : A ⟶ A) := Nat.card (Fixed a)

def fixedEquiv (a : A ⟶ A) : Fixed a ≃ FrobFixed.Fixed a where
  toFun x := ⟨x.val.val.hom, congrArg Scheme.pt.hom x.val.property,
    congrArg (fun x : Pts A => x.val.hom) x.property⟩
  invFun x := ⟨⟨⟨x.val⟩,Scheme.pt.ext x.property.1⟩,
    Subtype.ext (Scheme.pt.ext x.property.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def CommF (a : A ⟶ A) (b : B ⟶ B) (u : A ⟶ B) : Prop :=
  a ≫ u = u ≫ b

namespace CommF

section

variable {u : A ⟶ B}

lemma comp {v : B ⟶ C} (h : CommF a b u) (g : CommF b c v) :
    CommF a c (u ≫ v) := by
  rw [CommF, ← Category.assoc,h,Category.assoc,g,Category.assoc]

lemma ax (h : CommF a b u) (x : Pts A) : u.pt (act a x) = act b (u.pt x) := by
  rw [act,act,← SFT.pt_comp, h,SFT.pt_comp]

lemma image (h : CommF a b u) (x : Fixed a) :
    act b (u.pt x.val) = u.pt x.val := by rw [← h.ax,x.property]

def map (h : CommF a b u) (x : Fixed a) : Fixed b :=
  ⟨u.pt x.val,h.image x⟩

end

abbrev piece (a : A ⟶ A) (u : A ⟶ B) (y : Pts B) :=
  {x : Fixed a // u.pt x.val = y}

lemma sum [Finite (Fixed a)] [Fintype (Fixed b)]
    {u : A ⟶ B} (h : CommF a b u) :
    count a = ∑ y : Fixed b, Nat.card (piece a u y.val) := by
  rw [count, ← Nat.card_congr (Equiv.sigmaFiberEquiv h.map), Nat.card_sigma]
  exact Finset.sum_congr rfl fun y _ =>
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff))

variable {u : A ⟶ B} {v : A ⟶ C} {p : B ⟶ D} {q : C ⟶ D}
  (pb : IsPullback u.hom v.hom p.hom q.hom)

include pb

private lemma pt_ext {x y : Pts A} (hl : u.pt x = u.pt y) (hr : v.pt x = v.pt y) :
    x = y :=
  Subtype.ext (pb.pt_ext (congrArg Subtype.val hl) (congrArg Subtype.val hr))

private lemma lift (y : Pts B) (z : Pts C) (he : p.pt y = q.pt z) :
    ∃ x, u.pt x = y ∧ v.pt x = z := by
  let x := pb.ptLift y.val z.val (congrArg Subtype.val he)
  have hx : u.hom.pt x = y.val := pb.ptLift_fst ..
  refine ⟨⟨x,?_⟩,Subtype.ext hx,Subtype.ext (pb.ptLift_snd _ _ (congrArg Subtype.val he))⟩
  rw [← u.over,Scheme.pt.pt_comp,hx,y.property]

private lemma piece_pullback (hu : CommF a b u) (hv : CommF a c v) (t : Pts D) :
    Nat.card (piece a (u ≫ p) t) =
      Nat.card (piece b p t) * Nat.card (piece c q t) := by
  have w : u ≫ p = v ≫ q := SFT.Hom.ext pb.w
  let f (x : piece a (u ≫ p) t) : piece b p t × piece c q t :=
    (⟨hu.map x.val, (SFT.pt_comp ..).symm.trans x.property⟩,
     ⟨hv.map x.val, (SFT.pt_comp ..).symm.trans (by rw [← w]; exact x.property)⟩)
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun _ _ e =>
    Subtype.ext (Subtype.ext (pt_ext pb (congrArg (fun t => t.1.val.val) e)
      (congrArg (fun t => t.2.val.val) e))), ?_⟩)
  rintro ⟨⟨y,hy⟩,⟨z,hz⟩⟩
  obtain ⟨x,hl,hr⟩ := lift pb y.val z.val (hy.trans hz.symm)
  have hx : act a x = x :=
    pt_ext pb (by rw [hu.ax,hl,y.property]) (by rw [hv.ax,hr,z.property])
  have hx' : (u ≫ p).pt x = t := by rw [SFT.pt_comp,hl,hy]
  exact ⟨⟨⟨x,hx⟩,hx'⟩,Prod.ext (Subtype.ext (Subtype.ext hl)) (Subtype.ext (Subtype.ext hr))⟩

lemma sum_pullback [Finite (Fixed a)] [Fintype (Fixed d)]
    (hu : CommF a b u) (hv : CommF a c v) (hp : CommF b d p) :
    count a = ∑ t : Fixed d, Nat.card (piece b p t.val) * Nat.card (piece c q t.val) := by
  rw [(hu.comp hp).sum]
  exact Finset.sum_congr rfl fun t _ => piece_pullback pb hu hv _

omit pb

private lemma card_one (hp : CommF b d p) (t : Fixed d)
    (h : ∃! y, p.hom.pt y = t.val.val) :
    Nat.card (piece b p t.val) = 1 := by
  obtain ⟨z,hz⟩ := h.exists
  let y : Pts B := ⟨z,by rw [← p.over,Scheme.pt.pt_comp,hz,t.val.property]⟩
  have hy : p.pt y = t.val := Subtype.ext hz
  have un (x : Pts B) (hx : p.pt x = t.val) : x = y :=
    Subtype.ext (h.unique (congrArg Subtype.val hx) hz)
  have e : act b y = y := un _ (by rw [hp.ax,hy,t.property])
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x₁ x₂ => Subtype.ext (Subtype.ext
    ((un _ x₁.property).trans (un _ x₂.property).symm))⟩, ⟨⟨⟨y,e⟩,hy⟩⟩⟩

variable [Finite (Fixed a)] [Finite (Fixed b)] [Finite (Fixed d)]

include pb in
lemma excision [Finite (Fixed c)]
    (exc : IsProperExcision p.hom q.hom)
    (hu : CommF a b u) (hv : CommF a c v) (hp : CommF b d p) (hq : CommF c d q) :
    count d + count a = count b + count c := by
  let := Fintype.ofFinite (Fixed d)
  have card : count d = ∑ _ : Fixed d, 1 := by simp [count,Nat.card_eq_fintype_card]
  rw [card, sum_pullback pb hu hv hp,hp.sum,hq.sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : t.val.val ∈ Set.range p.hom.pt
  · have := exc.closed
    obtain ⟨y,hy⟩ := h
    rw [card_one hp t ⟨y,hy,fun _ he => p.hom.pt_injective (he.trans hy.symm)⟩,one_mul]
  · rw [card_one hq t (exc.lifts _ h),mul_one,add_comm]

lemma cauchy {w : A ⟶ B} (sq : IsPullback u.hom w.hom p.hom p.hom)
    (hu : CommF a b u) (hw : CommF a b w) (hp : CommF b d p) :
    count b ^ 2 ≤ count d * count a := by
  let := Fintype.ofFinite (Fixed d)
  rw [hp.sum,sum_pullback sq hu hw hp,count,Nat.card_eq_fintype_card]
  simpa only [pow_two,one_mul,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
    using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ => 1) (fun t : Fixed d => Nat.card (piece b p t.val))

end CommF

variable (r : ℕ) [Fact r.Prime] [CharP k r]

lemma fixes_eq {n} : fixes r A n = count (highFrob r A n) :=
  Nat.card_congr (fixedEquiv _).symm

variable [FFAlg k]

lemma fin (A : SchFT k) : ∀ᶠ n in highly, Finite (Fixed (highFrob r A n)) := by
  filter_upwards [highFrob_isFrob r A,highly_pos] with _ h hn
  have := FrobFixed.finite h hn
  exact Finite.of_equiv _ (fixedEquiv _).symm

variable {u : A ⟶ B} {v : A ⟶ C} {p : B ⟶ D} {q : C ⟶ D}

lemma excision (pb : IsPullback u.hom v.hom p.hom q.hom)
    (ex : IsProperExcision p.hom q.hom) :
    ∀ᶠ n in highly, fixes r D n + fixes r A n = fixes r B n + fixes r C n := by
  filter_upwards [fin r A,fin r B,fin r C,fin r D,highFrob_nat r u,
    highFrob_nat r v,highFrob_nat r p,highFrob_nat r q] with n _ _ _ _ a b c d
  simp only [fixes_eq]
  exact CommF.excision pb ex a b c d

lemma cauchy {w : A ⟶ B} (pb : IsPullback u.hom w.hom p.hom p.hom) :
    ∀ᶠ n in highly, fixes r B n ^ 2 ≤ fixes r D n * fixes r A n := by
  filter_upwards [fin r A,fin r B,fin r D, highFrob_nat r u,
    highFrob_nat r w,highFrob_nat r p] with n _ _ _ a b c
  simp only [fixes_eq]
  exact CommF.cauchy pb a b c
