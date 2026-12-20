module
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusModels
public import OAI.NumberTheory.Transcendence.Geo.Point.Residue
public import OAI.NumberTheory.Transcendence.Geo.Point.Section
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.FixedPoint
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Finite-field points fixed by Frobenius
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FrobFixed

open EffectivePlaces CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {F k : Type} [Field F] [Field k] {p n : ℕ} [Fact p.Prime]
variable {X : SchFT k} {f : X ⟶ X}

/-- Fixed rational points. -/
abbrev Fixed {X : SchFT k} (f : X ⟶ X) :=
  {x : Sp k ⟶ X.X // x ≫ X.π = 𝟙 _ ∧ x ≫ f.hom = x}

open Polynomial

lemma mem_range [Finite F] (u : F →+* k) {x : k} (hx : x ^ Nat.card F = x) :
    x ∈ Set.range u := by
  have hx' : x ∈ ((Polynomial.X ^ Nat.card F - Polynomial.X : Polynomial F).map u).roots := by
    rw [Polynomial.map_sub,Polynomial.map_pow, map_X,
      mem_roots (FiniteField.X_pow_card_sub_X_ne_zero k Finite.one_lt_card)]
    simp [IsRoot.def,hx]
  rw [splits_X_pow_nat_card_sub_X.roots_map,Multiset.mem_map] at hx'
  obtain ⟨a,_,rfl⟩ := hx'
  exact ⟨_,rfl⟩

variable [CharP k p] [CharP F p] [Finite F] {Y : SchFT F}

lemma fixed_iff (u : F →+* k) (e : Nat.card F = p ^ n) (h : PowId F p n)
    (w : Sp k ⟶ Y.X) :
    w ≫ (ffFrob Y h).hom = w ↔ ∃ y, Sp.map u ≫ y = w := by
  constructor
  · intro hw
    let a : Y.X.pt k := ⟨w⟩
    have ha : a.map (iterateFrobenius k p n) = a := by
      apply Scheme.pt.ext
      change Sp.map (iterateFrobenius k p n) ≫ w = w
      rw [← Scheme.iterateFrobenius_Sp, ← Scheme.iterateFrobenius_naturality]
      exact hw
    have : Set.range a.eval ⊆ Set.range u := by
      rintro _ ⟨s,rfl⟩
      apply mem_range
      rw [e,← iterateFrobenius_def, ← Scheme.pt.eval_map,ha]
    obtain ⟨y,hy⟩ := (Scheme.pt.exists_map_field_iff u a).mpr this
    exact ⟨_,congrArg Scheme.pt.hom hy⟩
  · rintro ⟨y,rfl⟩
    simp only [ffFrob, Category.assoc]
    have i : iterateFrobenius F p n = RingHom.id F :=
      RingHom.ext fun x => by rw [iterateFrobenius_def]; exact h x
    rw [Scheme.iterateFrobenius_naturality, Scheme.iterateFrobenius_Sp, i, Sp.map_id,
      Category.id_comp]
    exact Scheme.natCast_zero_Sp p (CharP.cast_eq_zero F p)

theorem count {u : F →+* k} {c : SFT.Cart (Sp.map u) X Y} {h : PowId F p n}
    (e : Nat.card F = p ^ n) (hf : c.Comm c f (ffFrob Y h)) :
    Nat.card (Fixed f) = Nat.card {y : Sp F ⟶ Y.X // y ≫ Y.π = 𝟙 _} := by
  have : Epi (Sp.map u) := by
    constructor
    intro Z g h e
    have : (⟨g⟩ : Z.pt F) = ⟨h⟩ := Scheme.pt.map_field_injective u (Scheme.pt.ext e)
    exact congrArg Scheme.pt.hom this
  let Pt := {y : Sp F ⟶ Y.X // y ≫ Y.π = 𝟙 _}
  let lift (y : Pt) : Sp k ⟶ X.X :=
    c.pb.lift (Sp.map u ≫ y.val) (𝟙 _) (by rw [Category.assoc,y.prop,Category.comp_id,Category.id_comp])
  have fst (y) : lift y ≫ c.hom = _ := c.pb.lift_fst ..
  have snd (y) : lift y ≫ X.π = 𝟙 _ := c.pb.lift_snd ..
  have fixed (y) : lift y ≫ f.hom = lift y := by
    apply c.pb.hom_ext
    · rw [Category.assoc,hf.eq,← Category.assoc]
      exact (fixed_iff u e h _).mpr ⟨_,(fst y).symm⟩
    · rw [Category.assoc,f.over]
  let a : Pt → Fixed f := fun y => ⟨lift y,snd y,fixed y⟩
  refine (Nat.card_congr (Equiv.ofBijective a ⟨?_,?_⟩)).symm
  · intro y z he
    have : lift y = lift z := congrArg Subtype.val he
    apply Subtype.ext
    rw [← cancel_epi (Sp.map u),← fst,← fst,this]
  · rintro ⟨x,ox,hx⟩
    have : (x ≫ c.hom) ≫ (ffFrob Y h).hom = x ≫ c.hom := by
      rw [Category.assoc, ← hf.eq, ← Category.assoc,hx]
    obtain ⟨y,hy⟩ := (fixed_iff u e h _).mp this
    have oy : y ≫ Y.π = 𝟙 _ := by
      rw [← cancel_epi (Sp.map u), Category.comp_id, ← Category.assoc,hy,
        Category.assoc,c.over, ← Category.assoc,ox,Category.id_comp]
    exact ⟨⟨y,oy⟩, Subtype.ext (c.pb.hom_ext ((fst _).trans hy) ((snd _).trans ox.symm))⟩

omit [CharP k p] [Finite F]

lemma test {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (sur : Function.Surjective φ) (sq : RingHom.ker φ ^ 2 = ⊥)
    (a b : Sp R ⟶ Y.X) (e : Sp.map φ ≫ a = Sp.map φ ≫ b)
    (hn : 0 < n) (h : PowId F p n) :
    a ≫ (ffFrob Y h).hom = b ≫ (ffFrob Y h).hom := by
  cases subsingleton_or_nontrivial R
  · let v : S →+* R := {
      toFun := fun _ => 0, map_one' := Subsingleton.elim ..,
      map_mul' := fun _ _ => Subsingleton.elim .., map_zero' := rfl,
      map_add' := fun _ _ => Subsingleton.elim .. }
    have e' := congrArg (Sp.map v ≫ ·) e
    simpa only [← Category.assoc, ← Sp.map_comp,
      show v.comp φ = RingHom.id _ by exact RingHom.ext fun _ => Subsingleton.elim ..,
      Sp.map_id,Category.id_comp] using congrArg (· ≫ (ffFrob Y h).hom) e'
  have : CharP R p := charP_of_injective_ringHom (Sp.pre (a ≫ Y.π)).injective _
  have sub : RingHom.ker φ ≤ RingHom.ker (iterateFrobenius R p n) := by
    intro x hx
    rw [RingHom.mem_ker, iterateFrobenius_def, ← Ideal.mem_bot, ← sq]
    have hp : 2 ≤ p ^ n := Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt
    exact Ideal.pow_le_pow_right hp (Ideal.pow_mem_pow hx _)
  let v := φ.liftOfSurjective sur ⟨_,sub⟩
  have eq : v.comp φ = iterateFrobenius R p n := φ.liftOfSurjective_comp ..
  have z := Scheme.natCast_zero_Sp p (CharP.cast_eq_zero R p)
  simp only [ffFrob]
  rw [Scheme.iterateFrobenius_naturality p z, Scheme.iterateFrobenius_naturality p z,
    Scheme.iterateFrobenius_Sp, ← eq, Sp.map_comp, Category.assoc, Category.assoc, e]

abbrev eqMap {X : SchFT k} (f : X ⟶ X) := equalizer.ι f.hom (𝟙 _) ≫ X.π

lemma etale (hf : IsFrob p n f) (hn : 0 < n) : Etale (eqMap f) := by
  obtain ⟨L,_,_,_,h,u,T,c,hc⟩ := hf
  let i := equalizer.ι f.hom (𝟙 _)
  have fixed : i ≫ f.hom = i := (equalizer.condition ..).trans (Category.comp_id _)
  have : FormallyUnramified (eqMap f) := by
    apply FormallyUnramified.of_hom_ext
    intro R S φ sur sq a b e hab
    rw [← cancel_mono i]
    apply c.pb.hom_ext
    · have hx := test φ.hom sur sq (a ≫ i ≫ c.hom) (b ≫ i ≫ c.hom)
        (by rw [← Category.assoc _ a,← Category.assoc _ b];
            exact congrArg (· ≫ i ≫ c.hom) e)
        hn h
      simpa only [Category.assoc, ← hc.eq, ← Category.assoc i f.hom,
        fixed] using hx
    · rw [Category.assoc,Category.assoc]; exact hab
  have : LocallyOfFiniteType i := by infer_instance
  exact Etale.of_formallyUnramified_of_flat _

variable [IsAlgClosed k]

lemma points (Z : SchFT k) [Etale Z.π] :
    Nat.card {f : Sp k ⟶ Z.X // f ≫ Z.π = 𝟙 _} = Nat.card Z.X := by
  let e : Z.ratPt ≃ {f : Sp k ⟶ Z.X // f ≫ Z.π = 𝟙 _} :=
    { toFun x := ⟨x.val.hom,(Z.sectionEquiv x).over⟩
      invFun x := Z.sectionEquiv.symm ⟨x.val,x.prop⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← Nat.card_congr e]
  refine Nat.card_congr (Equiv.ofBijective _ ⟨Z.support_injective,?_⟩)
  intro x
  obtain ⟨y,hy⟩ := Z.exists_ratPt_mem
    (show (closure {x}).Nonempty from ⟨x,subset_closure rfl⟩) isClosed_closure.isLocallyClosed
  let g := (e y).val
  have : Etale (g ≫ Z.π) := by rw [(e y).prop]; infer_instance
  have := Etale.of_comp g Z.π
  obtain ⟨_,⟨z,rfl⟩,rfl⟩ := mem_closure_iff.mp hy _ g.isOpenMap.isOpen_range ⟨_,rfl⟩
  exact ⟨y,congrArg g (Subsingleton.elim ..)⟩

lemma card [Etale (eqMap f)] :
    Nat.card (Fixed f) = Nat.card ↥(equalizer f.hom (𝟙 _)) := by
  have : IsSFT (eqMap f) := { }
  let Z : SchFT k := ⟨_,eqMap f⟩
  have : Etale Z.π := inferInstanceAs (Etale (eqMap f))
  refine Eq.trans (Nat.card_congr ?_) (points Z)
  apply Equiv.symm
  let i := equalizer.ι f.hom (𝟙 _)
  refine Equiv.ofBijective
    (fun x => ⟨x.val ≫ i, by rw [Category.assoc]; exact x.prop,
      by rw [Category.assoc, equalizer.condition, Category.comp_id]⟩)
    ⟨fun _ _ h => Subtype.ext ((cancel_mono i).mp (congrArg Subtype.val h)),?_⟩
  rintro ⟨x,o,h⟩
  let u := equalizer.lift x (h.trans (Category.comp_id _).symm)
  have ui : u ≫ i = x := equalizer.lift_ι ..
  have : u ≫ i ≫ X.π = 𝟙 _ := by rw [← Category.assoc,ui,o]
  exact ⟨⟨u,this⟩,Subtype.ext ui⟩

open CycleClass
universe u

theorem trace [FixedPointThm.{u}] {E : Type} [Field E] [CharZero E]
    {H : Coh.{u} k E} {c t} (h : H.Strong c t)
    (hx : SP X) {d : ℕ} (hd : SmoothOfRelativeDimension d X.π)
    (hf : IsFrob p n f) (hn : 0 < n) :
    ∑ i ∈ Finset.range (2*d+1), (-1)^i * (LinearMap.trace E _) (H.pull f i) =
      (Nat.card (Fixed f) : E) := by
  have := etale hf hn
  rw [card]
  exact FixedPointThm.trace h hx hd f this

end OAI.NumberTheory.Transcendence.PeriodRelations.FrobFixed
