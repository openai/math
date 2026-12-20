module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.WeakPurity
public import OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports.Etale
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.GridDiagonal
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.DiagonalFiniteness
import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Uniformity
import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Deep.Et.FiniteCell
import OAI.NumberTheory.Transcendence.Geo.Cx.FiberColim

/-!
# Finiteness and Weak Lefschetz

Use the diagonal class construction on a grid of projective lines
to get duality consequences for open subsets of affine space. Combined
with purity this gives finiteness and, given affine vanishing, also
the compact support vanishing for smooth affines.
We conclude using dévissage on compactifiables to prove finiteness
for proper schemes and Mayer–Vietoris for smooth schemes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.FinitenessPD
open CategoryTheory AlgebraicGeometry Et

variable {k : Type} [Field k] {X : SFT (Sp k)} {l : ℕ} [Fact l.Prime]

/-- Finite; also zero in a specified range. -/
structure Bounds (p : Prop) (A : Type*) : Prop where
  fin : Finite A
  van : p → Subsingleton A

namespace Bounds

variable {p q : Prop} {A B C : Type*}

lemma of_subsingleton (h : Subsingleton A) : Bounds p A :=
  ⟨inferInstance, fun _ => h⟩

lemma weaker (h : Bounds p A) (w : q → p) : Bounds q A :=
  ⟨h.fin,fun hq => h.van (w hq)⟩

lemma prod (h : Bounds p A) (k : Bounds p B) : Bounds p (A × B) := by
  constructor
  · have := h.fin; have := k.fin; infer_instance
  · intro hp; have := h.van hp; have := k.van hp; infer_instance

lemma image (h : Bounds p A) {f : A → B} (hf : Function.Surjective f) : Bounds p B := by
  constructor
  · have := h.fin; exact Finite.of_surjective f hf
  · intro hp; have := h.van hp; exact hf.subsingleton

lemma mid [AddCommGroup B] [AddCommGroup C] {f : A → B} {g : B →+ C}
    (e : Function.Exact f g) (h : Bounds p A) (k : Bounds p C) : Bounds p B := by
  refine (h.prod k).image (f := fun x => f x.1 + Function.invFun g x.2) ?_
  intro b
  have w : g (b - Function.invFun g (g b)) = 0 := by
    rw [map_sub, Function.invFun_eq (f := g) ⟨b,rfl⟩, sub_self]
  obtain ⟨a,ha⟩ := (e _).mp w
  exact ⟨(a,g b), (eq_sub_iff_add_eq.mp ha)⟩

end Bounds

/-! ## Open subsets -/

abbrev Space (k : Type) [Field k] (n : ℕ) : SFT (Sp k) :=
  @SFT.mk _ _ (𝔸(Fin n; Sp k) ↘ Sp k) ⟨⟩

abbrev compact (l : ℕ) [Fact l.Prime] [CompactSupports.EtSetup.{0}] (X : SFT (Sp k)) (i : ℤ) :=
  (CompactSupports.et _ (ZMod l)).H X i

structure DualBounds [CompactSupports.EtSetup.{0}] (l : ℕ) [Fact l.Prime]
    (n : ℕ) (X : SFT (Sp k)) : Prop where
  model : X.Compactifiable
  ordinary (i : ℤ) : Bounds (2*n < i) (cohom (ZMod l) X.X i)
  dual (i : ℤ) : Bounds (Subsingleton (cohom (ZMod l) X.X (2*n-i))) (compact l X i)

/-- Consequences of diagonal-class duality. -/
class AffineDuality : Prop where
  bounds {k : Type} [Field k] [IsAlgClosed k]
    {l : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0)
    {n : ℕ} {X : SFT (Sp k)} (j : X ⟶ Space k n) [IsOpenImmersion j.hom]
    [CompactSupports.EtSetup.{0}] :
    DualBounds l n X

theorem AffineDuality.assemblyStep [EtHasLineGenerator]
    [EtIntegralBC.{0}] [EtIntegralBC.{1}]
    [EtProperBaseChange.{0}] [EtProperBaseChange.{1}]
    [SiteTower.Continuity.{1,1,1,1,1}] :
    AffineDuality where
  bounds {k} _ _ {l} _ hl {n} {X} j _ _ := by
    obtain ⟨P,f,p,_,_,w,h⟩ := exists_grid hl n
    obtain ⟨D,t,ht⟩ := h.leading
    let T := @SFT.mk _ _ f ⟨⟩
    have : IsProper T.π := inferInstanceAs (IsProper f)
    let g : X ⟶ T := ⟨j.hom ≫ p, by
      change _ ≫ f = _
      rw [Category.assoc,w]
      exact j.over⟩
    have : IsOpenImmersion g.hom := by dsimp [g]; infer_instance
    let M := SFT.CModel.ofOpen g
    have a := ht.openResult M.b.hom M.j.hom M.pair.range
    exact ⟨M.compactifiable,
      fun i => ⟨a.finite i, a.high⟩,
      fun i => Bounds.image ⟨a.compact i, a.vanish i⟩
        ((CompactSupports.et _ (ZMod l)).eval M i).symm.surjective⟩

/-! ## Affine embedding -/

open AffineSpace in
lemma affine_pair (X : SFT (Sp k)) [IsAffine X.X] (r : ℕ) :
    ∃ (c : ℕ) (z : X ⟶ Space k (r+c)) (U : SFT (Sp k)) (j : U ⟶ Space k (r+c)),
      0 < c ∧ SFT.TruePair z j := by
  obtain ⟨σ,_,a,w,_⟩ := exists_isClosedImmersion_affineSpace X.π
  let c := Nat.card σ + 1
  let e := Finite.equivFin σ
  let u : σ ↪ Fin (r+c) :=
    e.toEmbedding.trans (Fin.castLEEmb (by unfold c; omega))
  obtain ⟨t,h⟩ := u.injective.surjective_comp_right
    (fun i => a.appTop (coord (Sp k) i))
  have m : homOfVector X.π t ≫ reindex u (Sp k) = a := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, reindex_over, w, homOfVector_over]
    · intro i
      rw [Scheme.Hom.comp_appTop_apply, reindex_appTop_coord,
        homOfVector_appTop_coord]
      exact congrFun h i
  have : IsClosedImmersion (homOfVector X.π t ≫ reindex u (Sp k)) := by
    rw [m]; infer_instance
  let z : X ⟶ Space k (r+c) := ⟨homOfVector X.π t, homOfVector_over ..⟩
  have : IsClosedImmersion z.hom := IsClosedImmersion.of_comp
    (homOfVector X.π t) (reindex u (Sp k))
  exact ⟨c,z,_,_,Nat.succ_pos _,z.truePair_offImm⟩

/-! ## Compact supports for affine schemes -/

section
variable {U : SFT (Sp k)} {r c : ℕ} [IsAlgClosed k]

section
variable [CompactSupports.EtSetup.{0}] [AffineDuality]

lemma space_bounds (hl : (l : k) ≠ 0) (n : ℕ) :
    DualBounds l n (Space k n) := by
  have : IsOpenImmersion (SFT.Hom.hom (𝟙 (Space k n))) := by
    rw [SFT.id_hom]; infer_instance
  exact AffineDuality.bounds hl (𝟙 (Space k n))

lemma compact_closed (hl : (l : k) ≠ 0) {n : ℕ}
    {z : X ⟶ Space k n} {j : U ⟶ Space k n} (h : SFT.TruePair z j)
    (i : ℤ) {p : Prop}
    (ha : p → Subsingleton (cohom (ZMod l) (Space k n).X (2*n-i)))
    (hb : p → Subsingleton (cohom (ZMod l) U.X (2*n-(i+1)))) :
    Bounds p (compact l X i) := by
  have := h.openImm
  have := (space_bounds hl n).model
  exact Bounds.mid (((CompactSupports.et _ (ZMod l)).localization h).right rfl)
    (((space_bounds hl n).dual i).weaker ha)
    (((AffineDuality.bounds hl j).dual (i+1)).weaker hb)

theorem compact_affine (X : SFT (Sp k)) [IsAffine X.X] (hl : (l : k) ≠ 0) :
    ∃ b : ℤ, ∀ i, Bounds (b < i) (compact l X i) := by
  obtain ⟨n,_,_,_,_,h⟩ := affine_pair X 0
  exact ⟨2*n, fun i => compact_closed hl h i
    (fun _ => neg _ (by omega)) (fun _ => neg _ (by omega))⟩

end

/-! ## Smooth of pure dimension -/

variable [Purity]

lemma affine_purity (hl : (l : k) ≠ 0)
    (hc : 0 < c) [SmoothOfRelativeDimension r X.π]
    {z : X ⟶ Space k (r+c)} {j : U ⟶ Space k (r+c)} (h : SFT.TruePair z j)
    (i : ℤ) :
    Nonempty ((Cx.fiber (Et.pull (ZMod l) j.hom)).H i ≃+
      cohom (ZMod l) X.X (i-2*c)) := by
  have : SmoothOfRelativeDimension (r+c) (Space k (r+c)).π := by
    dsimp [Space]
    apply Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr
    exact ⟨inferInstance,fun _ => (AffineSpace.rdim _).trans (Nat.card_fin _)⟩
  have := h.closed
  have := h.openImm
  have : SmoothOfRelativeDimension r (z.hom ≫ (Space k (r+c)).π) := by
    rw [z.over]; infer_instance
  exact Purity.pure (Space k (r+c)).π r c hc z.hom j.hom h.range hl i

variable [CompactSupports.EtSetup.{0}] [AffineDuality]

theorem ordinary_affine (X : SFT (Sp k)) [IsAffine X.X]
    (r : ℕ) [SmoothOfRelativeDimension r X.π] (hl : (l : k) ≠ 0) (i : ℤ) :
    Bounds (2*r+1 < i) (cohom (ZMod l) X.X i) := by
  obtain ⟨c,z,U,j,hc,h⟩ := affine_pair X r
  have := h.openImm
  have e := affine_purity hl hc h (i+2*c)
  rw [add_sub_cancel_right] at e
  exact (Bounds.mid ((Cx.fiber.les _).left (sub_add_cancel (i+2*c) 1))
    (((AffineDuality.bounds hl j).ordinary _).weaker (fun _ => by omega))
    (((space_bounds hl (r+c)).ordinary _).weaker (fun _ => by omega))).image
      e.some.surjective

theorem compact_low [EtHomotopy]
    (X : SFT (Sp k)) [IsAffine X.X]
    (r : ℕ) [SmoothOfRelativeDimension r X.π] (hl : (l : k) ≠ 0)
    {i : ℤ} (hi : i < r)
    (van : Subsingleton (cohom (ZMod l) X.X (2*r-i))) :
    Subsingleton (compact l X i) := by
  obtain ⟨c,z,U,j,hc,h⟩ := affine_pair X r
  refine (compact_closed hl h i
    (fun _ => affine_vanish hl _ (by omega)) ?_).van trivial
  intro _
  have vf : Subsingleton ((Cx.fiber (Et.pull (ZMod l) j.hom)).H
      (2*(r+c : ℕ) - (i+1) + 1)) := by
    have e := affine_purity hl hc h (2*(r+c : ℕ) - (i+1) + 1)
    rw [show 2*(r+c : ℕ) - (i+1) + 1 - 2*c = 2*r-i by omega] at e
    exact e.some.injective.subsingleton
  exact (Bounds.mid ((Cx.fiber.les _).right rfl)
    (.of_subsingleton (affine_vanish hl _ (by omega)))
    (.of_subsingleton vf)).van trivial
end

/-! ## Prime powers -/

open Deep.ATower

variable {p : Prop} {Y Z : Scheme.{0}} {i : ℤ}

lemma Bounds.one (Y : Scheme.{0}) (i : ℤ) :
    Bounds p (cohom (ZMod 1) Y i) := .of_subsingleton (Module.subsingleton (ZMod 1) _)

lemma Bounds.power (h : Bounds p (cohom (ZMod l) Y i)) (a : ℕ) :
    Bounds p (cohom (ZMod (l^a)) Y i) := by
  induction a with
  | zero => rw [pow_zero]; exact .one ..
  | succ a ih =>
    have h1 : Bounds p (cohom (ZMod (l^1)) Y i) := by rwa [pow_one]
    exact Bounds.mid ((shortExact_post _ (inc_injective ..)
      (inc_exact l a 1) (base_surjective _ _)).exact_mid i) ih h1

lemma Bounds.power_fiber {z : Z ⟶ Y}
    (h : Bounds p ((Cx.fiber (Et.pull (ZMod l) z)).H i)) (a : ℕ) :
    Bounds p ((Cx.fiber (Et.pull (ZMod (l^a)) z)).H i) := by
  induction a with
  | zero =>
    rw [pow_zero]
    exact Bounds.mid ((Cx.fiber.les _).left (sub_add_cancel i 1)) (.one ..) (.one ..)
  | succ a ih =>
    have h1 : Bounds p ((Cx.fiber (Et.pull (ZMod (l^1)) z)).H i) := by rwa [pow_one]
    have s (W : Scheme.{0}) :=
      shortExact_post W (inc_injective ..) (inc_exact l a 1) (base_surjective _ _)
    exact Bounds.mid ((Cx.fiber.shortExact_map (post_pull _ z).symm (post_pull _ z).symm
      (s _) (s _)).exact_mid i) ih h1

lemma isFinite_of_bounds
    (h : ∃ b : ℤ, ∀ i, Bounds (b < i) (cohom (ZMod l) Y i)) :
    EtaleRealization.IsFinite Y l := by
  obtain ⟨b,h⟩ := h
  exact ⟨fun a i => ((h i).power a).fin,
    b,fun i hi a => ((h i).power a).van hi⟩

/-! ## Weak Lefschetz -/

theorem wl [Purity] [CompactSupports.EtSetup.{0}] [AffineDuality] [EtHomotopy]
    [AffineVanishing] [IsAlgClosed k] (hk : FF k)
    (f : Y ⟶ Sp k) [IsProper f] (d : ℕ)
    (z : Z ⟶ Y) [IsClosedImmersion z]
    {U : Scheme.{0}} (j : U ⟶ Y) [IsOpenImmersion j]
    (h : Set.range j = (Set.range z)ᶜ)
    [SmoothOfRelativeDimension d (j ≫ f)] [IsAffine U]
    (hl : (l : k) ≠ 0) :
    IsWL l d z := by
  let X := @SFT.mk _ _ (j ≫ f) ⟨⟩
  let M : X.CModel := {
    P := @SFT.mk _ _ f ⟨⟩
    proper := inferInstanceAs (IsProper f)
    D := @SFT.mk _ _ (z ≫ f) ⟨⟩
    b := ⟨z,rfl⟩
    j := ⟨j,rfl⟩
    pair := ⟨inferInstanceAs (IsClosedImmersion z),
      inferInstanceAs (IsOpenImmersion j), h⟩
  }
  have van (a : ℕ) {i : ℤ} (hi : i < d) :
      Subsingleton ((Cx.fiber (Et.pull (ZMod (l^a)) z)).H i) := by
    have : Subsingleton (compact l X i) := by
      have : IsAffine X.X := inferInstanceAs (IsAffine U)
      have : SmoothOfRelativeDimension d X.π :=
        inferInstanceAs (SmoothOfRelativeDimension d (j ≫ f))
      apply compact_low X d hl hi
      have hv := AffineVanishing.van hk X.π d hl 1 (by omega : (d : ℤ) < 2*d-i)
      rw [pow_one] at hv
      exact hv
    exact ((Bounds.of_subsingleton
      (((CompactSupports.et _ (ZMod l)).eval M i).surjective.subsingleton :
        Subsingleton ((Cx.fiber (Et.pull (ZMod l) z)).H i))).power_fiber a).van trivial
  constructor
  · intro a i hi
    change Function.Injective ((Et.pull (ZMod (l^a)) z).H i)
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,rfl⟩ := ((Cx.fiber.les _).mid _ x).mp hx
    rw [(van a hi).elim y 0, map_zero]
  · intro a i hi x
    exact ((Cx.fiber.les _).right rfl x).mp ((van a hi).elim ..)

/-! ## Compactifiables and the proper case -/

section
open TopologicalSpace
variable [CompactSupports.EtSetup.{0}] [AffineDuality] [IsAlgClosed k]

theorem compact_any (X : SFT (Sp k)) [X.Compactifiable] (hl : (l : k) ≠ 0) :
    ∃ b : ℤ, ∀ i, Bounds (b < i) (compact l X i) := by
  suffices ∀ W : Closeds X.X, ∀ (A : SFT (Sp k)) (f : A ⟶ X)
      [IsClosedImmersion f.hom] (_ : (W : Set X.X) = Set.range f.hom),
      ∃ b : ℤ, ∀ i, Bounds (b < i) (compact l A i) by
    have closed : IsClosedImmersion (SFT.Hom.hom (𝟙 X)) := by rw [SFT.id_hom]; infer_instance
    exact this ⊤ X (𝟙 X) (Set.range_id.symm)
  intro W
  induction W using (wellFounded_lt (α := Closeds X.X)).induction with
  | h W ih =>
    intro A f _ w
    cases isEmpty_or_nonempty A.X with
    | inl _ => exact compact_affine A hl
    | inr nonempty =>
      obtain ⟨x⟩ := nonempty
      obtain ⟨U,hU,hx,-⟩ := exists_isAffineOpen_mem_and_subset
        (show x ∈ (⊤ : A.X.Opens) from trivial)
      let j := A.openImm U
      have : IsAffine (A.openSub U).X := hU
      obtain ⟨b,hb⟩ := compact_affine (A.openSub U) hl
      obtain ⟨Z,z,h⟩ : ∃ (Z : SFT (Sp k)) (z : Z ⟶ A), SFT.TruePair z j :=
        ⟨_,_,j.truePair_vanishingIdeal⟩
      have := h.closed
      have : IsClosedImmersion (z ≫ f).hom :=
        inferInstanceAs (IsClosedImmersion (z.hom ≫ f.hom))
      let V : Closeds X.X :=
        ⟨_,(z ≫ f).hom.isClosedEmbedding.isClosed_range⟩
      have lt : V < W := by
        change Set.range (z ≫ f).hom < (W : Set X.X)
        rw [w]
        refine lt_of_le_not_ge (Set.range_comp_subset_range z.hom f.hom) ?_
        intro e
        obtain ⟨y,hy⟩ := e (Set.mem_range_self (f := f.hom) x)
        have a : x ∈ Set.range j.hom := ⟨⟨x,hx⟩,rfl⟩
        rw [h.range] at a
        exact a ⟨y, f.hom.isClosedEmbedding.injective hy⟩
      obtain ⟨c,hc⟩ := ih _ lt Z (z ≫ f) rfl
      have := SFT.Compactifiable.of_immersion f
      exact ⟨max b c,fun i => Bounds.mid (((CompactSupports.et _ (ZMod l)).localization h).mid i)
        ((hb i).weaker (fun _ => by omega)) ((hc i).weaker (fun _ => by omega))⟩

theorem proper_finite (f : Y ⟶ Sp k) [IsProper f] (hl : (l : k) ≠ 0) :
    EtaleRealization.IsFinite Y l := by
  let T := @SFT.mk _ _ f ⟨⟩
  have : IsProper T.π := inferInstanceAs (IsProper f)
  have := SFT.Compactifiable.of_proper T
  obtain ⟨b,hb⟩ := compact_any T hl
  exact isFinite_of_bounds
    ⟨b,fun i => (hb i).image ((CompactSupports.et _ (ZMod l)).bijective_forget T i).2⟩
end
open TopologicalSpace

/-! ## Smooth schemes by Mayer-Vietoris -/

lemma glue_on_basis (Y : Scheme.{0}) [NoetherianSpace Y]
    (B P : Y.Opens → Prop)
    (cov : ∀ x : Y, ∃ U, B U ∧ x ∈ U)
    (inter : ∀ U V, B U → B V → B (U ⊓ V))
    (base : ∀ U, B U → P U)
    (emp : P ⊥)
    (union : ∀ U V, P U → P V → P (U ⊓ V) → P (U ⊔ V)) :
    P ⊤ := by
  let Q U := P U ∧ ∀ V, B V → P (U ⊓ V)
  obtain ⟨U,⟨hu,huv⟩,max⟩ := exists_maximal_of_wellFoundedGT Q
    ⟨⊥,emp,fun _ _ => by rwa [bot_inf_eq]⟩
  have e : U = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨V,hv,hx⟩ := cov x
    have q : Q (U ⊔ V) := by
      refine ⟨union U V hu (base V hv) (huv V hv), fun W hw => ?_⟩
      rw [inf_sup_right]
      apply union _ _ (huv _ hw) (base _ (inter _ _ hv hw))
      rw [inf_assoc, inf_eq_right.mpr (inf_le_right : V ⊓ W ≤ W)]
      exact huv _ (inter _ _ hv hw)
    exact (le_sup_right.trans (max q le_sup_left)) hx
  exact e ▸ hu

def OrdinaryBounds (k : Type) [Field k] (Y : Scheme.{0}) : Prop :=
  ∃ b : ℤ, ∀ l : ℕ, [Fact l.Prime] → (l : k) ≠ 0 →
    ∀ i, Bounds (b < i) (cohom (ZMod l) Y i)

lemma ordinary_glue (U V : Y.Opens)
    (hu : OrdinaryBounds k U.toScheme)
    (hv : OrdinaryBounds k V.toScheme)
    (hw : OrdinaryBounds k (U ⊓ V : Y.Opens).toScheme) :
    OrdinaryBounds k (U ⊔ V : Y.Opens).toScheme := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  obtain ⟨c,hc⟩ := hw
  refine ⟨max (max a b) (c+1), fun l _ h i => ?_⟩
  have m := isCart_nis (ZMod l)
    (isPullback_opens_inf_le le_sup_left le_sup_right)
    (IsOpenExcision.union U V).isNisExcision
  exact Bounds.mid (m.les.left (sub_add_cancel i 1))
    ((hc l h _).weaker (fun _ => by omega))
    (Bounds.image (.prod
      ((ha l h i).weaker (fun _ => by omega))
      ((hb l h i).weaker (fun _ => by omega))) (Cx.prod.HEquiv _ _ i).symm.surjective)

variable [CompactSupports.EtSetup.{0}] [AffineDuality] [Purity] [IsAlgClosed k]

theorem smooth_bounds (X : SFT (Sp k)) [Smooth X.π] :
    OrdinaryBounds k X.X := by
  let B (U : X.X.Opens) := IsAffineOpen U ∧ ∃ r, ∀ x ∈ U, X.π.rdim x = r
  let P (U : X.X.Opens) := OrdinaryBounds k U.toScheme
  suffices P ⊤ by
    obtain ⟨b,hb⟩ := this
    exact ⟨b,fun l _ h i => (hb l h i).image
      ((qiso_pull_iso (l := l) X.X.topIso.hom).equiv i).symm.surjective⟩
  have base (U) : B U → P U := by
    rintro ⟨a,r,h⟩
    have : IsAffine (X.openSub U).X := a
    have : SmoothOfRelativeDimension r (X.openSub U).π := by
      change SmoothOfRelativeDimension r (U.ι ≫ X.π)
      refine Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance,fun x => ?_⟩
      rw [(U.ι.smoothAt _).rdim_comp (X.π.smoothAt _), U.ι.rdim_of_etale, zero_add]
      exact h _ x.prop
    exact ⟨_,fun _ _ => ordinary_affine (X.openSub U) r⟩
  refine glue_on_basis X.X B P ?_ ?_ base
    (base _ ⟨isAffineOpen_bot _,0,fun _ hx => False.elim hx⟩) ordinary_glue
  · intro x
    obtain ⟨s,hs,o,hx⟩ := mem_nhds_iff.mp (X.π.smoothAt x).eventually_rdim
    obtain ⟨U,a,xu,e⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⟨s,o⟩ : X.X.Opens) from hx)
    exact ⟨U,⟨a,X.π.rdim x, fun _ h => hs (e h)⟩,xu⟩
  · rintro U V ⟨a,r,h⟩ ⟨b,-⟩
    have : IsSeparated (Limits.terminal.from X.X) := by
      rw [← Limits.terminal.comp_from X.π]; infer_instance
    exact ⟨a.inf b,r,fun x hx => h x hx.1⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.FinitenessPD

/-! ## Assembly -/

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
open FinitenessPD AlgebraicGeometry

variable [AffineDuality] [Purity] [CompactSupports.EtSetup.{0}]

theorem Finiteness.assemblyStep : Finiteness where
  proper f _ := proper_finite f
  smooth f _ _ _ _ hl := by
    have : Smooth (SFT.mk _ f).π := inferInstanceAs (Smooth f)
    obtain ⟨b,hb⟩ := smooth_bounds (SFT.mk _ f)
    exact isFinite_of_bounds ⟨b,hb _ hl⟩

theorem Uniform.assemblyStep : Uniform where
  smooth f _ _ := by
    have : Smooth (SFT.mk _ f).π := inferInstanceAs (Smooth f)
    obtain ⟨b,hb⟩ := smooth_bounds (SFT.mk _ f)
    exact ⟨b,fun i hi l _ hl a => ((hb l hl i).power a).van hi⟩

theorem WeakLefschetz.assemblyStep [EtHomotopy] [AffineVanishing] :
    WeakLefschetz where
  wl hk _ _ _ f _ d z _ j _ h _ _ := FinitenessPD.wl hk f d z j h

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
