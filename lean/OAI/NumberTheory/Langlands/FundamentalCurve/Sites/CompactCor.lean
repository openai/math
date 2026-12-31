module

public import Mathlib.Topology.Separation.CompletelyRegular
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Torsor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Glue
import Mathlib.Topology.Algebra.ProperAction.Basic
import OAI.NumberTheory.Langlands.QuotientSeparation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

namespace CompactCor

variable (P : Torsor D G) (φ : G →ₜ* H)

/-- Section of a pushforward torsor, via coordinates in every local frame. -/
@[ext]
structure Row (X : D.Test) where
  v {Y : D.Test} (f : Y ⟶ X) (p : P.obj Y) : C(Y.base.space, H)
  nat {Y Z : D.Test} (f : Y ⟶ X) (p : P.obj Y) (g : Z ⟶ Y) (x) :
    v f p (locMap g x) = v (g ≫ f) (P.res g p) x
  change {Y : D.Test} (f : Y ⟶ X) (p q : P.obj Y) (x) :
    v f p x = φ (P.coord p q x) * v f q x

variable {P φ}

def Row.res (f : X ⟶ Y) (s : Row P φ Y) : Row P φ X where
  v g := s.v (g ≫ f)
  nat g p h x := by rw [s.nat, Category.assoc]
  change g := s.change _

def Row.act (s : Row P φ X) (a : C(X.base.space, H)) : Row P φ X where
  v f p := s.v f p * a.comp (locMap f)
  nat f p g x := by simp [s.nat]
  change f p q x := by rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply,
    s.change f p q, mul_assoc]

variable (P φ)

def presheaf : D.Psh where
  obj X := Row P φ X.unop
  map f := ↾Row.res f.unop
  map_id X := by
    ext s Y f p x
    change s.v (f ≫ 𝟙 _) p x = _
    rw [Category.comp_id]; rfl
  map_comp f g := by
    ext s Y h p x
    exact congrArg (fun f => s.v f p x) (Category.assoc ..).symm

variable [IsSite D] {M : Type} [TopologicalSpace M]

private theorem localExt {u v : C(X.base.space, M)}
    (h : Locally X (fun _ f => ∀ x, u (locMap f x) = v (locMap f x))) : u = v :=
  congrArg ULift.down (Locally.eq (isSheaf_bracket D M) (s := ⟨u⟩) (t := ⟨v⟩)
    (h.mono fun _ _ e => ULift.ext _ _ (ContinuousMap.ext e)))

omit [IsSite D] [IsTopologicalGroup H] in
private theorem same {S : Sieve X} (t : Presieve.FamilyOfElements (presheaf P φ) S.arrows)
    {f g : Y ⟶ X} (h : f = g) (hf hg) : t f hf = t g hg := by subst g; rfl

omit [IsTopologicalGroup H] in
/-- Glue individual components of compatible rows. -/
private theorem component {S : Sieve X} (hs : S ∈ D.J X)
    (t : Presieve.FamilyOfElements (presheaf P φ) S.arrows) (ht : t.SieveCompatible)
    (f : Y ⟶ X) (p : P.obj Y) :
    ∃ u : C(Y.base.space, H), ∀ Z (g : Z ⟶ Y) (h : S (g ≫ f)) x,
      u (locMap g x) = Row.v (t _ h) (𝟙 Z) (P.res g p) x := by
  let a : Presieve.FamilyOfElements (bracket D H) (S.pullback f).arrows :=
    fun Z g h => ⟨Row.v (t (g ≫ f) h) (𝟙 Z) (P.res g p)⟩
  obtain ⟨u, hu, -⟩ := ((isSheaf_iff_isSheaf_of_type ..).mp (isSheaf_bracket D H))
    (S.pullback f) (D.J.pullback_stable f hs) a
    ((Presieve.compatible_iff_sieveCompatible _).mpr (by
      intro Z W g i h
      refine ULift.ext _ _ (ContinuousMap.ext fun x => ?_)
      symm
      let hh : S ((i ≫ g) ≫ f) := (S.pullback f).downward_closed h i
      change Row.v (t (g ≫ f) h) (𝟙 Z) (P.res g p) (locMap i x) =
        Row.v (t _ hh) _ _ _
      erw [same P φ t (Category.assoc ..) hh (S.downward_closed (f := g ≫ f) h i),
        ht _ _ h, Row.nat, P.res_comp]
      change _ = Row.v (t (g ≫ f) h) (𝟙 W ≫ i) _ _
      rw [Category.comp_id, Category.id_comp]))
  exact ⟨u.down, fun Z g h x => congrArg (fun v => v.down x) (hu g h)⟩

theorem isSheaf : Presheaf.IsSheaf D.J (presheaf P φ) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hs t ht
  rw [Presieve.compatible_iff_sieveCompatible] at ht
  choose u hu using fun (Y : D.Test) (f : Y ⟶ X) (p : P.obj Y) =>
    component P φ hs t ht f p
  let z : Row P φ X := {
    v := u _
    nat := by
      intro Y Z f p g
      have e : (u _ f p).comp (locMap g) = u _ (g ≫ f) (P.res g p) := by
        apply localExt
        refine Locally.of_sieve (D.J.pullback_stable (g ≫ f) hs) ?_
        intro W i hi x
        have h : S ((i ≫ g) ≫ f) := by rw [Category.assoc]; exact hi
        rw [hu _ _ _ _ i hi, ContinuousMap.comp_apply]
        rw [← ContinuousMap.comp_apply (locMap g) (locMap i), ← locMap_comp,
          hu _ _ _ _ (i ≫ g) h, same P φ t (Category.assoc ..) h hi, P.res_comp]
      exact DFunLike.congr_fun e
    change := by
      intro Y f p q
      let c := (⟨φ, φ.continuous⟩ : C(G, H))
      have e : u _ f p = (c.comp (P.coord p q)) * u _ f q := by
        apply localExt
        refine Locally.of_sieve (D.J.pullback_stable f hs) ?_
        intro Z g hg x
        erw [ContinuousMap.mul_apply, hu _ _ _ _ g hg, hu _ _ _ _ g hg,
          Row.change (q := P.res g q), P.coord_res]
        rfl
      exact DFunLike.congr_fun e }
  refine ⟨z, ?_, ?_⟩
  · intro Y f hf
    change z.res f = t f hf
    ext Z g p x
    change u Z (g ≫ f) p x = _
    have h := S.downward_closed hf g
    have e := hu _ (g ≫ f) p _ (𝟙 Z) (S.downward_closed h _) x
    rw [same P φ t (Category.id_comp _) _ h, ht f g hf, P.res_id, locMap_id] at e
    change u Z (g ≫ f) p x = Row.v (t f hf) (𝟙 Z ≫ g) p x at e
    rwa [Category.id_comp] at e
  · intro y hy
    apply Row.ext
    funext Y f p
    apply localExt
    refine Locally.of_sieve (D.J.pullback_stable f hs) ?_
    intro Z g hg x
    change _ = u Y f p (locMap g x)
    erw [hu _ _ _ _ g hg, Row.nat, ← hy _ hg]
    change _ = Row.v y (𝟙 Z ≫ g ≫ f) _ _
    rw [Category.id_comp]
omit [IsSite D] in
theorem desc {F : D.Psh} (hF : Presheaf.IsSheaf D.J F)
    (v : ∀ {Y : D.Test}, (Y ⟶ X) → P.obj Y → SAt F Y)
    (inv : ∀ Y (f : Y ⟶ X) p q, v f p = v f q)
    (nat : ∀ Y (f : Y ⟶ X) p Z (g : Z ⟶ Y), rsec F g (v f p) = v (g ≫ f) (P.res g p)) :
    ∃ t : SAt F X, ∀ Y (f : Y ⟶ X) p, rsec F f t = v f p := by
  obtain ⟨t, ht, -⟩ := existsUnique_glue (X := X) hF (fun _ f s => ∃ p, v f p = s)
    ((P.inhabit X).mono fun _ _ ⟨p⟩ => ⟨_, p, rfl⟩)
    (by rintro Y f _ ⟨p, rfl⟩ Z g; exact ⟨_, (nat ..).symm⟩)
    (by rintro Y f _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact inv ..)
  exact ⟨t, fun _ f p => ht f _ ⟨p, rfl⟩⟩

def unitRow (p : P.obj X) : Row P φ X where
  v f q := (⟨φ, φ.continuous⟩ : C(G, H)).comp (P.coord q (P.res f p))
  nat f q g x := by rw [P.res_comp, P.coord_res]; rfl
  change f q r x := by
    rw [← P.coord_mul q r]
    exact φ.map_mul _ _

set_option backward.isDefEq.respectTransparency.types false in
def extension : Torsor D H where
  presheaf := presheaf P φ
  isSheaf := isSheaf P φ
  act := Row.act
  act_one := by
    intro X p
    change Row.act p _ = _
    ext
    exact mul_one _
  act_mul := by
    intro X p a b
    change Row.act p _ = _
    ext
    exact (mul_assoc ..).symm
  natural := by
    intro X Y f p a
    change Row.res _ _ = _
    ext Z g q x
    change Row.v p _ _ _ * a (locMap (g ≫ f) x) = _
    rw [locMap_comp]
    rfl
  inhabit X := (P.inhabit X).mono fun _ _ ⟨p⟩ => ⟨unitRow P φ p⟩
  regular := by
    intro X s
    refine ⟨?_, ?_⟩
    · intro a b e
      apply localExt
      refine (P.inhabit X).mono ?_
      rintro Y f ⟨p⟩ x
      exact mul_left_cancel (a := Row.v s f p x) (congrArg (fun t => Row.v t f p x) e)
    · intro t
      obtain ⟨a, ha⟩ := desc P (X := X) (isSheaf_bracket D H)
        (fun f p => ⟨(Row.v s f p)⁻¹ * Row.v t f p⟩)
        (by
          intro Y f p q
          refine ULift.ext _ _ (ContinuousMap.ext fun x => ?_)
          simp [Row.change (p := p) (q := q), mul_assoc])
        (by
          intro Y f p Z g
          refine ULift.ext _ _ (ContinuousMap.ext fun x => ?_)
          change (Row.v s f p (locMap g x))⁻¹ * Row.v t f p (locMap g x) = _
          rw [Row.nat, Row.nat]
          rfl)
      refine ⟨a.down, ?_⟩
      change Row.act s _ = _
      ext Y f p x
      exact (eq_inv_mul_iff_mul_eq).mp (congrArg (fun y => y.down x) (ha Y f p))


omit [IsSite D] in
theorem descend {F : D.Psh} (hF : Presheaf.IsSheaf D.J F)
    (v : ∀ X, P.obj X → SAt F X)
    (inv : ∀ X p q, v X p = v X q)
    (nat : ∀ X p Y (f : Y ⟶ X), rsec F f (v X p) = v Y (P.res f p)) :
    ∃ s : (X : D.Test) → SAt F X, (∀ X p, s X = v X p) ∧
      ∀ X Y (f : Y ⟶ X), rsec F f (s X) = s Y := by
  choose s hs using fun X => desc (X := X) P hF (fun _ => v _)
    (fun _ _ => inv _) (fun _ _ => nat _)
  refine ⟨s, fun X p => (rsec_id F _).symm.trans (hs X X (𝟙 _) p), ?_⟩
  intro X Y f
  apply Locally.eq hF
  refine (P.inhabit Y).mono ?_
  rintro Z g ⟨p⟩
  rw [← rsec_comp, hs X _ _ p, hs Y _ _ p]

structure Splits where
  val (X : D.Test) (p : P.obj X) : C(X.base.space, H)
  nat : ∀ X p Y (f : Y ⟶ X) x, val X p (locMap f x) = val Y (P.res f p) x
  eqn : ∀ X p q x, val X p x = φ (P.coord p q x) * val X q x

theorem splits [MetrizableSpace H] (h : SimpleSite D) : Nonempty (Splits P φ) := by
  obtain ⟨s, hs⟩ := h.section_exists (extension P φ)
  change ∀ X, Row P φ X at s
  refine ⟨⟨fun X => (s X).v (𝟙 X), ?_, ?_⟩⟩
  · intro X p Y f x
    rw [Row.nat, ← hs f]
    change _ = (s X).v (𝟙 Y ≫ f) _ _
    rw [Category.comp_id, Category.id_comp]
  · exact fun X => (s X).change _

end CompactCor

/-- fc:over:compact, constancy for completely regular Hausdorff targets. -/
theorem SimpleSite.constant_regular (h : SimpleSite D)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompletelyRegularSpace M]
    (s : (X : D.Test) → C(X.base.space, M))
    (nat : ∀ {X Y : D.Test} (f : X ⟶ Y) x, s Y (locMap f x) = s X x) :
    ∃! m, ∀ X x, s X x = m := by
  have : ∃ X : D.Test, Nonempty X.base.space := by
    by_contra! e
    obtain ⟨a, -, u⟩ := h.constant (M := ℝ) (fun _ => 0) (by intros; rfl)
    have l (b : ℝ) : b = a := u b fun X x => (e X).false x |>.elim
    exact zero_ne_one ((l 0).trans (l 1).symm)
  obtain ⟨X, x⟩ := this
  obtain ⟨x⟩ := x
  refine ⟨s X x, ?_, fun m e => (e X x).symm⟩
  intro Y y
  by_contra ne
  obtain ⟨f, c, a, b⟩ := CompletelyRegularSpace.completely_regular _ _ isClosed_singleton ne
  obtain ⟨m, e, -⟩ := h.constant (fun X => ⟨f ∘ s X, c.comp (s X).continuous⟩)
    (fun g x => congrArg f (nat ..))
  exact zero_ne_one (a.symm.trans ((e Y y).trans ((e X x).symm.trans (b rfl))))

namespace CompactCor

/-- If after embedding in a larger compact group the torsor splits,
it splits itself: quotient value descends and is constant. -/
theorem reflects [IsSite D] (P : Torsor D G)
    [CompactSpace G] [CompactSpace H] [T2Space H] (φ : G →ₜ* H)
    (inj : Function.Injective φ) (h : SimpleSite D) (s : Splits P φ) :
    ∃ t : (X : D.Test) → P.obj X, ∀ {X Y : D.Test} (f : X ⟶ Y), P.res f (t Y) = t X := by
  let R := φ.toMonoidHom.range
  have : IsClosed (R : Set H) := (isCompact_range φ.continuous).isClosed
  have emb := φ.continuous.isClosedEmbedding inj
  let M := H ⧸ R
  let v (X) (p : P.obj X) : C(X.base.space, M) :=
    ⟨fun x => ↑((s.val X p x)⁻¹), QuotientGroup.continuous_mk.comp (s.val X p).continuous.inv⟩
  obtain ⟨w, loc, nat⟩ := descend P (isSheaf_bracket D M) (fun X p => ⟨v X p⟩)
    (by
      intro X p q
      refine ULift.ext _ _ (ContinuousMap.ext fun x => QuotientGroup.eq.mpr ?_)
      rw [inv_inv, s.eqn X p q, mul_inv_cancel_right]
      exact ⟨_, rfl⟩)
    (by
      intro X p Y f
      exact ULift.ext _ _ (ContinuousMap.ext fun x =>
        congrArg (fun r : H => (↑(r⁻¹) : M)) (s.nat ..)))
  obtain ⟨m, e, -⟩ := h.constant_regular (fun X => (w X).down)
    (fun f x => congrArg (fun y => y.down x) (nat _ _ f))
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective m
  have main (X) (p : P.obj X) (x) : ∃ g, φ g = s.val X p x * a := by
    have n := e X x
    rw [loc X p] at n
    have z := QuotientGroup.eq.mp
      (show (↑((s.val X p x)⁻¹) : M) = ↑a from n.trans ha.symm)
    rw [inv_inv] at z
    exact z
  choose g hg using main
  let b (X) (p : P.obj X) : C(X.base.space, G) := ⟨g X p, by
    apply emb.isInducing.continuous_iff.mpr
    have m' : φ.toContinuousMap ∘ g X p = fun x => s.val X p x * a := funext (hg X p)
    rw [m']
    exact (s.val X p).continuous.mul continuous_const⟩
  obtain ⟨t, -, ht⟩ := descend P P.isSheaf (fun X p => P.act p (b X p))
    (by
      intro X p q
      rw [P.act_eq_iff, P.coord_act_right]
      ext x
      apply inj
      change φ (g X p x) = φ (_ * g X q x)
      rw [map_mul, hg, hg, s.eqn X p q, mul_assoc])
    (by
      intro X p Y f
      change P.res f (P.act _ _) = _
      rw [P.res_act]
      congr 1
      ext x
      apply inj
      change φ (g X p _) = φ (g Y _ _)
      rw [hg, hg, s.nat])
  exact ⟨t, fun f => ht _ _ f⟩

end CompactCor

/-- fc:over:compact, torsor triviality for compact Hausdorff groups.
As in the manuscript use Lie quotients and Peter–Weyl; instead of
choosing compatible sections by compactness, any choices of sections
split over the whole product of the Lie quotients. Their value
modulo G must be constant by the first conclusion, so we can correct
them to a G-splitting. -/
theorem SimpleSite.section_compact [IsSite D] (h : SimpleSite D)
    [T2Space G] [CompactSpace G] (P : Torsor D G) :
    ∃ t : (X : D.Test) → P.obj X, ∀ {X Y : D.Test} (f : X ⟶ Y), P.res f (t Y) = t X := by
  let φ : G →ₜ* ((q : LieQuotient G) → q.G) :=
    { toFun := fun g q => q.proj g
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
      continuous_toFun := continuous_pi fun q => q.proj.continuous }
  refine CompactCor.reflects P φ ?_ h ?_
  · intro x y e
    by_contra ne
    obtain ⟨q, bad⟩ := LieQuotient.separates ne
    exact bad (congrFun e q)
  · let s (q : LieQuotient G) := (CompactCor.splits P q.proj h).some
    exact {
      val X p := ⟨_, continuous_pi fun q => ((s q).val X p).continuous⟩
      nat := fun _ _ _ _ _ => funext fun q => (s q).nat ..
      eqn := fun _ _ _ _ => funext fun q => (s q).eqn .. }

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
