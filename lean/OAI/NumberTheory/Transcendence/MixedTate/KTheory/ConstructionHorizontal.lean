module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionMonoid
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionStabilization

/-!
# Weights in the split case

Compute a range of weights on the E₂ page for S of a split
exact category. The vertical homology (of the core of the
category of flags) is a graded module over the monoid of
components. Apply stabilization. For normalized chains of
coinvariants we use peeling: modulo high weights, projection
satisfies the biproduct relation by the doubling argument,
hence normalized terms beyond length one vanish modulo high
weights. The component calculation was made separately.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Simplicial Opposite

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
open Cx SC Stabilization

namespace Grade
open MonoidalCategory CartesianMonoidalCategory

variable {C D : PCat} {i j k : ℤ}

abbrev N (C : PCat) := nerve (Core C)
abbrev H (C : PCat) (i : ℤ) := rh (N C) i

def Nmap (F : C ⥤ D) : N C ⟶ N D := nerveMap F.core

abbrev run (F : C ⥤ D) : H C i →+ H D i := rhMap (Nmap F)

lemma agree {F G : C ⥤ D} (h : label F = label G) (i : ℤ) :
    run (i := i) F = run G := by
  obtain ⟨e⟩ := Label.exists_iso h
  exact barMap_H_nat e.core.hom i

lemma run_comp {E : PCat} (F : C ⥤ D) (G : D ⥤ E) (z : H C i) :
    run (F ⋙ G) z = run G (run F z) :=
  rhMap_comp (Nmap F) (Nmap G) _

def homogeneous (m : Label C) (x : H C i) :=
  ∃ a : C, m = label a ∧ ∃ z, autClass a i z = x

lemma homogeneous_map (F : C ⥤ D) {m : Label C} {x : H C i} :
    homogeneous m x → homogeneous (Label.map F m) (run F x) := by
  rintro ⟨a,rfl,z,rfl⟩
  exact ⟨_, rfl, _, (autClass_map F z).symm⟩

variable [IsExact C] [IsExact D] {J : Type} [SmallCategory J]

lemma lsum (F G : J ⥤ C) :
    label (stdSum F G) = label F * label G :=
  (Label.mul (stdSumData ..)).symm

lemma lsum_post (F G : J ⥤ C) (L : C ⥤ D) [L.Additive] :
    label (stdSum F G ⋙ L) = label (F ⋙ L) * label (G ⋙ L) :=
  (Label.mul ((stdSumData F G).push ((Functor.whiskeringRight _ _ _).obj L))).symm

def translate (a : C) : C ⥤ C :=
  stdSum ((Functor.const _).obj a) (𝟭 _)

lemma lt (a : C) :
    label (translate a) = label ((Functor.const _).obj a) * label (𝟭 C) :=
  lsum ..

lemma lt_post (a : C) (F : J ⥤ C) :
    label (F ⋙ translate a) = label ((Functor.const _).obj a) * label F :=
  lsum ((Functor.const _).obj a) F

def act (i : ℤ) : Label C → (H C i →+ H C i) :=
  Quotient.lift (fun a => run (translate a)) (fun a b h => agree (by
    rw [lt, lt, Label.iso ((Functor.const _).mapIso h.some)]) _)

lemma act_label (a : C) : act i (label a) = run (translate a) := rfl

lemma act_one (x : H C i) : act i 1 x = x := by
  change run (translate _) x = x
  rw [agree (G := 𝟭 C) (by rw [lt, Label.zero (Flags.dz (isZero_zero C)), one_mul])]
  exact rhMap_id x

lemma act_mul (m n : Label C) (x : H C i) :
    act i (m*n) x = act i m (act i n x) := by
  induction m using Label.induction with | label a =>
  induction n using Label.induction with | label b =>
  rw [Label.mul (BiprodData.std ..), act_label, act_label, act_label, ← run_comp]
  have : (Functor.const C (C := C)).Additive := ⟨by intros; ext; rfl⟩
  refine DFunLike.congr_fun (agree ?_ _) x
  rw [lt, lt_post, lt, ← Label.mul ((BiprodData.std ..).push (Functor.const C)), mul_assoc]

def moduleOf (C : PCat) [IsExact C] (i : ℤ) : Graded (Label C) (H C i) where
  homogeneous := homogeneous
  induction v z a gen := core_induction v z a (fun _ _ => gen _ _ ⟨_, rfl, _, rfl⟩)
  decompose f := by
    refine ⟨coreDesc (fun a => (f (label a)).comp (autClass a i)) ?_, ?_⟩
    · intro x y e z
      simp only [AddMonoidHom.comp_apply, autClass_conj, Label.iso e]
    · rintro _ _ ⟨a,rfl,z,rfl⟩
      exact coreDesc_autClass ..
  act := act i
  shift m n x h := by
    induction m using Label.induction with | label a =>
    induction n using Label.induction with | label b =>
    exact homogeneous_map (translate a) h
  one := act_one
  mul := act_mul

lemma maps (F : C ⥤ D) [F.Additive] (i : ℤ) :
    (moduleOf C i).Maps (moduleOf D i) (Label.map F) (run F) where
  deg := homogeneous_map F
  square m x := by
    induction m using Label.induction with | label a =>
    change run F (run (translate a) x) = run (translate (F.obj a)) (run F x)
    rw [← run_comp, ← run_comp]
    refine DFunLike.congr_fun (agree ?_ _) _
    rw [lt_post, translate, lsum_post, Label.iso (Functor.constComp ..)]
    rfl

def dup (C : PCat) [IsExact C] : C ⥤ C := stdSum (𝟭 C) (𝟭 C)

instance : (dup C).Additive := (PChain.double C).exact.add

lemma dup_maps (i : ℤ) :
    (moduleOf C i).Maps (moduleOf C i) (fun m => m*m) (run (dup C)) := by
  convert maps (dup C) i
  rename_i m
  induction m using Label.induction; rfl

abbrev V (C : PCat) [IsExact C] (i : ℤ) :=
  AddCommGrpCat.of (moduleOf C i).Coin

instance : Module ℚ (V C i) := inferInstanceAs (Module ℚ (moduleOf C i).Coin)

abbrev q (C : PCat) [IsExact C] (i : ℤ) : H C i →+ V C i :=
  (moduleOf C i).q

abbrev d (C : PCat) [IsExact C] (i : ℤ) : V C i →+ V C i :=
  (dup_maps i).coin

lemma invariant (a : C) (x : H C i) :
    q C i (run (translate a) x) = q C i x :=
  (moduleOf C i).invariant (label a) x

open PCat

def pack : N C ⊗ N D ⟶ N (pairCat C D) where
  app _ := ↾fun z => z.1.prod' z.2 ⋙ packCore _ _
  naturality _ _ _ := rfl

abbrev L : (pairCat C C) ⥤ C := (πL C C).F
abbrev R : (pairCat C C) ⥤ C := (πR C C).F

def μ (C : PCat) [IsExact C] : N C ⊗ N C ⟶ N C :=
  pack ≫ Nmap (stdSum L R)

lemma swap (F G K : C ⥤ C)
    (e : label (stdSum (C := C.carrier) L R ⋙ K) = label (stdSum (L ⋙ F) (R ⋙ G)))
    (z : rh (N C ⊗ N C) i) :
    rhMap (μ C ≫ Nmap K) z = rhMap ((Nmap F ⊗ₘ Nmap G) ≫ μ C) z := by
  change rhMap (pack ≫ Nmap (stdSum L R ⋙ K)) z =
    rhMap (pack ≫ Nmap (stdSum (L ⋙ F) (R ⋙ G))) z
  rw [rhMap_comp, rhMap_comp]
  exact DFunLike.congr_fun (agree e _) _

lemma swap_prod (F G K : C ⥤ C)
    (e : label (stdSum (C := C.carrier) L R ⋙ K) = label (stdSum (L ⋙ F) (R ⋙ G)))
    (h : i+j=k) (x : H C i) (y : H C j) :
    run K (rhProd (μ C) h x y) = rhProd (μ C) h (run F x) (run G y) := by
  rw [run, rhProd_apply, ← rhMap_comp, swap F G K e, rhMap_comp, rhMap_cross]
  rfl

lemma descend_bi {W : Type} [AddCommGroup W] [Module ℚ W]
    (p : H C i →+ H C j →+ W)
    (hl : ∀ a x y, p (run (translate a) x) y = p x y)
    (hr : ∀ a x y, p x (run (translate a) y) = p x y) :
    ∃ g : V C i →+ V C j →+ W, ∀ x y, p x y = g (q C i x) (q C j y) := by
  let r (x) : V C j →+ W := (moduleOf C j).lift (p x) (fun m y => by
    induction m using Label.induction with | label a => exact hr a x y)
  let k : H C i →+ V C j →+ W := AddMonoidHom.mk' r fun x y => by
    ext z
    obtain ⟨z,rfl⟩ := (moduleOf C j).surj z
    exact DFunLike.congr_fun (map_add p x y) z
  refine ⟨(moduleOf C i).lift k ?_, fun x y => rfl⟩
  intro m x
  induction m using Label.induction with | label a =>
  ext z
  obtain ⟨z,rfl⟩ := (moduleOf C j).surj z
  exact hl a x z

omit [IsExact C] in
lemma run_id (x : H C i) : run (𝟭 C) x = x := rhMap_id x
lemma dbl_μ : dbl (μ C) = Nmap (dup C) := rfl

open scoped ZeroObject

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma doubling (C : PCat) [IsExact C] : Doubling (μ C) (q C) (d C) where
  inhabited := ⟨nerveEquiv.symm ⟨0⟩⟩
  surj i := (moduleOf C i).surj
  dbl_q _ := rfl
  comm z := swap (dup C) (dup C) (dup C) (by rw [lsum_post, lsum]) z
  left x y := by
    obtain ⟨⟨a⟩,rfl⟩ := nerveEquiv.symm.surjective x
    rw [rhProd_apply, rhCross_point_left, ← rhMap_comp]
    exact invariant a y
  right x y := by
    obtain ⟨⟨a⟩,rfl⟩ := nerveEquiv.symm.surjective y
    rw [rhProd_apply, rhCross_point_right, ← rhMap_comp]
    change q _ _ (run (stdSum (𝟭 C) ((Functor.const _).obj a)) x) = _
    rw [agree (G := translate a) (by rw [lt, lsum, mul_comm]), invariant]
  mul {i j k} h := by
    refine descend_bi ((rhProd (μ C) h).compr₂ (q C k)) ?_ ?_
    · intro a x y
      have e := swap_prod (translate a) (𝟭 C) (translate a)
        (by rw [lt_post, lsum, lsum, lt_post, mul_assoc]; rfl) h x y
      rw [run_id] at e
      exact (congrArg _ e).symm.trans (invariant a _)
    · intro a x y
      have e := swap_prod (𝟭 C) (translate a) (translate a)
        (by rw [lt_post, lsum, lsum, lt_post, mul_left_comm]; rfl) h x y
      rw [run_id] at e
      exact (congrArg _ e).symm.trans (invariant a _)

abbrev via {I : Type} [Groupoid.{0} I] (F : I ⥤ C) : nerve I ⟶ N C :=
  nerveMap (Core.functorToCore F)

lemma via_sum {I : Type} [Groupoid.{0} I] (F G : I ⥤ C) :
    CartesianMonoidalCategory.lift (via F) (via G) ≫ μ C =
      via (stdSum F G) := by
  rfl

lemma additive {W : Type} [AddCommGroup W] (hi : i < 0)
    (f : V C i →+ W) (hf : ∀ x, InWeights (d C i) (Set.Ici 2) x → f x = 0) :
    IsAdditive (C := C.carrier) (f.comp (q C i)) := by
  intro I _ F G L b x
  rw [barMap_H_nat (TraceK.toCoreHom (b.iso (stdSumData ..)))]
  simp only [AddMonoidHom.comp_apply]
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  have m := (doubling C).mixed hi
    (rhMap (CartesianMonoidalCategory.lift (via F) (via G)) x)
  simp only [← rhMap_comp, via_sum, lift_fst, lift_snd] at m
  exact hf _ m

/-! Criterion for the normal range. For length zero use all
weights. For positive length and degree zero use that degenerate
chains already surject onto coinvariants in degree zero. -/

lemma of_zero (p : V C 0 →+ V C 0) (F : C ⥤ C)
    (hp : ∀ x, p (q C 0 (run F x)) = 0)
    (x : H C 0) :
    p (q C 0 x) = 0 := by
  induction x using rhPoint_induction with
  | zero => simp
  | add => simp [*]
  | point x r =>
    rw [map_rat_smul, map_rat_smul,
      (doubling C).point_eq x ((Nmap F).app _ x), ← rhMap_point]
    rw [show rhMap (Nmap F) (rhPoint x) = run F _ from rfl, hp, smul_zero]

open Flags

abbrev QCat (C : PCat) (n : ℕ) := cat ⦋n⦌ C

lemma range (sp : SplitExact C) (n : ℕ)
    (p : V (QCat C n) i →+ V (QCat C n) i)
    (comm : ∀ z, d _ _ (p z) = p (d _ _ z))
    (deg : ∀ α : ⦋n⦌ ⟶ ⦋n⦌, ¬Mono α →
      ∀ x, p (q _ _ (run (res C α).F x)) = 0)
    (x : H (QCat C n) i) :
    InWeights (d _ _) (Set.Ici (min 2 n)) (p (q _ _ x)) := by
  cases n with
  | zero => exact ((doubling _).all _).mono (by simp)
  | succ n =>
    obtain hi|rfl|hi := gt_trichotomy i 0
    · rw [(rh_pos hi).allEq x 0, map_zero, map_zero]
      exact .zero
    · rw [of_zero p _ (deg _ (Peel.lo_deg n))]
      exact .zero
    obtain hn|rfl := (Nat.zero_le n).lt_or_eq
    · rw [min_eq_left (by omega)]
      let T := weightSpace (d (QCat C (n+1)) i) (Set.Ici 2)
      let f := T.mkQ.toAddMonoidHom.comp p
      apply (Submodule.Quotient.mk_eq_zero T).mp
      refine Peel.vanishes sp hn (f.comp (q (QCat C (n+1)) i)) (additive hi f ?_) ?_ x
      · exact fun _ h => (Submodule.Quotient.mk_eq_zero T).mpr (h.map p comm)
      · intro α ha y
        exact (congrArg _ (deg _ ha y)).trans (map_zero T.mkQ)
    · exact (doubling _).positive hi _

end Grade

/-! ## Application -/

namespace Horizontal
open Grade Flags

variable {C D : PCat} {i : ℤ} {n : ℕ}

@[implicit_reducible] def row (C : PCat) (i : ℤ) : SA where
  obj t := H (cat t.unop C) i
  map f := ConcreteCategory.ofHom (run (res C f.unop).F)
  map_id _ := by ext x; exact run_id x
  map_comp f g := by ext x; exact run_comp (res C f.unop).F (res C g.unop).F x

instance : SAScalar (row C i) ℚ where
  module t := inferInstanceAs (Module ℚ (H (cat t.unop C) i))
  map_smul {t u} f r x := map_rat_smul (M := H (cat t.unop C) i)
    (M₂ := H (cat u.unop C) i) (run (i := i) (res C f.unop).F) r x

def pushData (a : SimplexCategory) {f g k : C ⟶ D} (b : BiprodData f.F g.F k.F) :
    BiprodData (push a f).F (push a g).F (push a k).F where
  inl := pushHom b.inl
  inr := pushHom b.inr
  fst := pushHom b.fst
  snd := pushHom b.snd
  inl_fst := by ext X s; exact (b.app (X.obj.obj s)).inl_fst
  inl_snd := by ext X s; exact (b.app (X.obj.obj s)).inl_snd
  inr_fst := by ext X s; exact (b.app (X.obj.obj s)).inr_fst
  inr_snd := by ext X s; exact (b.app (X.obj.obj s)).inr_snd
  total := by ext X s; exact (b.app (X.obj.obj s)).total

variable [IsExact C]

lemma push_dup (a) :
    run (i := i) (push a (PChain.double C)).F = run (dup (cat a C)) := by
  apply agree
  rw [dup, lsum]
  exact (Label.mul (pushData a (PCat.plusData (𝟙 C) (𝟙 C)))).symm

def square (C : PCat) [IsExact C] (i : ℤ) : row C i ⟶ row C i where
  app t := ConcreteCategory.ofHom (run (dup (cat t.unop C)))
  naturality t u f := by
    ext x
    change run (dup _) (run (res C f.unop).F x) = run (res C f.unop).F (run (dup _) x)
    rw [← push_dup, ← push_dup, ← run_comp, ← run_comp]
    rfl

@[implicit_reducible] def sys (C : PCat) [IsExact C] (i : ℤ) :
    System (labels C) (row C i) where
  mul := labels.map_mul
  v t := moduleOf (cat t.unop C) i
  compat f := have := (res C f.unop).exact.add; maps (res C f.unop).F _

lemma mapsSq : (sys C i).Maps (labels.double C) (square C i) :=
  fun _ => dup_maps _

lemma normalComm {X : SA} (f : X ⟶ X) (x : X _⦋n⦌) :
    f.app _ (normalAt X x) = normalAt X (f.app _ x) := by
  have := Hom.congr_f (normal_nat f) (place X rfl x)
  simp only [Hom.comp_f, AddMonoidHom.comp_apply, simpMap_place, normal_place] at this
  exact (place X rfl).injective this.symm

lemma rangeSq (sp : SplitExact C) :
    (mapsSq (C := C) (i := i)).NormalRange := by
  intro n x
  refine Grade.range sp n (i := i) (normalAt (sys C i).coin) (normalComm mapsSq.coin) ?_ x
  intro α h y
  exact normalAt_degenerate _ α h ((sys C i).project.app _ y)

/-- E₂ is high-weight beyond column 1. -/
theorem weights (sp : SplitExact C) (hn : 2 ≤ n) (x : (simpCx (row C i)).H (-(n:ℤ))) :
    InWeights ((simpMap (square C i)).H _) {m | m ≠ 1} x :=
  (mapsSq.weights (fun _ => labels.d_weight sp) (rangeSq sp) n x).mono
    (by rw [min_eq_left hn]; simp [Set.subset_def]; omega)

open Raw

omit [IsExact C] in
lemma boundary_row (x : (slice ⦋n+1⦌ C).H i) :
    boundary (row C i) x = ((tower C).d n).H i x := by
  rw [boundary_apply, BackSemi.d, Semi.alt_H, Semi.alt_apply]
  rfl

abbrev dbl (C : PCat) [IsExact C] := tmap (PChain.double C)

lemma square_eq :
    ((square C i).app (op ⦋n⦌)).hom = ((dbl C).app n).H i :=
  (push_dup _).symm

end Horizontal

section
variable {X : Cx} [X.Scalar ℚ] {i : ℤ} {x y : X.E i}

lemma cycle_cut (hx : X.Cycle x) (hy : X.Cycle y) (n : ℕ) :
    X.Cycle (cut n x y) :=
  (hx.sub (hy.smul _)).smul _

lemma cl_cut (hx : X.Cycle x) (hy : X.Cycle y) (n : ℕ) :
    X.cl (cut n x y) = cut n (X.cl x) (X.cl y) := by
  rw [cut, cl_smul _ (hx.sub (hy.smul _)), cl_sub hx (hy.smul _), cl_smul _ hy]
  rfl

lemma eliminate_to_bdry {d : X ⟶ X} (hx : X.Cycle x)
    (hw : InWeights (d.H i) {m | m ≠ 1} (X.cl x))
    (P : X.E i → Prop) (hp : P x)
    (step : ∀ x, P x → ∀ n, n ≠ 1 → P (cut n (d.f i x) x)) :
    ∃ z, X.Bdry z ∧ P z := by
  obtain ⟨z,hz,e,h⟩ := hw.eliminate (fun t => ∃ z, X.Cycle z ∧ X.cl z = t ∧ P z) ⟨x,hx,rfl,hp⟩
    (by
      rintro _ ⟨y,hy,rfl,py⟩ n hn
      exact ⟨_, cycle_cut (hy.map _) hy _, by rw [cl_cut (hy.map _) hy, Hom.H_cl _ hy], step y py n hn⟩)
  exact ⟨z, (cl_eq_zero hz).mp e, h⟩
end

/-- Consequence of the weight bound that does not reference
the presentation of the E₂ page. -/
def ClearsHigh {X : ℕ → Cx} [∀ n, (X n).Scalar ℚ] {T : BackTower X}
    (g : T.Hom T) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (i : ℤ) (x : (X (n+1)).H i),
    (T.d n).H i x = 0 →
    ∀ (P : (X (n+1)).H i → Prop), P x →
      (∀ y, P y → ∀ m, m ≠ 1 → P (cut m ((g.app _).H i y) y)) →
      ∃ z, P ((T.d (n+1)).H i z)

namespace Horizontal

theorem clears {C : PCat} [IsExact C] (sp : SplitExact C) :
    ClearsHigh (dbl C) := by
  intro n hn i x hx P h step
  have c : (simpCx (row C i)).Cycle (place _ rfl x) := by
    rwa [cycle_place_iff, boundary_row]
  obtain ⟨_,b,y,py,rfl⟩ := eliminate_to_bdry c (weights sp (by omega) _)
    (fun z => ∃ y, P y ∧ z = place _ rfl y) ⟨x,h,rfl⟩
    (by
      rintro _ ⟨z,pz,rfl⟩ m hm
      refine ⟨_, step z pz m hm, ?_⟩
      rw [simpMap_place, map_cut]
      rw [← square_eq])
  rw [bdry_iff (i := -((n+2:ℕ):ℤ)) (by omega)] at b
  obtain ⟨z,hz⟩ := b
  obtain ⟨z,rfl⟩ := (place _ rfl).surjective z
  rw [d_place, boundary_row] at hz
  exact ⟨z, (place _ rfl).injective hz ▸ py⟩

end Horizontal
end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
