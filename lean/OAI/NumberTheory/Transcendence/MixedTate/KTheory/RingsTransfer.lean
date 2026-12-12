module
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsProjective

/-!
# Transfer for additive invariants of projectives

An additive invariant assigns rational vector spaces to rings, functorially in additive
functors between the categories of projectives, respecting sums and natural isomorphisms.

We prove an elementary nilpotence lemma for any such invariant. In particular: for an
R-linear additive endofunctor F on projectives whose value on R is everywhere locally of
positive rank, the induced endomorphism is invertible. For this, we consider formal
differences of endofunctors and a matrix factorization expressing the local triviality
of such a difference. A 2-by-2 matrix trick, applied to products of differences, allows us
to combine triviality on different neighborhoods.

Applications here:

* transfer along a finite projective algebra and injectivity for pullback to a
  faithful such algebra;
* Galois descent for these extensions: the image is exactly the invariants;
* compatibility with finite products of rings.
-/

noncomputable section
open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory

@[expose] public section

structure ProjInvariant where
  val (R : Type) [CommRing R] : ModuleCat.{0} ℚ
  map {R S : Type} [CommRing R] [CommRing S]
    (F : ProjMod R ⥤ ProjMod S) [F.Additive] :
    val R →ₗ[ℚ] val S
  id (R : Type) [CommRing R] :
    map (𝟭 (ProjMod R)) = LinearMap.id
  comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (F : ProjMod R ⥤ ProjMod S) (G : ProjMod S ⥤ ProjMod T) [F.Additive] [G.Additive] :
    map (F ⋙ G) = (map G).comp (map F)
  iso {R S : Type} [CommRing R] [CommRing S]
    {F G : ProjMod R ⥤ ProjMod S} [F.Additive] [G.Additive] (e : F ≅ G) :
    map F = map G
  sum {R S : Type} [CommRing R] [CommRing S]
    {F G H : ProjMod R ⥤ ProjMod S} [F.Additive] [G.Additive] [H.Additive]
    (b : BiprodData F G H) :
    map H = map F + map G

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

open ProjMod
open scoped ZeroObject

namespace ProjInvariant

variable (K : ProjInvariant)

theorem zero_of_isZero {F : ProjMod R ⥤ ProjMod S} [F.Additive] (h : IsZero F) :
    K.map F = 0 := by
  have e := K.sum (.ofIsZero F h)
  exact (add_eq_left.mp e.symm)

@[simp] theorem zero : K.map (0 : ProjMod R ⥤ ProjMod S) = 0 :=
  K.zero_of_isZero (isZero_zero _)

def bc (φ : R →+* S) : K.val R →ₗ[ℚ] K.val S :=
  K.map (baseChange φ)

@[simp] theorem bc_id : K.bc (RingHom.id R) = LinearMap.id :=
  (K.iso (eqToIso baseChange_id)).trans (K.id R)

theorem bc_comp (φ : R →+* S) (ψ : S →+* T) :
    K.bc (ψ.comp φ) = (K.bc ψ).comp (K.bc φ) :=
  (K.iso (eqToIso (baseChange_comp ..))).trans (K.comp ..)

end ProjInvariant

namespace ProjMod

variable {X Y : ProjMod R}

def Links (r : R) (X Y : ProjMod R) : Prop :=
  ∃ (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = scalar r X ∧ g ≫ f = scalar r Y

namespace Links

variable {r : R}

theorem iff : Links r X Y ↔ Presented.Links r X.obj Y.obj :=
  ⟨fun ⟨f, g, hf, hg⟩ => ⟨f.hom, g.hom, congrArg (includeProj R).map hf,
      congrArg (includeProj R).map hg⟩,
    fun ⟨f, g, hf, hg⟩ => ⟨⟨f⟩, ⟨g⟩, ObjectProperty.hom_ext _ hf, ObjectProperty.hom_ext _ hg⟩⟩

theorem mul (h : Links r X Y) (s : R) : Links (r * s) X Y :=
  iff.mpr ((iff.mp h).mul s)

theorem zero : Links 0 X Y := ⟨0, 0, by simp, by simp⟩

theorem symm (h : Links r X Y) : Links r Y X := iff.mpr (iff.mp h).symm

theorem of_iso (h : Links r X Y) {Y' : ProjMod R} (e : Y ≅ Y') :
    Links r X Y' := by
  obtain ⟨f, g, hf, hg⟩ := h
  refine ⟨f ≫ e.hom, e.inv ≫ g, by simp [hf], ?_⟩
  rw [Category.assoc, ← Category.assoc g, hg, scalar_comm]
  simp

theorem iso (h : Links 1 X Y) : Nonempty (X ≅ Y) := by
  obtain ⟨f, g, hf, hg⟩ := h
  exact ⟨⟨f, g, hf.trans scalar_one, hg.trans scalar_one⟩⟩

end Links

variable {F G : ProjMod R ⥤ ProjMod R}

/-- Commutation with scalars. -/
def RLin (F : ProjMod R ⥤ ProjMod R) : Prop :=
  ∀ r X, F.map (scalar r X) = scalar r (F.obj X)

namespace RLin

theorem id : RLin (𝟭 (ProjMod R)) := fun _ _ => rfl

theorem zero : RLin (0 : ProjMod R ⥤ ProjMod R) :=
  fun _ _ => (Functor.zero_obj _).eq_of_src _ _

theorem comp (hf : RLin F) (hg : RLin G) : RLin (F ⋙ G) := by
  intro r X; simp [hf r, hg r]

theorem sum {H : ProjMod R ⥤ ProjMod R}
    (hf : RLin F) (hg : RLin G) (b : BiprodData F G H) :
    RLin H := by
  intro r X
  apply (b.app X).ext_to
  · exact (b.fst.naturality _).trans (by rw [hf r]; exact (scalar_comm ..).symm)
  · exact (b.snd.naturality _).trans (by rw [hg r]; exact (scalar_comm ..).symm)

variable [F.Additive] [G.Additive]

theorem extend_map (hf : RLin F) (hg : RLin G) (f : F.obj (line R) ⟶ G.obj (line R)) :
    ∃ a : F ⟶ G, a.app (line R) = f :=
  exists_natTrans f fun _ => by rw [hf _, hg _, scalar_comm]

theorem extend_iso (hf : RLin F) (hg : RLin G) (e : F.obj (line R) ≅ G.obj (line R)) :
    Nonempty (F ≅ G) :=
  (exists_natIso e fun _ => by rw [hf _, hg _, scalar_comm]).nonempty

end RLin

namespace Links

variable (a : F ⟶ G) (b : G ⟶ F) (f : X ⟶ Y) (g : Y ⟶ X)
variable {P M : ProjMod R}
variable (p : BiprodData (F.obj X) (G.obj Y) P) (m : BiprodData (F.obj Y) (G.obj X) M)

/-- Endpoints are the two biproducts `(F(X),G(Y))` and `(F(Y),G(X))`. The reverse
map uses the same prescription with `X` and `Y` exchanged: diagonal entries from the
pair of maps between `X` and `Y`, off-diagonal entries from the transformations between
`F` and `G`. -/
private def turn : P ⟶ M :=
  p.desc (m.lift (F.map f) (a.app X)) (m.lift (b.app Y) (- G.map g))

private theorem turn_turn (r s : R) (hF : RLin F) (hG : RLin G)
    (ha : ∀ X, a.app X ≫ b.app X = scalar s (F.obj X))
    (hb : ∀ X, b.app X ≫ a.app X = scalar s (G.obj X))
    (hf : f ≫ g = scalar r X) (hg : g ≫ f = scalar r Y) :
    turn a b f g p m ≫ turn a b g f m p = scalar (r + s) P := by
  apply p.ext_from
  · rw [← scalar_comm (r + s) p.inl]
    apply p.ext_to <;> simp [turn]
    rw [← F.map_comp, hf, hF _, ha, scalar_add]
  · rw [← scalar_comm (r + s) p.inr]
    apply p.ext_to <;> simp [turn]
    rw [hb, ← G.map_comp, hg, hG _, scalar_add, add_comm]

include p m in
/-- Combining two matrix factorizations. -/
theorem add [F.Additive] [G.Additive]
    (hF : RLin F) (hG : RLin G) {r s : R} (h : Links r X Y)
    (h' : Links s (F.obj (line R)) (G.obj (line R))) :
    Links (r + s) P M := by
  obtain ⟨f, g, hf, hg⟩ := h
  obtain ⟨a', b', ha, hb⟩ := h'
  obtain ⟨a, rfl⟩ := hF.extend_map hG a'
  obtain ⟨b, rfl⟩ := hG.extend_map hF b'
  have ha : a ≫ b = scalarNat s F := nat_ext_line ha
  have hb : b ≫ a = scalarNat s G := nat_ext_line hb
  exact ⟨_, _,
    turn_turn a b _ _ p m r s hF hG (NatTrans.congr_app ha) (NatTrans.congr_app hb) hf hg,
    turn_turn a b _ _ m p r s hF hG (NatTrans.congr_app ha) (NatTrans.congr_app hb) hg hf⟩

end Links

end ProjMod

private theorem additive_sum {A B : Type} [SmallCategory A] [Preadditive A]
    [SmallCategory B] [Preadditive B] {F G H : A ⥤ B}
    [F.Additive] [G.Additive] (b : BiprodData F G H) : H.Additive where
  map_add {X Y} f g := by
    apply (b.app Y).ext_to
    · change _ ≫ b.fst.app Y = _ ≫ b.fst.app Y
      simp
    · change _ ≫ b.snd.app Y = _ ≫ b.snd.app Y
      simp

private theorem additive_stdSum {A B : Type} [SmallCategory A] [Preadditive A]
    [SmallCategory B] [Preadditive B] [HasBinaryBiproducts B]
    (F G : A ⥤ B) [F.Additive] [G.Additive] :
    (stdSum F G).Additive :=
  additive_sum (stdSumData F G)

attribute [local instance] additive_stdSum

namespace ProjInvariant

variable (K : ProjInvariant)

/-- The set of `r` which admit R-linear functors `F`, `G` such that `F-G` acts by
an element satisfying `P`, and such that `F` and `G` are linked at `r`, i.e. have a
pair of transformations whose composites are `r` times the identity (checked on the line).
This is an ideal if `P` is multiplicatively closed, thanks to the matrix trick above. -/
private def Good (P : Module.End ℚ (K.val R) → Prop) (r : R) : Prop :=
  ∃ (F G : ProjMod R ⥤ ProjMod R) (_ : F.Additive) (_ : G.Additive),
    RLin F ∧ RLin G ∧ Links r (F.obj (line R)) (G.obj (line R)) ∧ P (K.map F - K.map G)

private theorem good_add {P : Module.End ℚ (K.val R) → Prop}
    (mul : ∀ ⦃a b⦄, P a → P b → P (a.comp b)) {r s : R}
    (hr : K.Good P r) (hs : K.Good P s) :
    K.Good P (r + s) := by
  obtain ⟨A, B, _, _, hA, hB, l, h⟩ := hr
  obtain ⟨F, G, _, _, hF, hG, l', h'⟩ := hs
  let p := stdSumData (A ⋙ F) (B ⋙ G)
  let m := stdSumData (B ⋙ F) (A ⋙ G)
  refine ⟨_, _, inferInstance, inferInstance,
    RLin.sum (hA.comp hF) (hB.comp hG) p,
    RLin.sum (hB.comp hF) (hA.comp hG) m,
    Links.add (F := F) (G := G) (p.app (line R)) (m.app (line R)) hF hG l l', ?_⟩
  rw [K.sum p, K.sum m, K.comp, K.comp, K.comp, K.comp]
  convert mul h' h using 1
  rw [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_sub]
  abel

private def goodIdeal (P : Module.End ℚ (K.val R) → Prop) (one : P LinearMap.id)
    (mul : ∀ ⦃a b⦄, P a → P b → P (a.comp b)) : Ideal R where
  carrier := Set.ofPred (K.Good P)
  zero_mem' :=
    ⟨_, _, inferInstance, inferInstance, RLin.id, RLin.zero, Links.zero,
      by rw [K.id, K.zero, sub_zero]; exact one⟩
  add_mem' := K.good_add mul
  smul_mem' a r h := by
    obtain ⟨F, G, _, _, hf, hg, l, h⟩ := h
    rw [smul_eq_mul, mul_comm]
    exact ⟨F, G, inferInstance, inferInstance, hf, hg, l.mul a, h⟩

/-- Nilpotence principle. Suppose locally at each maximal ideal we can arrange a difference
of endofunctors, trivial there, whose action satisfies P. If P contains the identity and
is closed under composition, then P holds for zero. -/
theorem local_zero (P : Module.End ℚ (K.val R) → Prop) (one : P LinearMap.id)
    (mul : ∀ ⦃a b⦄, P a → P b → P (a.comp b))
    (h : ∀ (m : Ideal R) [m.IsMaximal],
      ∃ (F G : ProjMod R ⥤ ProjMod R) (_ : F.Additive) (_ : G.Additive),
        RLin F ∧ RLin G ∧
        (∃ r ∉ m, Links r (F.obj (line R)) (G.obj (line R))) ∧ P (K.map F - K.map G)) :
    P 0 := by
  have eq : K.goodIdeal P one mul = ⊤ := by
    by_contra ne
    obtain ⟨m, _, le⟩ := Ideal.exists_le_maximal _ ne
    obtain ⟨F, G, _, _, hf, hg, ⟨r, hr, l⟩, hP⟩ := h m
    exact hr (le ⟨F, G, inferInstance, inferInstance, hf, hg, l, hP⟩)
  obtain ⟨F, G, _, _, hf, hg, l, hP⟩ := (Ideal.eq_top_iff_one _).mp eq
  obtain ⟨e⟩ := hf.extend_iso hg l.iso.some
  rwa [K.iso e, sub_self] at hP

theorem exists_scale (n : ℕ) :
    ∃ (F : ProjMod R ⥤ ProjMod R) (_ : F.Additive), RLin F ∧
      Nonempty (F.obj (line R) ≅ free R n) ∧
      K.map F = n • LinearMap.id := by
  induction n with
  | zero =>
    exact ⟨0, inferInstance, RLin.zero, ⟨(Functor.zero_obj _).iso free_isZero⟩, by simp⟩
  | succ n ih =>
    obtain ⟨F, _, hf, ⟨e⟩, h⟩ := ih
    let b := stdSumData F (𝟭 _)
    refine ⟨_, inferInstance, hf.sum RLin.id b,
      ⟨(b.app _).mapIso (freeSum R finSumFinEquiv) e (.refl _)⟩, ?_⟩
    rw [K.sum b, K.id, h, add_smul, one_smul]

/-- Computation on an R-linear functor whose rank-one input has free output. -/
theorem map_of_free {F : ProjMod R ⥤ ProjMod R} [F.Additive]
    (hf : RLin F) {n : ℕ} (e : F.obj (line R) ≅ free R n) :
    K.map F = n • LinearMap.id := by
  obtain ⟨G, _, hg, ⟨e'⟩, h⟩ := K.exists_scale (R := R) n
  rw [K.iso (hf.extend_iso hg (e ≪≫ e'.symm)).some, h]

section Invertible

variable {V : Type} [AddCommGroup V] [Module ℚ V] (f : V →ₗ[ℚ] V)

/-- Predicate on `a` used to test invertibility of `f`: acts by a nonzero scalar on
both ker and cokernel of `f`. (Includes the condition that `a` preserves ker and image.) -/
private def ScalarDefect (a : V →ₗ[ℚ] V) : Prop :=
  ∃ d : ℚ, d ≠ 0 ∧
    (∀ x, f x = 0 → a x = d • x) ∧ (∀ x, d • x - a x ∈ LinearMap.range f)

private theorem ScalarDefect.one : ScalarDefect f LinearMap.id :=
  ⟨1, one_ne_zero, by simp, by simp⟩

private theorem ScalarDefect.mul {a b : V →ₗ[ℚ] V}
    (ha : ScalarDefect f a) (hb : ScalarDefect f b) :
    ScalarDefect f (a.comp b) := by
  obtain ⟨d, hd, dk, dr⟩ := ha
  obtain ⟨e, he, ek, er⟩ := hb
  refine ⟨d * e, mul_ne_zero hd he, ?_, ?_⟩
  · intro x hx
    rw [LinearMap.comp_apply, ek x hx, dk, mul_smul]
    rw [map_smul, hx, smul_zero]
  · intro x
    rw [mul_smul, LinearMap.comp_apply,
      ← sub_add_sub_cancel _ (d • b x), ← smul_sub]
    exact add_mem (Submodule.smul_mem _ _ (er x)) (dr _)

private theorem ScalarDefect.degree {n : ℕ} (hn : n ≠ 0) :
    ScalarDefect f (n • LinearMap.id - f) :=
  ⟨n, by exact_mod_cast hn, fun x hx => by simp [hx, Nat.cast_smul_eq_nsmul],
    fun x => ⟨x, by simp [Nat.cast_smul_eq_nsmul]⟩⟩

private theorem ScalarDefect.bijective (h : ScalarDefect f 0) :
    Function.Bijective f := by
  obtain ⟨d, hd, k, r⟩ := h
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    exact (smul_eq_zero.mp (k x hx).symm).resolve_left hd
  · intro y
    apply LinearMap.mem_range.mp
    simpa [hd] using r (d⁻¹ • y)

end Invertible

/-- If the line is sent to a faithful module, the action is invertible.
Use the nilpotence principle for the `ScalarDefect` predicate, witnessed locally
by the difference between a positive sum of copies of the identity functor and F. -/
theorem bijective_of_faithful {F : ProjMod R ⥤ ProjMod R} [F.Additive]
    (hf : RLin F)
    (faithful : ∀ r, scalar r (F.obj (line R)) = 0 → r = 0) :
    Function.Bijective (K.map F) := by
  apply ScalarDefect.bijective
  apply K.local_zero _ (ScalarDefect.one _) (fun {_ _} ha hb => ScalarDefect.mul _ ha hb)
  intro m _
  obtain ⟨r, hr, n, link⟩ := Presented.links_free (F.obj (line R)).property m
  have l : Links r (F.obj (line R)) (free R n) := Links.iff.mpr link
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨i, p, h, -⟩ := l
    have : r = 0 := faithful r (by rw [← h, free_isZero.eq_of_src p 0, comp_zero])
    exact hr (this ▸ zero_mem m)
  obtain ⟨G, _, hg, ⟨e⟩, h⟩ := K.exists_scale (R := R) n
  refine ⟨G, F, inferInstance, inferInstance, hg, hf,
    ⟨r, hr, (l.of_iso e.symm).symm⟩, ?_⟩
  rw [h]
  exact ScalarDefect.degree _ hn

section

variable (R S) [Algebra R S] [Module.Finite R S] [Module.Projective R S]

def tr : K.val S →ₗ[ℚ] K.val R := K.map (transfer R S)

private theorem transfer_rlin : RLin (baseChange (algebraMap R S) ⋙ transfer R S) :=
  fun r _ => (congrArg (transfer R S).map (baseChange_scalar _ r)).trans
    (transfer_scalar R _ _)

theorem bijective_tr_bc (hinj : Function.Injective (algebraMap R S)) :
    Function.Bijective ((K.tr R S).comp (K.bc (algebraMap R S))) := by
  unfold tr bc
  rw [← K.comp]
  apply K.bijective_of_faithful
  · exact transfer_rlin R S
  · intro r h
    change scalar r ((transfer R S).obj (line S)) = 0 at h
    apply hinj
    rw [map_zero]
    let e := transferLine R S
    have h' := congrArg (fun f => e (f.hom.lin (e.symm 1))) h
    simpa [Algebra.smul_def] using h'

theorem injective_bc (hinj : Function.Injective (algebraMap R S)) :
    Function.Injective (K.bc (algebraMap R S)) :=
  fun _ _ e => (K.bijective_tr_bc R S hinj).injective (congrArg (K.tr R S) e)

end

/-! ### Diagonal actions and torsor descent -/

private theorem exists_diag (I : Type) [iI : Fintype I] (σ : I → R →+* S) :
    ∃ (F : ProjMod R ⥤ ProjMod S) (_ : F.Additive)
      (e : (F.obj (line R)).obj ≃ₗ[S] (I → S)),
      (∀ r x i, e ((F.map (scalar r _)).hom.lin x) i = σ i r * e x i) ∧
      K.map F = ∑ i, K.bc (σ i) := by
  revert I
  apply Fintype.induction_empty_option
  · intro A B _ g ih σ
    let := Fintype.ofEquiv B g.symm
    obtain ⟨F, _, e, h, k⟩ := ih (σ ∘ g)
    refine ⟨F, inferInstance, e.trans (LinearEquiv.funCongrLeft S S g.symm), ?_, ?_⟩
    · intro r x i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using! h r x (g.symm i)
    · rw [k]
      exact g.sum_comp (fun i => K.bc (σ i))
  · intro σ
    let F : ProjMod R ⥤ ProjMod S := 0
    have : Subsingleton (F.obj (line R)).obj :=
      Presented.isZero_iff.mp (zero_full_iff.mp (Functor.zero_obj _))
    exact ⟨F, inferInstance, .ofSubsingleton _ _, fun _ _ i => i.elim, by simp [F]⟩
  · intro I _ ih σ
    obtain ⟨G, _, e, h, k⟩ := ih (σ ∘ some)
    let F := baseChange (σ none)
    let H := stdSum F G
    let b := stdSumData F G
    let d : (F.obj (line R)).obj ≃ₗ[S] S := lineEquiv S
    let q := LinearEquiv.piOptionEquivProd S (M := fun _ : Option I => S)
    refine ⟨H, inferInstance,
      (((b.app (line R)).push (includeProj S)).linEquiv.trans
        (d.prodCongr e)).trans q.symm, ?_, ?_⟩
    · have sq {J : ProjMod R ⥤ ProjMod S} (p : H ⟶ J) (r : R) (x) :
          (p.app (line R)).hom.lin ((H.map (scalar r _)).hom.lin x) =
            (J.map (scalar r _)).hom.lin ((p.app (line R)).hom.lin x) :=
        congrArg (fun f => f.hom.lin x) (p.naturality (scalar r _))
      intro r x i
      cases i with
      | none =>
        change d ((b.fst.app (line R)).hom.lin _) = _ * d ((b.fst.app (line R)).hom.lin _)
        rw [sq, show F.map (scalar r _) = _ from baseChange_scalar (σ none) r,
          scalar_apply, map_smul, smul_eq_mul]
      | some i =>
        change e ((b.snd.app (line R)).hom.lin _) i =
          _ * e ((b.snd.app (line R)).hom.lin _) i
        rw [sq, h]
        rfl
    · rw [K.sum b, k, Fintype.sum_option]
      rfl

theorem map_of_diag {I : Type} [Fintype I] (σ : I → R →+* S)
    {F : ProjMod R ⥤ ProjMod S} [F.Additive]
    (e : (F.obj (line R)).obj ≃ₗ[S] (I → S))
    (h : ∀ r x i, e ((F.map (scalar r _)).hom.lin x) i = σ i r * e x i) :
    K.map F = ∑ i, K.bc (σ i) := by
  obtain ⟨G, _, d, g, k⟩ := K.exists_diag I σ
  have : Nonempty (F ≅ G) := by
    refine (exists_natIso (isoMk (e.trans d.symm)) (fun r =>
      hom_ext (LinearMap.ext fun x => d.injective ?_))).nonempty
    change d (d.symm (e ((F.map _).hom.lin x))) = d ((G.map _).hom.lin (d.symm (e x)))
    funext i
    rw [g, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h]
  exact (K.iso this.some).trans k

section

open scoped TensorProduct

variable (R S) [Algebra R S] [Module.Finite R S] [Module.Projective R S]
variable {I : Type} [Fintype I] (σ : I → S →ₐ[R] S)
variable (e : S ⊗[R] S ≃ₗ[S] (I → S)) (he : ∀ a b i, e (a ⊗ₜ b) i = a * σ i b)

include e he

theorem bc_tr :
    (K.bc (algebraMap R S)).comp (K.tr R S) =
      ∑ i, K.bc (σ i).toRingHom := by
  unfold bc tr
  rw [← K.comp]
  refine K.map_of_diag _ ((Presented.tensorEquiv S _).symm.trans
    ((LinearEquiv.baseChange R S _ _ (transferLine R S)).trans e)) ?_
  intro s x i
  let X := ((transfer R S).obj (line S)).obj
  let g := ((transfer R S).map (scalar s (line S))).hom
  let d := LinearEquiv.baseChange R S _ _ (transferLine R S)
  let t := (Presented.tensorEquiv S X).symm
  change e (d (t ((Presented.mapHom _ g).lin x))) i = σ i s * e (d (t x)) i
  rw [show t _ = _ from Presented.tensorEquiv_symm_mapHom S g x]
  change e (d (g.lin.baseChange S (t x))) i = _
  generalize t x = y
  induction y with
  | add a b ha hb => simp [ha, hb, mul_add]
  | tmul a b =>
    rw [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul, he, he]
    rw [show transferLine R S (g.lin b) = _ from transferLine_scalar R S s b, map_mul]
    exact mul_left_comm ..

theorem torsor_descent [Nonempty I] (x : K.val S) :
    x ∈ LinearMap.range (K.bc (algebraMap R S)) ↔
      ∀ i, K.bc (σ i).toRingHom x = x := by
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [← LinearMap.comp_apply, ← K.bc_comp, show (σ i).toRingHom.comp (algebraMap R S)
      = algebraMap R S from RingHom.ext ((σ i).commutes)]
  · intro h
    refine ⟨(Fintype.card I : ℚ)⁻¹ • K.tr R S x, ?_⟩
    rw [map_smul, ← LinearMap.comp_apply, K.bc_tr R S σ e he,
      LinearMap.sum_apply]
    simp only [h, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀]
    exact_mod_cast Fintype.card_ne_zero

end

/-! ### Products -/

theorem subsingleton [Subsingleton R] : Subsingleton (K.val R) := by
  have z : IsZero (𝟭 (ProjMod R)) := by
    rw [IsZero.iff_id_eq_zero]
    refine NatTrans.ext (funext fun P => ?_)
    change 𝟙 P = 0
    rw [← scalar_one, Subsingleton.elim (1 : R) 0, scalar_zero]
  have h := K.zero_of_isZero z
  rw [K.id] at h
  exact subsingleton_of_forall_eq 0 (fun x => DFunLike.congr_fun h x)

section

variable (R S) [Algebra R S] [Module.Finite R S] [Module.Projective R S]

theorem bc_tr_of_surjective (h : Function.Surjective (algebraMap R S)) :
    (K.bc (algebraMap R S)).comp (K.tr R S) = LinearMap.id := by
  have := Presented.isIso_restrictCounit _ (transfer_fp R S) h
  unfold bc tr
  rw [← K.comp, ← K.id]
  apply K.iso
  apply ((CategoryTheory.Functor.whiskeringRight _ _ _).obj (includeProj S)).preimageIso
  exact CategoryTheory.Functor.isoWhiskerLeft (includeProj S)
    (asIso (Presented.restrictCounit _ (transfer_fp R S)))

theorem orthogonal (φ : R →+* T) (r : R)
    (zero : algebraMap R S r = 0) (one : φ r = 1) :
    (K.bc φ).comp (K.tr R S) = 0 := by
  unfold bc tr
  rw [← K.comp]
  apply K.zero_of_isZero
  rw [IsZero.iff_id_eq_zero]
  refine NatTrans.ext (funext fun M => ?_)
  change 𝟙 ((baseChange φ).obj ((transfer R S).obj M)) = 0
  rw [← scalar_one, ← one, ← baseChange_scalar, ← transfer_scalar R r M,
    zero, scalar_zero, Functor.map_zero, Functor.map_zero]

end

private theorem finite_projective_of_prod [Algebra R S] [Algebra R T]
    (e : R ≃ₗ[R] S × T) :
    Module.Finite R S ∧ Module.Projective R S := by
  let p := (LinearMap.fst R S T).comp e.toLinearMap
  refine ⟨Module.Finite.of_surjective p (Prod.fst_surjective.comp e.surjective),
    Module.Projective.of_split
      (e.symm.toLinearMap.comp (LinearMap.inl R S T)) p ?_⟩
  ext; simp [p]

private theorem prod_algebraMap [Algebra R S] [Algebra R T]
    (h : Function.Bijective ((algebraMap R S).prod (algebraMap R T))) :
    Function.Bijective ((K.bc (algebraMap R S)).prod (K.bc (algebraMap R T))) := by
  let e := LinearEquiv.ofBijective (Algebra.linearMap R (S × T)) h
  obtain ⟨_, _⟩ := finite_projective_of_prod e
  obtain ⟨_, _⟩ := finite_projective_of_prod (e.trans (LinearEquiv.prodComm R S T))
  constructor
  · let b := stdSumData (baseChange (algebraMap R S) ⋙ transfer R S)
      (baseChange (algebraMap R T) ⋙ transfer R T)
    have k := K.map_of_free (RLin.sum (transfer_rlin R S) (transfer_rlin R T) b)
      (n := 1) (isoMk (((b.app (line R)).push (includeProj R)).linEquiv.trans <|
        ((transferLine R S).prodCongr (transferLine R T)).trans <|
        e.symm.trans (lineEquiv R).symm))
    rw [K.sum b, K.comp, K.comp, one_smul] at k
    intro x y he
    have hs := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    rw [← LinearMap.id_apply (R := ℚ) x, ← LinearMap.id_apply (R := ℚ) y, ← k]
    exact congrArg₂ (fun x y => K.tr R S x + K.tr R T y) hs ht
  · rintro ⟨x, y⟩
    refine ⟨K.tr R S x + K.tr R T y, Prod.ext ?_ ?_⟩
    · change K.bc (algebraMap R S) (_ + _) = x
      obtain ⟨r, hr⟩ := h.2 (1, 0)
      rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply _ (K.tr R T),
        K.bc_tr_of_surjective R S (Prod.fst_surjective.comp h.2),
        K.orthogonal R T _ r (congrArg Prod.snd hr) (congrArg Prod.fst hr)]
      simp
    · change K.bc (algebraMap R T) (_ + _) = y
      obtain ⟨r, hr⟩ := h.2 (0, 1)
      rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply _ (K.tr R T),
        K.bc_tr_of_surjective R T (Prod.snd_surjective.comp h.2),
        K.orthogonal R S _ r (congrArg Prod.fst hr) (congrArg Prod.snd hr)]
      simp

theorem prod (φ : R →+* S) (ψ : R →+* T) (h : Function.Bijective (φ.prod ψ)) :
    Function.Bijective ((K.bc φ).prod (K.bc ψ)) :=
  letI := φ.toAlgebra
  letI := ψ.toAlgebra
  K.prod_algebraMap h

theorem pi {I : Type} [Finite I] {A : I → Type} [∀ i, CommRing (A i)]
    (φ : ∀ i, R →+* A i) (h : Function.Bijective (RingHom.pi φ)) :
    Function.Bijective (fun x => fun i => K.bc (φ i) x) := by
  induction I using Finite.induction_empty_option generalizing R with
  | of_equiv e ih =>
    apply ((Equiv.piCongrLeft' _ e.symm).bijective.of_comp_iff' _).mp
    exact ih (fun i => φ (e i)) ((Equiv.piCongrLeft' _ e.symm).bijective.comp h)
  | h_empty =>
    have : Subsingleton R := h.injective.subsingleton
    have := K.subsingleton (R := R)
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  | h_option ih =>
    let p := RingHom.pi (fun i => φ (some i))
    have hd := K.prod (φ none) p (Equiv.piOptionEquivProd.bijective.comp h)
    let q := Pi.evalRingHom (fun i => A (some i))
    have hq := ih q Function.bijective_id
    apply (Equiv.piOptionEquivProd.bijective.of_comp_iff' _).mp
    convert (Function.bijective_id.prodMap hq).comp hd using 1
    funext x
    refine Prod.ext rfl (funext fun i => ?_)
    exact DFunLike.congr_fun (K.bc_comp p (q i)) x

end ProjInvariant
end
end OAI.NumberTheory.Transcendence.MixedTate.KTheory
