module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.YonedaOps
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Basic

/-!
# Representable pieces of simplicial presheaves

Suppose we have chosen finitely many sections of a simplicial presheaf X,
realizing a disjoint union of representables as a subpresheaf in each
simplicial degree (`Piece`; `Independent`). Suppose faces preserve
the chosen subpresheaves (`Closed`).

Then we have a `Cell` whose Yoneda embeds into the integral chains on X,
with image freely spanned by the chosen subpresheaves. This file constructs
it (`Piece.cell`, `realize`). We also describe what happens on changing
base category.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite Simplicial

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK.Parts

open Cell ZArrow FreeAbelianGroup

variable {C D : Type*} [Category.{0} C] [Category.{0} D]

@[implicit_reducible] def Chains (X : Cᵒᵖ ⥤ SSet.{0}) : Cᵒᵖ ⥤ Cx where
  obj S := SC.chain ℤ (X.obj S)
  map f := SC.chainMap ℤ (X.map f)
  map_id _ := (X ⋙ SC.chainFunctor ℤ).map_id _
  map_comp _ _ := (X ⋙ SC.chainFunctor ℤ).map_comp _ _

abbrev chainMap {X : Cᵒᵖ ⥤ SSet.{0}} (U : C ⥤ D) {Y : Dᵒᵖ ⥤ SSet.{0}}
    (p : X ⟶ U.op ⋙ Y) : Chains X ⟶ U.op ⋙ Chains Y :=
  Functor.whiskerRight p (SC.chainFunctor ℤ)

/-- A finite family of simplices. -/
structure Piece (X : Cᵒᵖ ⥤ SSet.{0}) where
  I : ℕ → Type
  [finite : Fintype (Σ n, I n)]
  T : (Σ n, I n) → C
  simplex {n} (i : I n) : (X.obj (op (T ⟨n,i⟩))) _⦋n⦌

namespace Piece

attribute [instance] finite

variable {X : Cᵒᵖ ⥤ SSet.{0}} (R : Piece X)
variable {m : ℤ} {n : ℕ} {S : C}

abbrev Idx := Σ n, R.I n
abbrev Orbits (S : C) (n : ℕ) := Σ i : R.I n, S ⟶ R.T ⟨n,i⟩

def image (a : R.Orbits S n) : (X.obj (op S)) _⦋n⦌ :=
  (X.map a.2.op).app _ (R.simplex a.1)

def Independent : Prop :=
  ∀ (S : C) (n : ℕ), Function.Injective (R.image (S := S) (n := n))

def Closed : Prop :=
  ∀ (n : ℕ) (i : R.I (n+1)) (p : Fin (n+2)),
    (X.obj _).δ p (R.simplex i) ∈ Set.range R.image

def Good : Prop := R.Independent ∧ R.Closed

def z (i : R.Idx) (m : ℤ) : ((Chains X).obj (op (R.T i))).E m :=
  if h : -(i.1:ℤ) = m then SC.single _ h (R.simplex i.2) 1 else 0

lemma orbit (a : R.Orbits S n) (h : -(n:ℤ) = m) :
    (act (Chains X) (of a.2)).f m (R.z ⟨_,a.1⟩ m) =
      SC.single _ h (R.image a) 1 := by
  rw [z, dite_eq_left h, act_of]
  exact SC.chainMap_single _ (X.map a.2.op) h _ _

abbrev Row (S : C) := ∀ i : R.Idx, S ⟶ℤ R.T i

def Supp (u : R.Row S) (m : ℤ) : Prop :=
  ∀ i, -(i.1:ℤ) ≠ m → u i = 0

def val (S : C) (m : ℤ) : R.Row S →+ ((Chains X).obj (op S)).E m where
  toFun u := ∑ i, (act (Chains X) (u i)).f m (R.z i m)
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

lemma val_apply (u : R.Row S) :
    R.val S m u = ∑ i, (act (Chains X) (u i)).f m (R.z i m) := rfl

def spot (a : R.Orbits S n) : R.Row S :=
  fun i => comp (of a.2) (delta R.T ⟨n,a.1⟩ i)

lemma spot_supp (a : R.Orbits S n) (h : -(n:ℤ) = m) : R.Supp (R.spot a) m := by
  intro i hi
  have : (⟨n,a.1⟩ : R.Idx) ≠ i := by rintro rfl; exact hi h
  simp [spot, this]

lemma spot_val (a : R.Orbits S n) (h : -(n:ℤ) = m) :
    R.val S m (R.spot a) = SC.single _ h (R.image a) 1 := by
  simp_rw [val_apply, spot, act_comp_apply]
  rw [← map_sum, act_delta, orbit R a h]

def decode (S : C) (m : ℤ) : ((Chains X).obj (op S)).E m →+ R.Row S :=
  SC.singleDesc _ fun _ t => zmultiplesHom _ (Function.extend R.image R.spot 0 t)

lemma decode_val (ind : R.Independent) (u : R.Row S) (hu : R.Supp u m) :
    R.decode S m (R.val S m u) = u := by
  funext j
  rw [val_apply, map_sum, Finset.sum_apply, ← comp_delta R.T u j]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : -(i.1:ℤ) = m
  · generalize u i = f
    induction f using FreeAbelianGroup.induction_on with
    | of f =>
      rw [orbit R ⟨i.2,f⟩ h, decode, SC.singleDesc_single, (ind S _).extend_apply]
      simp [spot]
    | neg _ ih => simpa using ih
    | _ => simp [*]
  · simp [hu i h]

def d (i : R.Idx) : R.Row (R.T i) :=
  R.decode _ _ (((Chains X).obj _).d rfl (R.z i (-(i.1:ℤ))))

lemma spec (g : R.Good) (i : R.Idx) :
    R.Supp (R.d i) (-(i.1:ℤ) + 1) ∧
      ((Chains X).obj _).d rfl (R.z i (-(i.1:ℤ))) = R.val _ _ (R.d i) := by
  suffices h : ∃ u, R.Supp u (-(i.1:ℤ) + 1) ∧
      ((Chains X).obj _).d rfl (R.z i (-(i.1:ℤ))) = R.val _ _ u by
    obtain ⟨u,h,e⟩ := h
    unfold d
    rw [e, decode_val _ g.1 u h]
    exact ⟨h,rfl⟩
  obtain ⟨_|n,i⟩ := i
  · exact ⟨0, fun _ _ => rfl,
      (SC.chain_isLE ℤ _ _ (by simp)).allEq _ _⟩
  · choose a ha using g.2 n i
    refine ⟨∑ p, Cx.sign (p.val:ℤ) • R.spot (a p), ?_, ?_⟩
    · intro j hj
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [Pi.smul_apply, spot_supp _ (a p) (by simp) j hj, smul_zero]
    · rw [z, dite_eq_left rfl]
      change (SC.chain _ _).d _ _ = _
      rw [SC.d_single, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_zsmul, spot_val _ (a p) (by simp), ha]

lemma d_eq (g : R.Good) (i : R.Idx) {k} (h : m+1=k) :
    ((Chains X).obj _).d h (R.z i m) = R.val _ _ (R.d i) := by
  by_cases hi : -(i.1:ℤ) = m
  · subst m k; exact (R.spec g i).2
  · rw [z, dite_eq_right hi, map_zero, val_apply]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : -(j.1:ℤ) = k
    · rw [(R.spec g i).1 j (by omega)]
      simp
    · rw [z, dite_eq_right hj, map_zero]

lemma dd (g : R.Good) (i : R.Idx) :
    (fun k => ∑ j, comp (R.d i j) (R.d j k)) = (0 : R.Row (R.T i)) := by
  refine (R.decode_val g.1 (m := -(i.1:ℤ) + 1 + 1) _ ?_).symm.trans ?_
  swap
  · rw [val_apply, act_mat]
    simp_rw [← val_apply, ← R.d_eq g _ rfl, ← Cx.Hom.comm]
    rw [← map_sum, ← val_apply, ← R.d_eq g _ rfl, Cx.d_d, map_zero]
  · intro k hk
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : -(j.1:ℤ) = -(i.1:ℤ) + 1
    · simp [(R.spec g j).1 k (by omega)]
    · simp [(R.spec g i).1 j h]

@[implicit_reducible] def cell (g : R.Good) : Cell C where
  ι := R.Idx
  deg i := i.1
  X := R.T
  d := R.d
  d_deg i j _ := (R.spec g i).1 j (by omega)
  dd i k := congrFun (R.dd g i) k

variable (g : R.Good)

def realize : (R.cell g).yoneda ⟶ Chains X :=
  yonedaDesc R.z (fun i _ _ _ h => R.d_eq g i h)

lemma realize_gen (i : R.Idx) (m) :
    ((R.realize g).app _).f m ((R.cell g).gen i m) = R.z i m := by
  by_cases h : -(i.1:ℤ) = m
  · erw [realize, yonedaDesc_gen (A := R.cell g) _ _ i (by change (i.1:ℤ) + m = 0; omega)]
  · rw [gen_zero (A := R.cell g) i (by change (i.1:ℤ) + m ≠ 0; omega), map_zero, z, dite_eq_right h]

lemma realize_injective (s : Cᵒᵖ) (m) :
    Function.Injective (((R.realize g).app s).f m) := by
  refine (injective_iff_map_eq_zero _).mpr fun x h => ?_
  have h' := R.decode_val (m := m) g.1 x.val
    (fun i _ => x.supp i (by change (i.1:ℤ) + m ≠ 0; omega))
  change R.val _ _ x.val = 0 at h
  rw [h, map_zero] at h'
  exact YChain.val_injective h'.symm

lemma range_full {V : Type*} [AddCommGroup V]
    (f : V →+ ((Chains X).obj (op S)).E m)
    (cover : ∀ (n : ℕ), -(n:ℤ) = m → Function.Surjective (R.image (S := S) (n := n)))
    (h : ∀ n (a : R.Orbits S n) (hm : -(n:ℤ) = m),
      SC.single _ hm (R.image a) (1:ℤ) ∈ f.range) :
    Function.Surjective f := by
  intro x
  change x ∈ f.range
  induction x using SC.chain_induction with
  | zero => exact zero_mem _
  | add _ _ hx hy => exact add_mem hx hy
  | single n hm t z =>
    obtain ⟨a,rfl⟩ := cover n hm t
    simpa [← map_zsmul] using f.range.zsmul_mem (h n a hm) z

lemma realize_surjective (s : Cᵒᵖ)
    (cover : ∀ (n : ℕ), -(n:ℤ) = m → Function.Surjective (R.image (S := s.unop) (n := n))) :
    Function.Surjective (((R.realize g).app s).f m) := by
  refine R.range_full _ cover (fun n a hm => ?_)
  exact ⟨⟨R.spot a, fun i hi => R.spot_supp a hm i
    (by change (i.1:ℤ) + m ≠ 0 at hi; omega)⟩, R.spot_val a hm⟩

variable (U : C ⥤ D) {Y : Dᵒᵖ ⥤ SSet.{0}} (p : X ⟶ U.op ⋙ Y)

@[implicit_reducible] def along : Piece Y where
  I := R.I
  T i := U.obj (R.T i)
  simplex i := (p.app _).app _ (R.simplex i)

def realizeAlong : ((R.cell g).map U).yoneda ⟶ Chains Y :=
  ((bijective_yonedaAlong U).surjective (R.realize g ≫ chainMap U p)).choose

lemma realizeAlong_eq :
    (R.cell g).yonedaAlong U ≫ Functor.whiskerLeft U.op (R.realizeAlong g U p) =
      R.realize g ≫ chainMap U p :=
  ((bijective_yonedaAlong U).surjective _).choose_spec

lemma realizeAlong_gen (i : R.Idx) (m) :
    ((R.realizeAlong g U p).app _).f m (((R.cell g).map U).gen i m) =
      (R.along U p).z i m := by
  have e := congrArg (fun f => (f.app _).f m ((R.cell g).gen i m))
    (R.realizeAlong_eq g U p)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Cx.comp_eq, Cx.Hom.comp_f,
    AddMonoidHom.comp_apply, yonedaAlong_gen, realize_gen] at e
  refine e.trans ?_
  by_cases h : -(i.1:ℤ) = m
  · rw [z, dite_eq_left h, z, dite_eq_left h]
    exact SC.chainMap_single _ _ h _ _
  · rw [z, dite_eq_right h, z, dite_eq_right h, map_zero]

lemma realizeAlong_val {s : Dᵒᵖ}
    (x : (((R.cell g).map U).yoneda.obj s).E m) :
    ((R.realizeAlong g U p).app s).f m x = (R.along U p).val _ _ x.val := by
  rw [yoneda_eval, val_apply]
  simp_rw [realizeAlong_gen]
  rfl

lemma realizeAlong_injective (ind : (R.along U p).Independent) (s : Dᵒᵖ) (m) :
    Function.Injective (((R.realizeAlong g U p).app s).f m) := by
  refine (injective_iff_map_eq_zero _).mpr fun x h => ?_
  have h' := (R.along U p).decode_val (m := m) ind x.val
    (fun i _ => x.supp i (by change (i.1:ℤ) + m ≠ 0; omega))
  rw [realizeAlong_val] at h
  rw [h, map_zero] at h'
  exact YChain.val_injective h'.symm

lemma mem_range {s : Dᵒᵖ} (a : (R.along U p).Orbits s.unop n)
    (hm : -(n:ℤ) = m) :
    SC.single _ hm ((R.along U p).image a) (1:ℤ) ∈
      (((R.realizeAlong g U p).app s).f m).range := by
  refine ⟨⟨(R.along U p).spot a, fun i hi => (R.along U p).spot_supp a hm i
    (by change (i.1:ℤ) + m ≠ 0 at hi; omega)⟩, ?_⟩
  rw [realizeAlong_val]
  exact (R.along U p).spot_val a hm

lemma realizeAlong_surjective (s : Dᵒᵖ)
    (cover : ∀ (n : ℕ), -(n:ℤ) = m →
      Function.Surjective ((R.along U p).image (S := s.unop) (n := n))) :
    Function.Surjective (((R.realizeAlong g U p).app s).f m) :=
  (R.along U p).range_full _ cover (fun _ => R.mem_range g U p)

end Piece
end OAI.NumberTheory.Transcendence.MixedTate.DAK.Parts
