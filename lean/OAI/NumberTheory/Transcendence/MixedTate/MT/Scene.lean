module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Post
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Consequences of K bounds on Tate morphisms

Keep track of Tate twists, shifts, and ranks. A `Scene` is a triangulated
category with a family of Tates and a twist functor (to give bijections on
the relevant Hom groups by cancellation). Inputs for saturation:
numerical upper bounds on certain bigraded groups. After saturation
the ranks are concentrated in a narrow range, giving the vanishing
hypotheses of the mixed t-structure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open CategoryTheory Category Limits Preadditive ZeroObject Triangulated
open Function (Injective Surjective Bijective)

universe v


section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Objectwise full faithfulness. -/
def FFAt (F : C ⥤ D) (X Y : C) : Prop := Bijective (F.map (X:=X) (Y:=Y))

namespace FFAt

variable {F F' : C ⥤ D} {G : D ⥤ E} {X X' Y Y' : C}

theorem of_ff (F : C ⥤ D) [F.Full] [F.Faithful] (X Y : C) : FFAt F X Y :=
  ⟨F.map_injective, F.map_surjective⟩

theorem comp_iff_left (g : FFAt G (F.obj X) (F.obj Y)) :
    FFAt (F ⋙ G) X Y ↔ FFAt F X Y :=
  g.of_comp_iff' F.map

theorem comp_iff_right (f : FFAt F X Y) :
    FFAt (F ⋙ G) X Y ↔ FFAt G (F.obj X) (F.obj Y) :=
  f.of_comp_iff G.map

theorem natIso (h : FFAt F X Y) (s : F ≅ F') : FFAt F' X Y := by
  constructor
  · intro a b e
    apply h.1
    rw [← cancel_mono (s.hom.app Y), s.hom.naturality, s.hom.naturality, e]
  · intro a
    obtain ⟨b, t⟩ := h.2 (s.hom.app X ≫ a ≫ s.inv.app Y)
    exact ⟨b, by rw [← cancel_epi (s.hom.app X), ← s.hom.naturality, t]; simp⟩

theorem iso (h : FFAt F X Y) (s : X ≅ X') (t : Y ≅ Y') : FFAt F X' Y' := by
  refine bijective_target_iso ?_ t
  constructor
  · intro a b e
    rw [← cancel_epi s.hom]
    exact h.1 (by rw [F.map_comp, F.map_comp, e])
  · intro a
    obtain ⟨b, e⟩ := h.2 (F.map s.hom ≫ a)
    exact ⟨s.inv ≫ b, by rw [F.map_comp, e, ← assoc, ← F.map_comp, s.inv_hom_id, F.map_id, id_comp]⟩

theorem of_shift [HasShift C ℤ] [HasShift D ℤ] (n : ℤ)
    (e : shiftFunctor C n ⋙ F ≅ F ⋙ shiftFunctor D n)
    (h : FFAt F (X⟦n⟧) (Y⟦n⟧)) : FFAt F X Y := by
  have a : FFAt (shiftFunctor C n ⋙ F) X Y :=
    (of_ff _ X Y).comp_iff_right.mpr h
  exact (of_ff _ _ _).comp_iff_left.mp (a.natIso e)

end FFAt
end

/-! ## Rational rank -/

section Rank

variable {C D : Type*} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
  [Linear ℚ C] [Linear ℚ D] {X X' Y Y' : C}

def dim (X Y : C) := Module.rank ℚ (X ⟶ Y)

theorem dim_iso (x : X ≅ X') (y : Y ≅ Y') : dim X Y = dim X' Y' :=
  (Linear.homCongr ℚ x y).rank_eq

theorem FFAt.dim_eq {F : C ⥤ D} [F.Additive] (h : FFAt F X Y) :
    dim X Y = dim (F.obj X) (F.obj Y) :=
  (LinearEquiv.ofBijective F.mapAddHom.toRatLinearMap h).rank_eq

theorem dim_shift [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] (n : ℤ) (X Y : C) :
    dim X Y = dim (X⟦n⟧) (Y⟦n⟧) :=
  (FFAt.of_ff (shiftFunctor C n) X Y).dim_eq

theorem dim_zero : dim X Y = 0 ↔ Vanish X Y :=
  Module.rank_zero_iff_of_free.trans ⟨fun s _ => s.1 _ _, fun v => ⟨fun _ _ => (v _).trans (v _).symm⟩⟩

theorem end_scalar (h : dim X X ≤ 1) (f : X ⟶ X) :
    ∃ q : ℚ, f = q • 𝟙 X := by
  obtain ⟨v, H⟩ := rank_le_one_iff.mp h
  obtain ⟨r, e⟩ := H (𝟙 X)
  by_cases z : r = 0
  · subst r
    rw [zero_smul] at e
    exact ⟨1, by rw [one_smul, ← comp_id f, ← e, comp_zero]⟩
  obtain ⟨s, rfl⟩ := H f
  exact ⟨s*r⁻¹, by rw [← e, mul_smul, inv_smul_smul₀ z]⟩

theorem isIso_scalar (X : C) (q : ℚ) (z : q ≠ 0) : IsIso (q • 𝟙 X) :=
  ⟨⟨q⁻¹ • 𝟙 X, by simp [smul_smul, z], by simp [smul_smul, z]⟩⟩

theorem simple_end (h : dim X X ≤ 1) (f : X ⟶ X) : f = 0 ∨ IsIso f := by
  obtain ⟨q, rfl⟩ := end_scalar h f
  by_cases z : q = 0
  · left; rw [z, zero_smul]
  · right; exact isIso_scalar _ _ z

theorem dim_le {r : ℕ} (h : dim X Y ≤ r) :
    Module.Finite ℚ (X ⟶ Y) ∧ Module.finrank ℚ (X ⟶ Y) ≤ r := by
  have m := Module.rank_lt_aleph0_iff.mp (h.trans_lt (Cardinal.natCast_lt_aleph0))
  refine ⟨m, (Nat.cast_le (α := Cardinal)).mp ?_⟩
  rw [Module.finrank_eq_rank]; exact h

end Rank

/-! ## Tate scene -/

/-- A triangulated category with a family of Tates and a twist functor. -/
structure Scene where
  C : Type v
  [category : Category.{v} C]
  [zero : HasZeroObject C]
  [preadditive : Preadditive C]
  [linear : Linear ℚ C]
  [shift : HasShift C ℤ]
  [additiveShift : ∀ n : ℤ, (shiftFunctor C n).Additive]
  [pretriangulated : Pretriangulated C]
  [triangulated : IsTriangulated C]
  T : ℕ → C
  tw : C ⥤ C
  [additiveTw : tw.Additive]

namespace Scene

attribute [instance] category zero preadditive linear shift additiveShift pretriangulated triangulated additiveTw

abbrev heart (A : Scene) := Heart A.T

/-- Isomorphic to the Tate of weight `a` shifted by `i`. -/
def Pole (A : Scene) (X : A.C) (a : ℕ) (i : ℤ) : Prop :=
  Nonempty (X ≅ (A.T a)⟦i⟧)

theorem pole (A : Scene) (a : ℕ) (i : ℤ) : A.Pole ((A.T a)⟦i⟧) a i :=
  ⟨Iso.refl _⟩

theorem line (A : Scene) (a : ℕ) : A.Pole (A.T a) a 0 :=
  ⟨((shiftFunctorZero _ _).app _).symm⟩

variable {A : Scene} {a b : ℕ} {i j : ℤ} {X Y X' Y' : A.C}

theorem Pole.iso (x : A.Pole X a i) (e : X ≅ X') : A.Pole X' a i :=
  ⟨e.symm ≪≫ x.some⟩

def Pole.to (x : A.Pole X a i) (y : A.Pole Y a i) : X ≅ Y :=
  x.some ≪≫ y.some.symm

theorem Pole.shift (x : A.Pole X a i) (n : ℤ) (e : i+n=j) : A.Pole (X⟦n⟧) a j :=
  ⟨(shiftFunctor A.C n).mapIso x.some ≪≫ ((shiftFunctorAdd' A.C i n j e).app _).symm⟩

theorem Pole.heart (x : A.Pole X a 0) : A.heart X :=
  (Filt.line a trivial).iso ((A.line a).to x)

/-- Rank by weight and K-degree. -/
def rk (A : Scene) (d : ℕ) (n : ℤ) : Cardinal :=
  dim ((A.T 0)⟦n⟧) ((A.T d)⟦2 * (d:ℤ)⟧)

theorem dim_base (x : A.Pole X 0 i) (y : A.Pole Y b j) :
    dim X Y = A.rk b (i+(2*b-j)) := by
  rw [dim_shift (2*b-j)]
  exact dim_iso (x.shift _ rfl).some (y.shift _ (by omega)).some

/-- Positive Tate twist and cancellation; negative-weight vanishing;
the low-degree K bounds. Available at qbar as well as finite stages. -/
structure Basic (A : Scene) : Prop where
  pairs : Pairs A.tw
  tw_pole (a : ℕ) (i : ℤ) : A.Pole (A.tw.obj ((A.T a)⟦i⟧)) (a+1) i
  ff_pole (a b : ℕ) (i j : ℤ) : FFAt A.tw ((A.T a)⟦i⟧) ((A.T b)⟦j⟧)
  neg_weight (a : ℕ) (i : ℤ) : Vanish ((A.T (a+1))⟦i⟧) (A.T 0)
  k0 : A.rk 0 0 ≤ 1
  neg_one : A.rk 0 (-1) = 0

namespace Basic

variable (h : A.Basic)
include h

theorem tw (x : A.Pole X a i) : A.Pole (A.tw.obj X) (a+1) i :=
  (h.tw_pole a i).iso (A.tw.mapIso x.some.symm)

theorem ff (x : A.Pole X a i) (y : A.Pole Y b j) : FFAt A.tw X Y :=
  (h.ff_pole _ _ _ _).iso x.some.symm y.some.symm

theorem heart (x : A.heart X) : A.heart (A.tw.obj X) :=
  x.map h.pairs fun a _ => (h.tw (A.line a)).heart

theorem untwist (x : Filt A.T (fun a => 0 < a) X) :
    ∃ Y, A.heart Y ∧ Nonempty (A.tw.obj Y ≅ X) :=
  x.descend h.pairs
    (by rintro (_|a) p; · omega
        exact ⟨a, trivial, ⟨(h.tw (A.line a)).to (A.line _)⟩⟩)
    (fun a _ b _ n => h.ff (A.line a) (A.pole b n))

theorem middle (t : TVert (A.T (a+1)) X (A.T (b+1))) :
    ∃ Y, TVert (A.T a) Y (A.T b) ∧ Nonempty (A.tw.obj Y ≅ X) :=
  h.pairs.middle t ((h.tw (A.line a)).to (A.line _)) ((h.tw (A.line b)).to (A.line _))
    (h.ff (A.line b) (A.pole a 1)).2

theorem dim_succ (x : A.Pole X (a+1) i) (y : A.Pole Y (b+1) j)
    (x' : A.Pole X' a i) (y' : A.Pole Y' b j) : dim X Y = dim X' Y' := by
  rw [(h.ff x' y').dim_eq]
  exact dim_iso (x.to (h.tw x')) (y.to (h.tw y'))

theorem vanish (x : A.Pole X a i) (y : A.Pole Y b j) (gt : b < a) : Vanish X Y := by
  rw [← dim_zero]
  induction a generalizing b X Y with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero =>
      rw [dim_shift (-j) X Y,
        dim_iso (x.shift _ rfl).some ((y.shift _ (add_neg_cancel j)).to (A.line 0))]
      exact dim_zero.mpr (h.neg_weight a _)
    | succ b =>
      rw [h.dim_succ x y (A.pole a i) (A.pole b j)]
      exact ih (A.pole _ _) (A.pole _ _) (by omega)

theorem dim_eq (x : A.Pole X a i) (y : A.Pole Y b j)
    (d : ℕ) (e : a + d = b) (n : ℤ) (r : i + 2*d = j + n) :
    dim X Y = A.rk d n := by
  induction a generalizing b X Y with
  | zero =>
    rw [zero_add] at e; subst b
    rw [dim_base x y, show i+(2*d-j)=n by omega]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [h.dim_succ x y (A.pole a i) (A.pole b j)]
      exact ih (A.pole _ _) (A.pole _ _) (by omega)

theorem dim_end (x : A.Pole X a i) : dim X X ≤ 1 := by
  rw [h.dim_eq x x 0 (by omega) 0 (by omega)]
  exact h.k0

theorem scalar (x : A.Pole X a i) (f : X ⟶ X) : ∃ q : ℚ, f = q • 𝟙 X :=
  end_scalar (h.dim_end x) f

theorem ordered (a b : ℕ) (le : a ≤ b) : Vanish (A.T b) ((A.T a)⟦(1:ℤ)⟧) := by
  rcases le.eq_or_lt with rfl | lt
  · rw [← dim_zero, h.dim_eq (A.line a) (A.pole a 1) 0 (by omega) (-1) (by decide), h.neg_one]
  · exact h.vanish (A.line _) (A.pole _ _) lt

end Basic

/-- K bounds. Positive odd degrees ≥3: we state only the
two-weight inequality involving the expected weight. -/
structure Upper (A : Scene) (r : ℕ) : Prop extends A.Basic where
  even (d : ℕ) (m : ℤ) : (d ≠ 0 ∨ m ≠ 0) → A.rk d (2*m) = 0
  low (d : ℕ) (n : ℤ) : n < 0 ∨ n = 1 ∧ d ≠ 1 → A.rk d n = 0
  high (m d : ℕ) : 2 ≤ m → d ≠ m → A.rk m (2*m-1) + A.rk d (2*m-1) ≤ r

/-- Saturation in positive odd degrees ≥3. -/
def Attains (A : Scene) (r : ℕ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → r ≤ A.rk d (2*d-1)

abbrev extSrc (A : Scene) (a b : ℕ) := (A.T a)⟦(-1:ℤ)⟧ ⟶ A.T b

variable {r : ℕ}

namespace Upper

variable (h : A.Upper r)
include h

theorem bound (m : ℕ) (hm : 2 ≤ m) : A.rk m (2*m-1) ≤ r :=
  le_self_add.trans (h.high m 0 hm (by omega))

theorem ext_bound (a b : ℕ) (lt : a+2 ≤ b) :
    Module.Finite ℚ (A.extSrc a b) ∧ Module.finrank ℚ (A.extSrc a b) ≤ r := by
  apply dim_le
  rw [h.dim_eq (A.pole a (-1)) (A.line b) (b-a) (by omega) (2 * ((b-a:ℕ):ℤ) - 1) (by omega)]
  exact h.bound _ (by omega)

theorem attains_of_ext
    (att : ∀ d : ℕ, 2 ≤ d → r ≤ Module.finrank ℚ (A.extSrc 0 d)) : A.Attains r := by
  intro d hd
  rw [← h.dim_eq (A.pole 0 (-1)) (A.line d) d (by omega) (2*d-1) (by omega)]
  have := (h.ext_bound 0 d (by omega)).1
  rw [dim, ← Module.finrank_eq_rank]
  exact Nat.cast_le.mpr (att d hd)

theorem simple (a b : ℕ) (f : A.T a ⟶ A.T b) : f = 0 ∨ IsIso f := by
  rcases lt_trichotomy a b with lt | rfl | gt
  · have v : Vanish (A.T a) (A.T b) := by
      rw [← dim_zero, h.dim_eq (A.line a) (A.line b) (b-a) (by omega) (2 * ((b-a:ℕ):ℤ)) (by omega)]
      exact h.even _ _ (by omega)
    exact .inl (v f)
  · exact simple_end (h.dim_end (A.line _)) f
  · exact .inl (h.vanish (A.line _) (A.line _) gt f)

theorem other (sat : A.Attains r) (m d : ℕ) (hm : 2 ≤ m) (ne : d ≠ m) :
    A.rk d (2*m-1) = 0 := by
  have le : (r:Cardinal) + A.rk d (2*m-1) ≤ r :=
    (add_le_add_left (sat m hm) _).trans (h.high m d hm ne)
  by_contra z
  have one := Cardinal.one_le_iff_ne_zero.mpr z
  have t := (add_le_add_right one _).trans le
  rw [← Nat.cast_succ, Nat.cast_le] at t
  omega

theorem concentrated (sat : A.Attains r) (d : ℕ) (n : ℤ) (z : d ≠ 0 ∨ n ≠ 0)
    (ne : n ≠ 2*d-1) : A.rk d n = 0 := by
  by_cases e : n = 2 * (n/2)
  · rw [e]; exact h.even _ _ (by omega)
  by_cases p : n < 0 ∨ n = 1 ∧ d ≠ 1
  · exact h.low d n p
  let m := (n/2+1).toNat
  have eq : n = 2*m-1 := by dsimp [m]; omega
  rw [eq]
  exact h.other sat m d (by omega) (by omega)

theorem range (sat : A.Attains r) : OneRange A.T where
  simple := h.simple
  vanish a b n hn en := by
    rcases lt_or_ge b a with gt|le
    · exact h.vanish (A.line _) (A.pole _ _) gt
    rw [← dim_zero,
      h.dim_eq (A.line a) (A.pole b n) (b-a) (by omega) (2 * ((b-a:ℕ):ℤ)-n) (by omega)]
    exact h.concentrated sat _ _ (by omega) (by omega)

end Upper
end Scene
end OAI.NumberTheory.Transcendence.MixedTate.MT
