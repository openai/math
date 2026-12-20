/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.HX.Finite
public import OAI.NumberTheory.RankCircuits.Square.WC.Delta

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale}

/-- A book keeps track of degrees of cuts in labelled objects.
Only integral arrows are needed.

Lengths normalized by `unit` (the length *of* the unit object in the
application); scalar comparisons through precision `r`.
Degree plus a large slope times length is monotone.
-/
structure Book {κC : HX.Sig G} (C : HX G κC) where
  unit : G.R
  unit_pos : 0 < unit
  r : G.R
  slope : G.R
  Label : C.Obj → Type 1
  space : Space.{2}
  [law : ∀ X, Law (Label X) space]
  [allLegal : ∀ X, AllLegal (Label X)]
  d' {X} : Label X → X.Sub → G.R
  prod' {X Y} : Label X → Label Y → Label (X ×ₕ Y)
  arrow {X Y} : Label X → Label Y → (X ⟶ₕ Y) → Prop
  legal_d : Legal @d'
  legal_prod : Legal @prod'
  d_bot' {X} (a : Label X) : d' a ⊥ = 0
  slope_mono {X} (a : Label X) : Monotone (fun U => d' a U + slope * (U.dim / unit))
  prod_add {X Y} (a : Label X) (b : Label Y) (U V) :
    d' (prod' a b) (U.prod V) =ₐ[r] d' a U + d' b V
  grade {X Y} {a : Label X} {b : Label Y} {f} : arrow a b f → ∀ U V,
    d' a U + d' b V ≤ₐ[r] d' a (f.stop U V) + d' b (f.pass U V)
  id {X} (a : Label X) : arrow a a (Hom.id X)
  comp {X Y Z} {a : Label X} {b : Label Y} {c : Label Z} {f g} :
    arrow b c g → arrow a b f → arrow a c (g.comp f)
  zero {X Y} (a : Label X) (b : Label Y) : arrow a b 0
  neg {X Y} {a : Label X} {b : Label Y} {f} :
    arrow a b f → arrow a b (-f)
  add {X Y} {a : Label X} {b : Label Y} {f g} :
    arrow a b f → arrow a b g → arrow a b (f+g)
  inl {X Y} (a : Label X) (b : Label Y) : arrow a (prod' a b) (Hom.inl X Y)
  inr {X Y} (a : Label X) (b : Label Y) : arrow b (prod' a b) (Hom.inr X Y)
  fst {X Y} (a : Label X) (b : Label Y) : arrow (prod' a b) a (Hom.fst X Y)
  snd {X Y} (a : Label X) (b : Label Y) : arrow (prod' a b) b (Hom.snd X Y)

namespace Book

attribute [instance] law allLegal
attribute [trop_trigger unit] unit_pos
attribute [cash_rule rhs] unit_pos

variable {κC : HX.Sig G} {C : HX G κC} {B : Book C} {X Y Z : C.Obj}

/-! ## Normalized length -/

section
open scoped Sizes
variable (B) (U V W : X.Sub)

def len : G.R := U.dim / B.unit
def leak : G.R := U.leak V / B.unit

@[legal] theorem legal_len : Legal (fun {X} => @len G _ C B X) := by unfold len; legal
@[legal] theorem legal_leak : Legal (fun {X} => @leak G _ C B X) := by unfold leak; legal


theorem len_nn : 0 ≤ B.len U := by cash unfold [len]
theorem leak_nn : 0 ≤ B.leak U V := by cash unfold [leak]

theorem len_mono : Monotone (B.len (X := X)) := by
  intro A D h
  cash [Sub.dim_mono h] unfold [len]

theorem leak_inf : B.leak U V = B.len U - B.len (U ⊓ V) := by
  cash unfold [leak, len, Sub.leak]

theorem leak_sup : B.leak U V = B.len (U ⊔ V) - B.len V := by
  cash [U.leak_eq V] unfold [leak, len]

theorem len_inf_sup : B.len (U ⊓ V) + B.len (U ⊔ V) = B.len U + B.len V := by
  cash [U.dim_inf_add_sup V] unfold [len]

@[simp] theorem len_bot : B.len (⊥ : X.Sub) = 0 := by simp [len]

@[simp] theorem len_prod (D : Y.Sub) : B.len (U.prod D) = B.len U + B.len D := by
  cash [U.dim_prod D] unfold [len]

theorem len_stop_pass (f : X ⟶ₕ Y) (A D) :
    B.len (f.stop A D) + B.len (f.pass A D) = B.len A + B.len D := by
  cash [f.dim_stop_pass A D] unfold [len]

end

/-! ## Synthetic arrows -/

namespace Label

def prod (a : B.Label X) (b : B.Label Y) : B.Label (X ×ₕ Y) := B.prod' a b
def Arrow (a : B.Label X) (b : B.Label Y) : (X ⟶ₕ Y) → Prop := B.arrow a b

@[legal] theorem legal_prod : Legal (@prod G _ C B) := B.legal_prod


variable (a : B.Label X) (b : B.Label Y) (c : B.Label Z)

theorem arrow_id : a.Arrow a (Hom.id _) := B.id _
theorem arrow_zero : a.Arrow b 0 := B.zero ..
theorem arrow_inl : a.Arrow (a.prod b) (Hom.inl X Y) := B.inl ..
theorem arrow_inr : b.Arrow (a.prod b) (Hom.inr X Y) := B.inr ..
theorem arrow_fst : (a.prod b).Arrow a (Hom.fst X Y) := B.fst ..
theorem arrow_snd : (a.prod b).Arrow b (Hom.snd X Y) := B.snd ..

namespace Arrow

variable {a b c}

theorem comp {g f} : b.Arrow c g → a.Arrow b f → a.Arrow c (g.comp f) :=
  B.comp

theorem add {f g} : a.Arrow b f → a.Arrow b g → a.Arrow b (f+g) :=
  B.add

theorem neg {f} : a.Arrow b f → a.Arrow b (-f) := B.neg

theorem pair {f g} (hf : a.Arrow b f) (hg : a.Arrow c g) :
    a.Arrow (b.prod c) (f.pair g) := by
  have e : f.pair g = (Hom.inl Y Z).comp f + (Hom.inr Y Z).comp g := by ext <;> simp
  exact e.symm ▸ ((b.arrow_inl c).comp hf).add ((b.arrow_inr c).comp hg)

theorem copair {f g} (hf : a.Arrow c f) (hg : b.Arrow c g) :
    (a.prod b).Arrow c (f.copair g) :=
  (hf.comp (arrow_fst ..)).add (hg.comp (arrow_snd ..))

end Arrow


theorem Arrow.prod {W : C.Obj} {a b c} {d : B.Label W} {f g}
    (hf : (a : B.Label X).Arrow (c : B.Label Z) f) (hg : (b : B.Label Y).Arrow d g) :
    (a.prod b).Arrow (c.prod d) (f.prod g) :=
  (hf.comp (arrow_fst ..)).pair (hg.comp (arrow_snd ..))

/-! ## Degree -/

def d : X.Sub → G.R := B.d' a

@[legal] theorem legal_d : Legal (@d G _ C B) := B.legal_d

@[simp] theorem d_bot : a.d ⊥ = 0 := B.d_bot' a

theorem d_prod (U V) : (a.prod b).d (U.prod V) =ₐ[B.r] a.d U + b.d V :=
  B.prod_add a b U V

variable {a b} in
theorem Arrow.grade {f} (h : a.Arrow b f) (U V) :
    a.d U + b.d V ≤ₐ[B.r] a.d (f.stop U V) + b.d (f.pass U V) :=
  B.grade h U V

theorem supermod (U V) :
    a.d U + a.d V ≤ₐ[B.r] a.d (U ⊓ V) + a.d (U ⊔ V) := by
  simpa using a.arrow_id.grade U V


variable {a b} in
theorem Arrow.image {f} (h : a.Arrow b f) (U) :
    a.d U ≤ₐ[B.r] a.d (U ⊓ f.ker) + b.d (f.image U) := by
  simpa using h.grade U ⊥

variable {a b} in
theorem Arrow.inject {f} (h : a.Arrow b f) (hi : f.Injective) (U) :
    a.d U ≤ₐ[B.r] b.d (f.image U) := by
  simpa [hi.ker] using h.image U

/-! ## Monotone degree -/

def g (U : X.Sub) : G.R := a.d U + B.slope * B.len U

@[legal] theorem legal_g : Legal (@g G _ C B) := by unfold g; legal

theorem mono : Monotone a.g := B.slope_mono a

@[simp] theorem g_bot : a.g ⊥ = 0 := by simp [g]

theorem g_prod (U V) : (a.prod b).g (U.prod V) =ₐ[B.r] a.g U + b.g V := by
  unfold g
  rw [len_prod,mul_add]
  trop [a.d_prod b U V]

variable {a b} in
theorem Arrow.gap {f} (_h : a.Arrow b f) (U V) :
    b.g (f.pass U V) - b.g V - (a.g U - a.g (f.stop U V)) =
      b.d (f.pass U V) - b.d V - (a.d U - a.d (f.stop U V)) := by
  cash only [B.len_stop_pass f U V] unfold [g]

variable {a b}
theorem Arrow.grade_g {f} (h : a.Arrow b f) (U V) :
    a.g U + b.g V ≤ₐ[B.r] a.g (f.stop U V) + b.g (f.pass U V) := by
  trop only [h.grade U V,h.gap U V]

/-- Grade, relaxed along a map of intervals. -/
theorem Arrow.rect {f} (h : a.Arrow b f)
    {U U' : X.Sub} {V V' : Y.Sub}
    (i : V ≤ V') (send : f.image U' ≤ V') (back : f.stop U' V ≤ U) :
    a.g U' - a.g U ≤ₐ[B.r] b.g V' - b.g V := by
  have z : f.pass U' V ≤ V' := sup_le send i
  trop only [h.grade_g U' V, a.mono back, b.mono z]

theorem Arrow.graph {f} (h : a.Arrow b f)
    {U : X.Sub} {V : Y.Sub}
    (send : f.image U ≤ V) (back : U ⊓ f.ker ≤ ⊥) :
    a.g U ≤ₐ[B.r] b.g V := by
  have e := h.rect (V := ⊥) (U := ⊥) bot_le send (by simpa using back)
  simpa using e

end Label

/-! ## Affordable cuts -/

namespace Label

@[trop_unfold] def Cheap (a : B.Label X) (U : X.Sub) : Prop :=
  a.d U ≼ₐ[B.r] 1

theorem cheap_bot (a : B.Label X) : a.Cheap ⊥ := by trop [a.d_bot]

structure Solid (a : B.Label X) : Prop where
  len : B.len (⊤ : X.Sub) ≼ₐ[B.r] 1
  upper (U) : max (a.d U) 0 ≼ₐ[B.r] 1
  top : a.Cheap ⊤

variable {a : B.Label X} {b : B.Label Y}

theorem Solid.len_cut (h : a.Solid) (U : X.Sub) : B.len U ≼ₐ[B.r] 1 := by
  trop [h.len, B.len_nn U, B.len_mono (le_top (a := U))]

theorem Cheap.prod {U V} (h : a.Cheap U) (k : b.Cheap V) :
    (a.prod b).Cheap (U.prod V) := by
  trop [a.d_prod b U V]

theorem Solid.cut (sa : a.Solid) (sb : b.Solid) {f} (h : a.Arrow b f)
    {U V} (u : a.Cheap U) (v : b.Cheap V) :
    a.Cheap (f.stop U V) ∧ b.Cheap (f.pass U V) := by
  trop [h.grade U V, sa.upper (f.stop U V), sb.upper (f.pass U V)]

theorem Solid.inf (sa : a.Solid) {U V} (u : a.Cheap U) (v : a.Cheap V) :
    a.Cheap (U ⊓ V) := by
  simpa using (sa.cut sa a.arrow_id u v).1

theorem Solid.sup (sa : a.Solid) {U V} (u : a.Cheap U) (v : a.Cheap V) :
    a.Cheap (U ⊔ V) := by
  simpa using (sa.cut sa a.arrow_id u v).2

theorem Solid.image (sa : a.Solid) (sb : b.Solid) {f} (h : a.Arrow b f)
    {U} (u : a.Cheap U) : b.Cheap (f.image U) := by
  simpa using (sa.cut sb h u b.cheap_bot).2

end Label
end Book
end OAI.NumberTheory.RankCircuits.MW
