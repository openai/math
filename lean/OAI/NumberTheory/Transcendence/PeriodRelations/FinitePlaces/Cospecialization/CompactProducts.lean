module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Cospecialization.CompactCochains
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Cospecialization.Compactification
public import OAI.NumberTheory.Transcendence.Et.RelativeCup
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness

/-!
# Products and finiteness

At finite coefficients, external product on the compact complexes.
Simply SchPair product (Deep/Et); interface via inclusion in the ambient.

Also finiteness of compact supports at every prime-power level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Cospecialization.Compact

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.SFT (XHom)
open Function (Injective Surjective Bijective)
open Et (SchPair)

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

variable {S T : Scheme.{0}}
variable {R R' : Type} [CommRing R] [CommRing R']

/-! ### Ambient external product -/

section External
variable (R) {X Y Z X' Y' Z' : Scheme.{0}}

def external (x : Z ⟶ X) (y : Z ⟶ Y) :
    Cx.Pairing (Et.cochain R X) (Et.cochain R Y) (Et.cochain R Z) :=
  (Et.cupMul Z R).pre (Et.pull R x) (Et.pull R y)

lemma external_bilinear (x : Z ⟶ X) (y : Z ⟶ Y) :
    (external R x y).Bilinear R :=
  Et.cupMul_bilinear.pre (Et.pull_linear R R _) (Et.pull_linear R R _)

lemma pull_external {x : Z ⟶ X} {y : Z ⟶ Y} {x' : Z' ⟶ X'} {y' : Z' ⟶ Y'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    (hx : x ≫ a = c ≫ x') (hy : y ≫ b = c ≫ y') :
    (external R x' y').Maps (external R x y)
      (Et.pull R a) (Et.pull R b) (Et.pull R c) := by
  intro i j k h p q
  unfold external
  simp only [Cx.Pairing.pre_f_apply, Et.cupMul]
  rw [Et.cup_pull, Cx.square_f_apply
    (show (Et.pull R c).comp (Et.pull R x') = _ from
      (Et.pull_comp ..).symm.trans ((congrArg (Et.pull R) hx.symm).trans (Et.pull_comp ..))),
    Cx.square_f_apply
    (show (Et.pull R c).comp (Et.pull R y') = _ from
      (Et.pull_comp ..).symm.trans ((congrArg (Et.pull R) hy.symm).trans (Et.pull_comp ..)))]

variable {R}

lemma post_external (r : R →+* R') (x : Z ⟶ X) (y : Z ⟶ Y) :
    (external R x y).Maps (external R' x y)
      (Et.post X r.toAddMonoidHom) (Et.post Y r.toAddMonoidHom)
      (Et.post Z r.toAddMonoidHom) := by
  intro i j k h p q
  simp only [external, Cx.Pairing.pre_f_apply]
  rw [Et.cupMul_post r, Cx.square_f_apply (Et.post_pull ..),
    Cx.square_f_apply (Et.post_pull ..)]

end External

/-! ### Compact API -/

section Product

variable {X Y Z : SFT S}
variable {M : X.CModel} {N : Y.CModel} {L : Z.CModel}
variable {X' Y' Z' : SFT T}
variable {M' : X'.CModel} {N' : Y'.CModel} {L' : Z'.CModel}
variable {u : S ⟶ T} {f : XHom u X X'} {g : XHom u Y Y'} {k : XHom u Z Z'}

abbrev wallSpan (s : Span M N L) :
    (wall M).CupDatum (wall N) (wall L) where
  fst := s.l.hom
  snd := s.r.hom
  cover := by simpa only [boundary] using s.cover

namespace C

variable (R)

/-- Compact external product pairing. -/
def prod (s : Span M N L) : Cx.Pairing (C R M) (C R N) (C R L) :=
  (wallSpan s).cochainPairing R

lemma prod_bilinear (s : Span M N L) : (prod R s).Bilinear R :=
  (wallSpan s).bilinear R

/-- Strict inclusion into cochains on the compactification. -/
def inc (M : X.CModel) : C R M ⟶ₖ Et.cochain R M.P.X :=
  ((wall M).sub R).ι.rg

lemma inj (M : X.CModel) (i : ℤ) : Injective ((inc R M).f i) :=
  ((wall M).sub R).shortExact.rg.inj i

lemma inc_pull (a : M.Ext M' f) :
    (inc R M).comp (pull R a) =
      (Et.pull R a.p.hom).comp (inc R M') :=
  SchPair.Hom.ι_rg_square (wallMap a) R

variable {R} in
lemma inc_post (r : R →+ R') (M : X.CModel) :
    (inc R' M).comp (post r M) =
      (Et.post _ r).comp (inc R M) := by
  rw [inc, inc, post, Et.post,
    ← CxSh.Hom.rg_comp, ← CxSh.Hom.rg_comp]
  rfl

lemma inc_prod (s : Span M N L) :
    (prod R s).Maps (external R s.l.hom s.r.hom)
      (inc R M) (inc R N) (inc R L) :=
  fun _ _ _ h p q => (wallSpan s).maps R h p q

lemma pull_prod {s : Span M N L} {t : Span M' N' L'}
    {a : M.Ext M' f} {b : N.Ext N' g} {c : L.Ext L' k}
    (h : s.Comm t a b c) :
    (prod R t).Maps (prod R s) (pull R a) (pull R b) (pull R c) := by
  intro i j n e p q
  apply inj R L n
  rw [Cx.square_f_apply (inc_pull ..), inc_prod, inc_prod,
    Cx.square_f_apply (inc_pull ..), Cx.square_f_apply (inc_pull ..),
    pull_external R h.left h.right]

variable {R}

lemma post_prod (r : R →+* R') (s : Span M N L) :
    (prod R s).Maps (prod R' s)
      (post r.toAddMonoidHom M)
      (post r.toAddMonoidHom N)
      (post r.toAddMonoidHom L) :=
  (wallSpan s).maps_post r

end C
end Product

/-! ### Finiteness and bounds -/

private lemma finite_exact {A B D : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup D] {f : A →+ B} {g : B →+ D}
    (h : Function.Exact f g) (hf : Finite A) (hg : Finite D) : Finite B := by
  classical
  refine Finite.of_surjective (fun p : A × D => f p.1 + Function.invFun g p.2)
    (fun b => ?_)
  have e : g (b - Function.invFun g (g b)) = 0 := by
    rw [map_sub, Function.invFun_eq (f := g) (by exact ⟨b,rfl⟩), sub_self]
  obtain ⟨a,ha⟩ := (h _).mp e
  exact ⟨(a,g b), eq_sub_iff_add_eq.mp ha⟩

namespace C

variable [CompactSupports.EtSetup.{0}] [EtaleRealization.Finiteness]
variable {k : Type} [Field k] [IsAlgClosed k]
variable {X : SFT (Sp k)} (M : X.CModel)
variable {l : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0)

include hl

lemma finite_pow (n : ℕ) (i : ℤ) : Finite ((C (ZMod (l^n)) M).H i) := by
  have := finite_exact
    ((Cx.fiber.les (Et.pull (ZMod (l^n)) M.b.hom)).left (sub_add_cancel i 1))
    ((EtaleRealization.Finiteness.proper M.D.π hl).finite n _)
    ((EtaleRealization.Finiteness.proper M.P.π hl).finite n _)
  exact Finite.of_injective _ (qiso_fiber _ M i).1

lemma bdd_pow :
    ∃ b : ℤ, ∀ i > b, ∀ n : ℕ, Subsingleton ((C (ZMod (l^n)) M).H i) := by
  obtain ⟨d, hd⟩ := (EtaleRealization.Finiteness.proper M.D.π hl).bdd
  obtain ⟨p, hp⟩ := (EtaleRealization.Finiteness.proper M.P.π hl).bdd
  refine ⟨max (d+1) p, fun i hi n => ?_⟩
  have := Cx.zero_of_exact_zero
    ((Cx.fiber.les (Et.pull (ZMod (l^n)) M.b.hom)).left (sub_add_cancel i 1))
    (hd _ (by omega) n) (hp _ (by omega) n)
  exact (qiso_fiber _ M i).1.subsingleton

lemma finite (i : ℤ) : Finite ((C (ZMod l) M).H i) := by
  rw [← pow_one l]
  exact finite_pow M hl 1 i

lemma bdd :
    ∃ b : ℤ, ∀ i > b, Subsingleton ((C (ZMod l) M).H i) := by
  obtain ⟨b,hb⟩ := bdd_pow M hl
  refine ⟨b, fun i hi => ?_⟩
  rw [← pow_one l]
  exact hb i hi 1

end C

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Cospecialization.Compact
