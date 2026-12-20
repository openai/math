module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.K0
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Sub
public import OAI.NumberTheory.Transcendence.Geo.Cycle.Chow
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

import OAI.NumberTheory.Transcendence.Geo.Ideal.FG


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

variable {X Y Z : Scheme.{0}}

section Closed

open Filter TopologicalSpace

/-- The ideal as a submodule of the structure sheaf. -/
def idealSub (I : X.IdealSheafData) : X.𝒪.self.Sub where
  stalk x := I.stalk x
  isOpen := by
    intro U s hs x hx hm
    obtain ⟨t, ht, e⟩ := Sheets.Good.exists_extend hs
    have ht' : X.RegAt x t := X.regAt_𝒪.mp (ht hx.down)
    have h := I.eventually_mem_stalk ht' (show t x ∈ I.stalk x from by rw [e x hx]; exact hm)
    obtain ⟨V, hV, hVo, hx'⟩ := mem_nhds_iff.mp (h.and (U.isOpen.eventually_mem hx.down))
    refine ⟨⟨V,hVo⟩, ⟨hx'⟩, homOfLE (fun _ hy => (hV hy).2), Subsingleton.elim _ _, ?_⟩
    intro y hy
    rw [← e]
    exact (hV hy.down).1

/-- Structure sheaf of a closed subscheme, as a module on X. -/
abbrev closedMod (I : X.IdealSheafData) : SheafM X :=
  (idealSub I).quotient

lemma closedMod_fp (I : X.IdealSheafData) [IsLocallyNoetherian X] : (closedMod I).FP := by
  intro x
  obtain ⟨n, s, hs, h⟩ := (I.fg.fgAt x).exists_span
  let f (y : X) := Finsupp.linearCombination (X.Os y) (fun i => s i y)
  have hf : (X.𝒪.free (Fin n)).HomRegAt X.𝒪.self x f :=
    ModSh.homRegAt_linearCombination (fun i => X.regAt_𝒪.mpr (hs i))
  obtain ⟨g,hg,bg⟩ := X.𝒪.freeOn_self Set.univ
  let e := ModSh.Equiv.ofBijective hg.hom (fun y => bg y trivial)
  apply ModSh.PresAt.fpAt (ι := Unit) (κ := Fin n)
  rw [ModSh.presAt_iff]
  refine ⟨_, _, ((idealSub I).mkQ.homRegAt x).comp (e.toHom.homRegAt x),
    (e.symm.toHom.homRegAt x).comp hf, .of_forall ?_, h.mono (fun y hy z => ?_)⟩
  · intro y
    exact ((idealSub I).mkQ_surjective y).comp (e y).surjective
  · have hy' : I.stalk y = (f y).range := hy.trans (Finsupp.range_linearCombination _).symm
    refine (Submodule.Quotient.mk_eq_zero (x := (show X.Os y from e y z)) (I.stalk y)).trans ?_
    rw [hy']
    exact exists_congr fun _ => (e y).symm_apply_eq.symm

/-- Ideal of the reduced closure. -/
def pointIdeal (x : X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {x})

lemma support_pointIdeal (x : X) : (pointIdeal x).support = Closeds.closure {x} :=
  SetLike.coe_injective (Scheme.IdealSheafData.coe_support_vanishingIdeal _)

variable [IsLocallyNoetherian X]

def G0.closed (I : X.IdealSheafData) : G0 X :=
  G0.mk (closedMod_fp I)

/-- The K-class of the structure sheaf, when K₀ → G₀ is bijective. -/
def K0.closed (I : X.IdealSheafData) : K0 X :=
  G0.resolve X (G0.closed I)

def K0.prime (x : X) : K0 X :=
  K0.closed (pointIdeal x)

end Closed

section Cycle

open SFT
variable {k : Type} [Field k] (S : SchFT k) (r : ℕ)
variable {A : Type*} [AddCommGroup A]

abbrev PrimeIndex : Type := {x : S.X // Order.coheight x = r}

def cycleCoords : S.Cycles r →+ (PrimeIndex S r →₀ ℤ) where
  toFun c := Finsupp.ofSupportFinite (fun x => c.coeff x.val)
    (c.finite.preimage Subtype.val_injective.injOn)
  map_zero' := Finsupp.ext fun _ => rfl
  map_add' _ _ := Finsupp.ext fun _ => rfl

@[simp] lemma cycleCoords_apply (c : S.Cycles r) (x) : cycleCoords S r c x = c.coeff x.val := rfl

lemma cycleCoords_prime (x : S.X) (hx : Order.coheight x = r) :
    cycleCoords S r (Cycles.prime x hx) = Finsupp.single ⟨x,hx⟩ 1 := by
  classical
  ext y
  simp [Finsupp.single_apply, Subtype.ext_iff, eq_comm]

variable (f : ∀ x : S.X, Order.coheight x = r → A)

/-- Linear extension from prime cycles. -/
def cycleLift : S.Cycles r →+ A :=
  (Finsupp.liftAddHom (fun x : PrimeIndex S r =>
    zmultiplesHom A (f x.1 x.2))).comp (cycleCoords S r)

@[simp] lemma cycleLift_prime (x : S.X) (hx : Order.coheight x = r) :
    cycleLift S r f (Cycles.prime x hx) = f x hx := by
  simp [cycleLift, cycleCoords_prime]

lemma cycleLift_apply (c : S.Cycles r) :
    cycleLift S r f c =
      ∑ x ∈ (cycleCoords S r c).support, c.coeff x.val • f x.1 x.2 := by
  rw [cycleLift, AddMonoidHom.comp_apply, Finsupp.liftAddHom_apply]
  rfl

def cycleCoeff (x : S.X) : S.Cycles r →+ ℤ where
  toFun c := c.coeff x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma cycleCoeff_apply (x : S.X) (c : S.Cycles r) : cycleCoeff S r x c = c.coeff x := rfl

lemma cycleCoords_injective : Function.Injective (cycleCoords S r) := by
  rw [injective_iff_map_eq_zero]
  intro c h
  apply Cycles.ext
  intro x
  by_contra! hx
  exact hx (DFunLike.congr_fun h ⟨x,Cycles.codim hx⟩)

variable {S r}

lemma cycle_sum (c : S.Cycles r) :
    ∑ x ∈ (cycleCoords S r c).support,
      c.coeff x.val • Cycles.prime x.1 x.2 = c := by
  apply cycleCoords_injective
  rw [map_sum]
  simp only [map_zsmul, cycleCoords_prime, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Finsupp.sum_single _

lemma cycle_induction' {P : S.Cycles r → Prop} (c : S.Cycles r)
    (prime : ∀ x hx, c.coeff x ≠ 0 → P (Cycles.prime x hx))
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b)) (neg : ∀ a, P a → P (-a)) :
    P c := by
  rw [← cycle_sum c]
  let G : AddSubgroup _ := {
    carrier := {x | P x}
    zero_mem' := zero
    add_mem' := add _ _
    neg_mem' := neg _
  }
  exact G.sum_mem fun x hx => G.zsmul_mem (prime x.1 x.2 (Finsupp.mem_support_iff.mp hx)) _

@[elab_as_elim]
lemma cycle_induction {P : S.Cycles r → Prop} (c : S.Cycles r)
    (prime : ∀ x hx, P (Cycles.prime x hx))
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b)) (neg : ∀ a, P a → P (-a)) :
    P c :=
  cycle_induction' c (fun x hx _ => prime x hx) zero add neg

variable (S r)

/-- K representative of a cycle (for smooth quasi-projective S).
Not a priori respecting rational equivalence. -/
def K0.cycle : S.Cycles r →+ K0 S.X :=
  cycleLift S r (fun x _ => K0.prime x)

@[simp] lemma K0.cycle_prime (x : S.X) (hx : Order.coheight x = r) :
    cycle S r (Cycles.prime x hx) = K0.prime x :=
  cycleLift_prime ..

end Cycle

namespace K0

/-- Codimension filtration. -/
def filt (X : Scheme.{0}) [IsLocallyNoetherian X] (r : ℕ) : AddSubgroup (K0 X) :=
  AddSubgroup.closure {a | ∃ x : X, r ≤ Order.coheight x ∧ prime x = a}

lemma prime_mem [IsLocallyNoetherian X] {r : ℕ} {x : X} (hx : r ≤ Order.coheight x) :
    prime x ∈ filt X r :=
  AddSubgroup.subset_closure ⟨x,hx,rfl⟩

def difference (L : X.Line) : K0 X →+ K0 X :=
  .id _ - twist (L⁻¹)

lemma difference_apply (L : X.Line) (x) : difference L x = x - twist (L⁻¹) x := rfl

end K0

@[simp] lemma G0.closed_top (X : Scheme.{0}) [IsLocallyNoetherian X] :
    G0.closed (⊤ : X.IdealSheafData) = 0 := by
  apply KGroup.mk_zero
  intro x
  change Subsingleton (X.Os x ⧸ (⊤ : X.IdealSheafData).stalk x)
  rw [Scheme.IdealSheafData.stalk_top]
  infer_instance

@[simp] lemma K0.closed_top (X : Scheme.{0}) [IsLocallyNoetherian X] :
    K0.closed (⊤ : X.IdealSheafData) = 0 := by
  rw [K0.closed, G0.closed_top, map_zero]

lemma K0.mk_eq {M N : SheafM X} (hm : M.VB) (hn : N.VB) (h : M = N) :
    K0.mk hm = K0.mk hn := by cases h; rfl

lemma KRegular.closed_bot [IsLocallyNoetherian X] (h : KRegular X) :
    K0.closed (⊥ : X.IdealSheafData) = K0.line 1 := by
  have h0 : G0.mk X.𝒪.vb_self.fp = G0.closed (⊥ : X.IdealSheafData) := by
    refine G0.mk_bij _ _ (idealSub ⊥).mkQ fun x => ⟨?_, (idealSub ⊥).mkQ_surjective x⟩
    rw [injective_iff_map_eq_zero]
    intro a ha
    have := (Submodule.Quotient.mk_eq_zero (x := (show X.Os x from a)) ((⊥ : X.IdealSheafData).stalk x)).mp ha
    rwa [Scheme.IdealSheafData.stalk_bot] at this
  rw [K0.closed, ← h0, h.resolve_vb X.𝒪.vb_self]
  exact K0.mk_eq _ _ LineBundle.toMod_one.symm

section API

open K0

/-- Consequences of resolution for a scheme. The last two properties concern functoriality
in the category of schemes, so also apply across change of base. -/
structure PrimeLaw (Y : Scheme.{0}) [IsLocallyNoetherian Y] : Prop where
  regular : KRegular Y
  pull_flat {X : Scheme.{0}} [IsLocallyNoetherian X] (hx : KRegular X)
      (f : X ⟶ Y) (hf : Flat f) (I : Y.IdealSheafData) :
    K0.pull f (closed I) = closed (I.comap f)
  pull_cart {X T S : Scheme.{0}} [IsLocallyNoetherian X] (hx : KRegular X)
      {f : X ⟶ Y} {a : X ⟶ T} {b : Y ⟶ S} {g : T ⟶ S}
      (sq : IsPullback f a b g) (hb : Flat b)
      (I : Y.IdealSheafData) (hI : Flat (I.subschemeι ≫ b)) :
    K0.pull f (closed I) = closed (I.comap f)

/-- The cycle-facing K package over a field. -/
structure PrimeFieldLaw {k : Type} [Field k] (S : SchFT k) : Prop extends PrimeLaw S.X where
  -- dévissage
  filt_zero : filt S.X 0 = ⊤
  fundamental (r : ℕ) (I : S.X.IdealSheafData) (hI : S.CodimGE r I.support) :
    closed I - cycle S r (S.fundamental r I) ∈ filt S.X (r+1)
  -- one proper line cut
  cut (x : S.X) (L : S.X.Line) (s : S.X.Raw) (hs : L.Reg s) (hn : IsUnit (s x))
      (I : S.X.IdealSheafData)
      (hI : ∀ y, I.stalk y = (pointIdeal x).stalk y ⊔ Ideal.span {s y}) :
    difference L (prime x) = closed I
  -- finite intersection in the regular locus (the I condition says the closed subscheme
  -- is exactly the joint zero locus on the reduced closure)
  multi (x : S.X) (n : ℕ) (L : S.X.Line) (s : Fin n → S.X.Raw) (hs : ∀ j, L.Reg (s j))
      (I : S.X.IdealSheafData)
      (hI : ∀ y, I.stalk y = (pointIdeal x).stalk y ⊔ Ideal.span (Set.range fun j => s j y))
      (hd : Order.height x = n)
      (hf : ∀ y ∈ I.support, IsClosed ({y} : Set S.X))
      (hr : ∀ y ∈ I.support, IsRegularLocalRing (S.X.Os y ⧸ (pointIdeal x).stalk y)) :
    ((difference L : _ → _)^[n]) (prime x) = closed I

class CycleIntersection : Prop where
  field {k : Type} [Field k] (S : SchFT k)
      (hs : Smooth S.π) (hq : IsQuasiProjective S.π) :
    PrimeFieldLaw S
  dvr {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      (S : SchFT R) [IsLocallyNoetherian S.X]
      (hs : Smooth S.π) (hq : IsQuasiProjective S.π) :
    PrimeLaw S.X
  pull_open {k : Type} [Field k] {S : SchFT k} (hs : PrimeFieldLaw S)
      {Y : Scheme.{0}} [IsLocallyNoetherian Y] (hy : PrimeLaw Y)
      (f : S.X ⟶ Y) (hf : IsOpenImmersion f) :
    Function.Surjective (K0.pull f)

end API

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
