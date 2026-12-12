module

public import OAI.NumberTheory.Transcendence.Shared.SchemeFrobenius
import OAI.NumberTheory.Transcendence.Deep.Et.GenHomotopy
public import OAI.NumberTheory.Transcendence.Deep.Et.SchPair
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import OAI.NumberTheory.Transcendence.Geo.Topos.Radjoint

/-!
# Relative cyclic descent from a clopen piece

For a finite morphism of pairs, identifying the boundary upstairs with the
inverse image of the boundary downstairs. Suppose one cut upstairs is
fiberwise a cyclic torsor, with global operator. If relative H⁰ upstairs
vanishes then relative H¹ downstairs maps isomorphically to the invariants
on that cut.

Proof: apply pushforward in the category of sheaves. The operator minus
identity and the norm furnish an exact sequence on these sheaves
(check on geometric fibers at closed points), so the conclusion follows
by a low-cohomology argument.
Also, absolute Frobenius acts trivially on étale cohomology (including relative).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry
open Function (Injective Bijective)

namespace EtSite

variable {X : Scheme.{0}} {k : Type} [Field k] [IsAlgClosed k]
  (q : X ⟶ Sp k) [LocallyOfFiniteType q]

open Scheme (GeomPt)

/-- Any étale germ is transported from some rational point. -/
public lemma act_from_closed {A : X.GeomPt → Type*} (a : Sheets (S := EtSite X) A)
    (p : X.GeomPt) (z : A p) :
    ∃ (x : Sp k ⟶ X), x ≫ q = 𝟙 _ ∧ ∃ g : (EtSite X).Gen (GeomPt.of x) p,
      ∃ w, g.act a w = z := by
  obtain ⟨U, t, s, hs, rfl⟩ := a.exists_good z
  change X.EtChart at U
  change p.Lift U.hom at t
  have := LocallyOfFiniteType.jacobsonSpace (U.hom ≫ q)
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty t.up.center).closure
    isClosed_closure.isLocallyClosed
  let u := GeomPt.of (pointOfClosedPoint (U.hom ≫ q) y hc)
  have e : u.center = y := pointOfClosedPoint_apply _ _ hc _
  obtain ⟨h⟩ := (Site.Gen.nonempty_et u t.up).mpr
    (e.symm ▸ specializes_iff_mem_closure.mpr hy)
  let t' := u.taut U.hom
  let g := h.send (map U.hom) (u.push U.hom) p rfl t.push_up
  have hgt : g.on t' = t := by
    rw [Site.Gen.on_eq]
    exact (g.up_exists_iff t' t).mp ⟨h, rfl⟩
  refine ⟨u.hom ≫ U.hom, ?_, g, s (u.push U.hom) t', ?_⟩
  · rw [Category.assoc]
    exact pointOfClosedPoint_comp _ _ hc
  · exact (g.act_good hs t').trans (congrArg (s p) hgt)

variable {A : CxSh (EtSite X)} {B : CxSh (EtSite X)} {C : CxSh (EtSite X)}

lemma act_ker (f : A.Hom B) (p : X.GeomPt) (i : ℤ) (z) (hz : (f.app p).f i z = 0) :
    ∃ (x : Sp k ⟶ X), x ≫ q = 𝟙 _ ∧ ∃ g : (EtSite X).Gen (GeomPt.of x) p,
      ∃ w, (f.app (GeomPt.of x)).f i w = 0 ∧ (g.actCx A).f i w = z := by
  obtain ⟨x, hx, g, w, hw⟩ := act_from_closed q (f.ker.cx.sheets i) p ⟨z, hz⟩
  refine ⟨x, hx, g, w.1, w.2, ?_⟩
  change ((g.actCx A).comp (f.ker.ι.app _)).f i w = z
  rw [g.actCx_nat, Cx.Hom.comp_f, AddMonoidHom.comp_apply, Site.Gen.actCx_apply, hw]
  rfl

public lemma injective_of_kpt (f : A.Hom B) (i : ℤ)
    (h : ∀ (x : Sp k ⟶ X), x ≫ q = 𝟙 _ → Injective ((f.app (GeomPt.of x)).f i))
    (p : X.GeomPt) : Injective ((f.app p).f i) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨x, hx, g, w, hw, rfl⟩ := act_ker q f p i z hz
  rw [(injective_iff_map_eq_zero _).mp (h x hx) w hw, map_zero]

lemma nat_act {p x : X.GeomPt} (g : (EtSite X).Gen x p) (f : A.Hom B) (i : ℤ) (w) :
    (f.app p).f i ((g.actCx A).f i w) = (g.actCx B).f i ((f.app x).f i w) :=
  congrArg (fun u => u.f i w) (g.actCx_nat f).symm

public lemma exact_of_kpt (f : A.Hom B) (t : B.Hom C) (i : ℤ)
    (h : ∀ (x : Sp k ⟶ X), x ≫ q = 𝟙 _ →
      Function.Exact ((f.app (GeomPt.of x)).f i) ((t.app (GeomPt.of x)).f i))
    (p : X.GeomPt) : Function.Exact ((f.app p).f i) ((t.app p).f i) := by
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx, g, w, hw, rfl⟩ := act_ker q t p i z hz
    obtain ⟨v, rfl⟩ := (h x hx w).mp hw
    rw [← nat_act]
    exact Set.mem_range_self _
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx, g, w, rfl⟩ := act_from_closed q (A.sheets i) p y
    rw [← g.actCx_apply, nat_act, nat_act,
      (h x hx _).mpr (Set.mem_range_self _), map_zero]

end EtSite

namespace Cx

lemma cycle_low_zero {Z : Cx} (zb : Z.IsGE 0) (z0 : Subsingleton (Z.H 0))
    (v : Z.E 0) (hv : Z.Cycle v) : v = 0 := by
  obtain ⟨u, rfl⟩ := (bdry_iff (i := -1) (j := 0) rfl _).mp (exact_iff.mp z0 _ hv)
  rw [(zb _ (by decide)).elim u 0, map_zero]

lemma exact_low {X : Cx} {Y : Cx} {Z : Cx} {W : Cx}
    (f : X ⟶ₖ Y) (g : Y ⟶ₖ Z) (h : Z ⟶ₖ W)
    (hf : ∀ i, Injective (f.f i))
    (fg : ∀ i, Function.Exact (f.f i) (g.f i))
    (gh : ∀ i, Function.Exact (g.f i) (h.f i))
    (zb : Z.IsGE 0) (wb : W.IsGE 0)
    (z0 : Subsingleton (Z.H 0)) (w0 : Subsingleton (W.H 0)) :
    Injective (f.H 1) ∧ Function.Exact (f.H 1) (g.H 1) := by
  have e : (0:ℤ) + 1 = 1 := rfl
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    rw [f.H_cl hx, cl_eq_zero (hx.map f), bdry_iff e] at ha
    obtain ⟨y, hy⟩ := ha
    obtain ⟨v, rfl⟩ := (fg 0 y).mp <| cycle_low_zero zb z0 _ (by
      rw [cycle_iff e, g.comm, hy, (fg _).apply_apply_eq_zero])
    rw [f.comm] at hy
    rw [← hf _ hy, cl_d]
  intro b
  constructor
  · intro hb
    obtain ⟨y, hy, rfl⟩ := cl_surj b
    rw [g.H_cl hy, cl_eq_zero (hy.map g), bdry_iff e] at hb
    obtain ⟨z, hz⟩ := hb
    obtain ⟨v, rfl⟩ := (gh 0 z).mp <| cycle_low_zero wb w0 _ (by
      rw [cycle_iff e, h.comm, hz, (gh _).apply_apply_eq_zero])
    obtain ⟨x, hx⟩ := (fg 1 (y - Y.d e v)).mp (by rw [map_sub, ← g.comm, hz, sub_self])
    have hc : X.Cycle x := by
      unfold Cycle
      apply hf
      rw [map_zero, ← f.comm, hx]
      exact hy.sub (cycle_d e v)
    exact ⟨X.cl x, by rw [f.H_cl hc, hx, cl_sub hy (cycle_d e v), cl_d, sub_zero]⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    rw [f.H_cl hx, g.H_cl (hx.map f), (fg _).apply_apply_eq_zero, cl_zero]

end Cx

/-- Injectivity and exactness on derived global sections H¹ for the first two arrows
of an exact sequence, when the latter terms have vanishing H⁰. -/
public lemma CxSh.exact_low {S : Site}
    {X : CxSh S} {Y : CxSh S} {Z : CxSh S} {W : CxSh S}
    (f : X.Hom Y) (g : Y.Hom Z) (h : Z.Hom W)
    (hf : ∀ p i, Injective ((f.app p).f i))
    (fg : ∀ p i, Function.Exact ((f.app p).f i) ((g.app p).f i))
    (gh : ∀ p i, Function.Exact ((g.app p).f i) ((h.app p).f i))
    (zb : Z.IsGE 0) (wb : W.IsGE 0)
    (z0 : Subsingleton (Z.Rsections.H 0)) (w0 : Subsingleton (W.Rsections.H 0)) :
    Injective (f.rg.H 1) ∧ Function.Exact (f.rg.H 1) (g.rg.H 1) :=
  Cx.exact_low _ _ h.rg
    (fun i => f.test_onCochains g (.const S Unit) .inj i (fun _ _ _ _ => hf _ _))
    (fun i => f.test_onCochains g (.const S Unit) .exact i (fun _ _ _ _ => fg _ _))
    (fun i => g.test_onCochains h (.const S Unit) .exact i (fun _ _ _ _ => gh _ _))
    zb.Rsections wb.Rsections z0 w0

namespace Et.SchPair.CyclicAux

open Finset

lemma cyclic_exact
    {A : Type*} {B : Type*} {C : Type*} {I : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (G D N : B →+ B)
    {d : ℕ} (hd : 0 < d) (σ : I → I) (s : Set I) (i₀ : I)
    (hp : Function.IsPeriodicPt σ d i₀)
    (ho : Set.BijOn (fun i : ℕ => σ^[i] i₀) (Set.Iio d) s)
    (hD : ∀ x, D x = G x - x)
    (hN : ∀ x, N x = ∑ i ∈ range d, G^[i+1] x)
    (ρ : A → C) (hρ : Bijective ρ)
    (L : I → B →+ C) (hL : Bijective (fun x i => L i x))
    (f₁ : ∀ i ∈ s, ∀ y, L i (f y) = ρ y)
    (f₀ : ∀ i, i ∉ s → ∀ y, L i (f y) = 0)
    (G₁ : ∀ i ∈ s, ∀ x, L i (G x) = L (σ i) x)
    (G₀ : ∀ i, i ∉ s → ∀ x, L i (G x) = 0) :
    Injective f ∧ Function.Exact f D ∧ Function.Exact D N := by
  classical
  let o (i : ℕ) := σ^[i] i₀
  have p : Function.Periodic o d := fun i => by
    unfold o
    rw [Function.iterate_add_apply, hp.eq]
  change Set.BijOn o _ _ at ho
  have mem i : o i ∈ s := p.map_mod_nat i ▸ ho.1 (Nat.mod_lt _ hd)
  have Gσ i x : L (o i) (G x) = L (o (i+1)) x := by
    rw [G₁ _ (mem i), show o (i+1) = σ (o i) from Function.iterate_succ_apply' ..]
  have ext {x y : B}
      (on : ∀ i < d, L (o i) x = L (o i) y)
      (off : ∀ i, i ∉ s → L i x = L i y) : x = y := by
    refine hL.1 (funext fun i => ?_)
    by_cases hi : i ∈ s
    · obtain ⟨j, hj, rfl⟩ := ho.surjOn hi
      exact on j hj
    exact off i hi
  refine ⟨?_, ?_, ?_⟩
  · exact fun _ _ e => hρ.1 (by rw [← f₁ _ (mem 0), e, f₁ _ (mem 0)])
  · intro x
    rw [hD, sub_eq_zero]
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hρ.2 (L (o 0) x)
      refine ⟨y, ext (fun i _ => ?_) (fun i hi => ?_)⟩
      · rw [f₁ _ (mem i), hy]
        induction i with
        | zero => rfl
        | succ i ih => rw [← Gσ, hx, ← ih (by omega)]
      · rw [f₀ _ hi, ← hx, G₀ _ hi]
    · rintro ⟨y, rfl⟩
      exact ext (fun i _ => by rw [Gσ, f₁ _ (mem i), f₁ _ (mem _)])
        (fun i hi => by rw [G₀ _ hi, f₀ _ hi])
  have Giter i j x : L (o i) (G^[j] x) = L (o (i+j)) x := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply, ih, Gσ, Nat.add_assoc]
  have Nσ i x : L (o i) (N x) = ∑ j ∈ range d, L (o (i+j)) x := by
    rw [hN, map_sum]
    simp_rw [Giter]
    have e := sum_range_succ' (fun j => L (o (i+j)) x) d
    rw [sum_range_succ, p i, Nat.add_zero] at e
    exact add_right_cancel e.symm
  intro x
  constructor
  · intro hx
    let z j := ∑ k ∈ range j, L (o k) x
    have zd : z d = 0 := by simpa [hx, z] using (Nσ 0 x).symm
    obtain ⟨y, hy⟩ := hL.2 (fun i => if i ∈ s then z (Function.invFunOn o (Set.Iio d) i) else -L i x)
    replace hy i := congrFun hy i
    dsimp only at hy
    have yz i (hi : i < d) : L (o i) y = z i := by
      rw [hy, ite_eq_left (mem i), ho.injOn.leftInvOn_invFunOn hi]
    have yz' i (hi : i ≤ d) : L (o i) y = z i := by
      rcases hi.eq_or_lt with rfl|lt
      · rw [show o i = o 0 from hp.eq, yz _ hd, zd]
        exact sum_range_zero _
      exact yz _ lt
    refine ⟨y, ext (fun i hi => ?_) (fun i hi => ?_)⟩
    · rw [hD, map_sub, Gσ, yz' _ hi, yz _ hi]
      simp [z, sum_range_succ]
    · rw [hD, map_sub, G₀ _ hi, hy, ite_eq_right hi, zero_sub, neg_neg]
  rintro ⟨y, rfl⟩
  refine ext (fun i _ => ?_) (fun i hi => ?_)
  · rw [Nσ, hD, map_zero]
    simp_rw [map_sub, Gσ, Nat.add_assoc]
    rw [sum_range_sub (fun j => L (o (i+j)) y), p i, Nat.add_zero, sub_self]
  · rw [hN, map_sum, map_zero]
    exact sum_eq_zero fun j _ => by rw [Function.iterate_succ_apply', G₀ _ hi]

open Scheme

section

variable {k : Type} [Field k] [IsAlgClosed k]
  {X Y : Scheme.{0}} (q : Y ⟶ Sp k) [LocallyOfFiniteType q] (y : Sp k ⟶ Y)

lemma center_eq (a : Sp k) : (GeomPt.of y).center = y a :=
  (GeomPt.of y).hom_apply a |>.symm

lemma center_closed (hy : y ≫ q = 𝟙 _) : IsClosed {(GeomPt.of y).center} := by
  rw [center_eq y (IsLocalRing.closedPoint k)]
  exact (pointEquivClosedPoint q ⟨y, hy⟩).2

lemma lifts (f : X ⟶ Y) [IsFinite f] (hy : y ≫ q = 𝟙 _) :
    Function.Injective (fun t : (GeomPt.of y).Lift f => t.up.center) ∧
      ∀ x : X, f x = (GeomPt.of y).center → ∃ t : (GeomPt.of y).Lift f, t.up.center = x := by
  constructor
  · have h (t : (GeomPt.of y).Lift f) : (show Sp k ⟶ X from t.hom) ≫ f ≫ q = 𝟙 _ := by
      rw [← Category.assoc, t.fac]; exact hy
    intro t u e
    exact OverPoint.Lift.ext (ext_of_apply_closedPoint_eq _ (h t) (h u)
      ((t.up.hom_apply _).trans (e.trans (u.up.hom_apply _).symm)))
  intro x hx
  have hc : IsClosed {x} := by
    apply isClosed_of_closure_subset
    intro x' hx'
    replace hx' := specializes_iff_mem_closure.mpr hx'
    have e' : f x' = (GeomPt.of y).center :=
      (hx'.map f.continuous).mem_closed (center_closed _ _ hy) hx
    exact (eq_of_specializes_lqf f hx' (hx.trans e'.symm)).symm
  have eq : pointOfClosedPoint (f ≫ q) x hc ≫ f = y :=
    ext_of_apply_closedPoint_eq q (by simp) hy (by erw [Hom.comp_apply,
      pointOfClosedPoint_apply, hx, center_eq y (IsLocalRing.closedPoint k)])
  exact ⟨⟨_, eq⟩, pointOfClosedPoint_apply (f ≫ q) _ _ _⟩

end

universe u

variable (R : Type u) [Ring R]
  {P Q : SchPair} (f : P.Hom Q) (c : P.Cut) (g : P.Hom P)
  (base : g.map ≫ f.map = f.map)

open EtSite (map pushEval)

abbrev B := (map f.map).pushCx (P.F R)
abbrev counit := (map f.map).counitCx (P.F R)
abbrev cutOp := P.cutMap (coeff R P.X) c

def iota : (Q.F R).Hom (B R f) :=
  (map f.map).adjoint ((cutOp R c).arrow.comp (f.arrow R)) (Geom.comp_id _)

lemma iota_counit :
    (counit R f).comp (iota R f c).arrow = (cutOp R c).arrow.comp (f.arrow R) :=
  Geom.counit_adjoint ..

include base in
def op : (B R f).Hom (B R f) :=
  (map f.map).adjoint ((cutOp R c).arrow.comp ((g.arrow R).comp (counit R f))) (by
    change ((map f.map).comp (map g.map)).comp (.id _) = _
    rw [Geom.comp_id, ← EtSite.map_comp, base])

lemma op_counit :
    (counit R f).comp (op R f c g base).arrow =
      (cutOp R c).arrow.comp ((g.arrow R).comp (counit R f)) :=
  Geom.counit_adjoint ..

lemma iota_eval {p : Q.X.GeomPt} (t : p.Lift f.map) :
    (pushEval (P.F R) t).comp ((iota R f c).app p) =
      ((cutOp R c).app t.up).comp ((f.arrow R).appAt t.push_up) :=
  (CxSh.Arrow.appAt_comp (iota R f c).arrow (counit R f) rfl t.push_up).symm.trans
    ((CxSh.Arrow.congr_appAt (iota_counit ..)).trans
     (CxSh.Arrow.appAt_comp _ _ t.push_up rfl))

lemma op_eval {p : Q.X.GeomPt} (t : p.Lift f.map) :
    (pushEval (P.F R) t).comp ((op R f c g base).app p) =
      ((cutOp R c).app t.up).comp
        (((g.arrow R).app t.up).comp (pushEval (P.F R) (t.post g.map base))) := by
  have hp : (counit R f).base ((g.arrow R).base t.up) = p :=
    (t.post g.map base).push_up
  have e := CxSh.Arrow.appAt_comp (counit R f) (g.arrow R) (r := t.up) hp rfl
  exact (CxSh.Arrow.appAt_comp (op R f c g base).arrow (counit R f) rfl t.push_up).symm.trans
    ((CxSh.Arrow.congr_appAt (op_counit ..)).trans
      ((CxSh.Arrow.appAt_comp ((g.arrow R).comp (counit R f)) (cutOp R c).arrow (r := t.up)
        hp rfl).trans
        (congrArg (Cx.Hom.comp _) e)))

abbrev incl (p : P.X.GeomPt) :
    (P.F R).stalk p ⟶ₖ Cx.single 0 R := (P.bangSub _).ι.app p

lemma incl_bij {p : P.X.GeomPt} (hp : p.center ∈ P.interior) (i) :
    Bijective ((incl R p).f i) :=
  ⟨(P.bangSub _).ι_injective p i, P.bang_ι_surjective _ hp i⟩

lemma incl_arrow {p : P.X.GeomPt} {q : Q.X.GeomPt} (e : (f.arrow R).base p = q) :
    (incl R p).comp ((f.arrow R).appAt e) = incl R q := by subst q; rfl

def L {p : Q.X.GeomPt} (t : p.Lift f.map) : (B R f).stalk p ⟶ₖ Cx.single 0 R :=
  (incl R t.up).comp (pushEval (P.F R) t)

open Classical in
lemma L_iota {p : Q.X.GeomPt} (t : p.Lift f.map) :
    (L R f t).comp ((iota R f c).app p) =
      if t.up.center ∈ c then incl R p else 0 := by
  rw [L, Cx.Hom.comp_assoc, iota_eval]
  unfold cutOp
  split
  · rename_i h
    rw [P.cutMap_pos _ h, Cx.Hom.id_comp, incl_arrow]
  · rename_i h
    rw [P.cutMap_neg _ h, Cx.Hom.zero_comp, Cx.Hom.comp_zero]

open Classical in
lemma L_op {p : Q.X.GeomPt} (t : p.Lift f.map) :
    (L R f t).comp ((op R f c g base).app p) =
      if t.up.center ∈ c then L R f (t.post g.map base) else 0 := by
  rw [L, Cx.Hom.comp_assoc, op_eval]
  unfold cutOp
  split
  · rename_i h
    erw [P.cutMap_pos _ h, Cx.Hom.id_comp, ← Cx.Hom.comp_assoc]
    rfl
  · rename_i h
    rw [P.cutMap_neg _ h, Cx.Hom.zero_comp, Cx.Hom.comp_zero]

section norm

variable {S : Site} {A : CxSh S}

def diff (u : A.Hom A) : A.Hom A := u - .id _

def norm (u : A.Hom A) : ℕ → A.Hom A
  | 0 => 0
  | n+1 => (norm u n).comp u + u

lemma norm_app (u : A.Hom A) (d : ℕ) (p : S.pt) (i : ℤ) (x) :
    ((norm u d).app p).f i x = ∑ j ∈ range d, ((u.app p).f i)^[j+1] x := by
  induction d generalizing x with
  | zero => rw [norm, sum_range_zero]; rfl
  | succ d ih =>
    rw [norm, sum_range_succ']
    change ((norm u d).app p).f i ((u.app p).f i x) + (u.app p).f i x = _
    rw [ih]
    rfl

lemma diff_rg (u : A.Hom A) (i : ℤ) (x) :
    (diff u).rg.H i x = u.rg.H i x - x := by
  have e : (diff u).rg = u.rg - (CxSh.Hom.id _).rg :=
    map_sub CxSh.Hom.rgAdd u _
  rw [e, Cx.Hom.sub_H, CxSh.Hom.rg_id, Cx.Hom.id_H]
  rfl

end norm

lemma trivial_exact {A : Type*} {B : Type*} {C : Type*} [Zero A] [Zero C]
    [Subsingleton B] [Subsingleton C] (s : A → B) (t : B → C) : Function.Exact s t :=
  fun _ => ⟨fun _ => ⟨0, Subsingleton.elim ..⟩, fun _ => Subsingleton.elim ..⟩

variable [IsFinite f.map]

lemma L_bij [EtIntegralBC.{u}] (p : Q.X.GeomPt) (hp : p.center ∈ Q.interior) (i : ℤ) :
    Bijective (fun x (t : p.Lift f.map) => (L R f t).f i x) := by
  have hf (t : p.Lift f.map) : t.up.center ∈ P.interior := fun h =>
    hp (t.apply_center_up ▸ f.boundary h)
  exact (Function.Bijective.piMap (fun t => incl_bij R (hf t) i)).comp
    (EtIntegralBC.finite f.map (P.F R) p i)

lemma B_subsingleton [EtIntegralBC.{u}]
    (strict : f.map ⁻¹' Q.boundary = P.boundary)
    (p : Q.X.GeomPt) (hp : p.center ∈ Q.boundary) (i : ℤ) :
    Subsingleton (((B R f).stalk p).E i) := by
  have hf (t : p.Lift f.map) : t.up.center ∈ P.boundary := by
    rw [← strict, Set.mem_preimage, t.apply_center_up]
    exact hp
  exact ⟨fun _ _ => (EtIntegralBC.finite _ _ _ _).1 (funext fun t =>
    (P.bang_void _ (hf t) i).elim ..)⟩

variable {k : Type} [Field k] [IsAlgClosed k]
    (q : Q.X ⟶ Sp k) [LocallyOfFiniteType q]

lemma orbit_lifts (y : Sp k ⟶ Q.X) (hy : y ≫ q = 𝟙 _) (d : ℕ) (hd : 0 < d)
    (x : P.X) (hp : Function.IsPeriodicPt g.map d x)
    (ho : Set.BijOn (fun i : ℕ => (⇑g.map)^[i] x) (Set.Iio d)
      {x | f.map x = (GeomPt.of y).center ∧ x ∈ c}) :
    let σ (t : (GeomPt.of y).Lift f.map) := t.post g.map base
    ∃ t, Function.IsPeriodicPt σ d t ∧
      Set.BijOn (fun i : ℕ => σ^[i] t) (Set.Iio d) {u | u.up.center ∈ c} := by
  intro σ
  obtain ⟨hinj, hsurj⟩ := lifts q y f.map hy
  obtain ⟨t, rfl⟩ := hsurj x (ho.1 (show 0 ∈ Set.Iio d from hd)).1
  have he (i : ℕ) : (σ^[i] t).up.center = (⇑g.map)^[i] t.up.center := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      rfl
  refine ⟨t, hinj ((he _).trans hp), ?_, ?_, ?_⟩
  · intro i hi
    exact Set.mem_ofPred.mpr ((he i).symm ▸ (ho.1 hi).2)
  · intro i hi j hj e
    exact ho.injOn hi hj (by dsimp only at e ⊢; rw [← he, ← he, e])
  · intro u hu
    obtain ⟨i, hi, e⟩ := ho.surjOn (show _ ∧ u.up.center ∈ c from ⟨u.apply_center_up, hu⟩)
    exact ⟨i, hi, hinj ((he _).trans e)⟩

attribute [local irreducible] Geom.pushCx CxSh.god CxSh.sectionCx iota op norm
attribute [local irreducible] CxSh.Hom.rg CxSh.Arrow.rg Cx.Hom.H

variable [EtIntegralBC.{u}]

lemma stalk_exact
    (d : ℕ) (hd : 0 < d) (strict : f.map ⁻¹' Q.boundary = P.boundary)
    (orb : ∀ y : Q.X, IsClosed {y} → y ∉ Q.boundary →
      ∃ x : P.X, Function.IsPeriodicPt g.map d x ∧
        Set.BijOn (fun i : ℕ => (⇑g.map)^[i] x) (Set.Iio d) {x | f.map x = y ∧ x ∈ c})
    (y : Sp k ⟶ Q.X) (hy : y ≫ q = 𝟙 _) (i : ℤ) :
    let p := GeomPt.of y
    let j := ((iota R f c).app p).f i
    let D := ((diff (op R f c g base)).app p).f i
    Injective j ∧ Function.Exact j D ∧
      Function.Exact D (((norm (op R f c g base) d).app p).f i) := by
  classical
  intro p j D
  by_cases hc : p.center ∈ Q.boundary
  · have := B_subsingleton R f strict p hc i
    exact ⟨fun _ _ _ => (Q.bang_void _ hc i).elim .., trivial_exact _ _, trivial_exact _ _⟩
  obtain ⟨x, hp, ho⟩ := orb _ (center_closed _ _ hy) hc
  obtain ⟨t,hp,ho⟩ := orbit_lifts f c g base q y hy d hd x hp ho
  refine cyclic_exact j (((op R f c g base).app p).f i) D _ hd _ _ t hp ho
    (fun _ => rfl) (norm_app _ _ _ _) _ (incl_bij R hc i)
    (fun u => (L R f u).f i) (L_bij R f p hc i) ?_ ?_ ?_ ?_
  · intro u hu z
    change u.up.center ∈ c at hu
    exact congrArg (fun a => a.f i z) ((L_iota R f c u).trans (ite_eq_left hu))
  · intro u hu z
    change u.up.center ∉ c at hu
    exact congrArg (fun a => a.f i z) ((L_iota R f c u).trans (ite_eq_right hu))
  · intro u hu z
    change u.up.center ∈ c at hu
    exact congrArg (fun a => a.f i z) ((L_op R f c g base u).trans (ite_eq_left hu))
  · intro u hu z
    change u.up.center ∉ c at hu
    exact congrArg (fun a => a.f i z) ((L_op R f c g base u).trans (ite_eq_right hu))

omit [IsFinite f.map] [EtIntegralBC.{u}] in
lemma iota_H (i) (x) :
    (counit R f).rg.H i ((iota R f c).rg.H i x) = P.cut R c i (f.pull R i x) := by
  rw [cut_apply, Hom.pull_apply, ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← Cx.Hom.comp_H, ← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow,
    ← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp, iota_counit]

omit [IsFinite f.map] [EtIntegralBC.{u}] in
lemma diff_H (i) (x) :
    (counit R f).rg.H i ((diff (op R f c g base)).rg.H i x) =
      P.cut R c i (g.pull R i ((counit R f).rg.H i x)) - (counit R f).rg.H i x := by
  rw [diff_rg, map_sub, cut_apply, Hom.pull_apply,
    ← AddMonoidHom.comp_apply ((g.arrow R).rg.H i),
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← Cx.Hom.comp_H, ← Cx.Hom.comp_H,
    ← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow,
    ← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp, op_counit]

end Et.SchPair.CyclicAux

namespace Et.SchPair

open CyclicAux

attribute [local irreducible] Geom.pushCx CxSh.god CxSh.sectionCx iota op
attribute [local irreducible] CxSh.Hom.rg CxSh.Arrow.rg Cx.Hom.H

universe u

/-- An exact cyclic orbit above each closed interior point gives H¹ descent on a cut.

No global group structure or étaleness assumptions are needed. The criterion
uses actual scheme endomorphisms on the pairs, and orbits on underlying
scheme points. -/
public theorem cyclic (R : Type u) [Ring R] [EtIntegralBC.{u}]
    {P Q : SchPair} {k : Type} [Field k] [IsAlgClosed k]
    (q : Q.X ⟶ Sp k) [LocallyOfFiniteType q]
    (f : P.Hom Q) [IsFinite f.map] (c : P.Cut) (g : P.Hom P)
    (base : g.map ≫ f.map = f.map)
    (d : ℕ) (hd : 0 < d) (strict : f.map ⁻¹' Q.boundary = P.boundary)
    (orb : ∀ y : Q.X, IsClosed {y} → y ∉ Q.boundary →
      ∃ x : P.X, Function.IsPeriodicPt g.map d x ∧
        Set.BijOn (fun i : ℕ => (⇑g.map)^[i] x) (Set.Iio d) {x | f.map x = y ∧ x ∈ c})
    (h0 : Subsingleton (P.H R 0)) :
    Function.Injective (P.cut R c 1 ∘ f.pull R 1) ∧
      ∀ x, P.cut R c 1 (g.pull R 1 x) = x ↔ ∃ y, P.cut R c 1 (f.pull R 1 y) = x := by
  have hb : (P.F R).IsGE 0 := (P.bangSub _).isGE_cx (coeff_isGE _ _)
  have hp : (B R f).IsGE 0 := hb.pushCx _
  have eqv : (counit R f).rg.Qiso := Geom.counit_rg_qiso_of_pushToR _ hb.boundedBelow
    (EtIntegralBC.pushToR f.map hb.boundedBelow)
  have hz : Subsingleton ((B R f).Rsections.H 0) := ⟨fun _ _ => (eqv 0).1 (h0.elim ..)⟩
  have H := stalk_exact R f c g base q d hd strict orb
  obtain ⟨hi, he⟩ := CxSh.exact_low (iota R f c) (diff (op R f c g base))
    (CyclicAux.norm (op R f c g base) d)
    (fun p i => EtSite.injective_of_kpt q _ i (fun y hy => (H y hy i).1) p)
    (fun p i => EtSite.exact_of_kpt q _ _ i (fun y hy => (H y hy i).2.1) p)
    (fun p i => EtSite.exact_of_kpt q _ _ i (fun y hy => (H y hy i).2.2) p)
    hp hp hz hz
  constructor
  · intro y z e
    exact hi ((eqv 1).1 (by rw [iota_H, iota_H]; exact e))
  intro x
  obtain ⟨v, rfl⟩ := (eqv 1).2 x
  rw [← sub_eq_zero, ← diff_H R f c g base,
    map_eq_zero_iff _ (eqv 1).1, he v]
  simp_rw [← iota_H, (eqv 1).1.eq_iff]
  rfl

end Et.SchPair


namespace EtSite

variable (X : Scheme.{0}) (p : ℕ) [Fact p.Prime]

/-- The canonical transformation between identity and absolute Frobenius on
the étale site. -/
@[expose] public def iterateFrobeniusTrans (h : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    (Geom.id (EtSite X)).Trans (map (X.iterateFrobenius p h n)) where
  app x := Site.Gen.ofField ((Sp x.Ω).iterateFrobenius p (x.hom.natCast_zero p h) n)
    (Scheme.iterateFrobenius_naturality p _ h n x.hom).symm
  good U := by
    change X.EtChart at U
    have w : CommSq (U.left.iterateFrobenius p (U.hom.natCast_zero p h) n)
        U.hom U.hom (X.iterateFrobenius p h n) :=
      ⟨(Scheme.iterateFrobenius_naturality ..).symm⟩
    apply Sheets.Good.map
    refine (OverSite.square_good w).congr fun x t => OverPoint.Lift.ext ?_
    erw [Site.Gen.ofField_on]
    exact Scheme.iterateFrobenius_naturality ..

public lemma iterateFrobeniusTrans_iso (h : (p : Γ(X, ⊤)) = 0) (n : ℕ) (x : X.GeomPt) :
    ((iterateFrobeniusTrans X p h n).app x).IsIso :=
  Site.Gen.ofField_isIso _ (Scheme.iterateFrobenius_naturality p _ h n x.hom).symm

end EtSite

namespace Et

attribute [local irreducible] CxSh.god CxSh.Arrow.rg Cx.Hom.H

variable (R : Type*) [Ring R] (X : Scheme.{0}) (p : ℕ) [Fact p.Prime]

public lemma pullH_iterateFrobenius (h : (p : Γ(X, ⊤)) = 0) (n : ℕ) (i : ℤ) :
    pullH R (X.iterateFrobenius p h n) i = LinearMap.id := by
  ext x
  rw [pullH_apply, Et.pull, ← CxSh.Arrow.along_rg_H _ (EtSite.iterateFrobeniusTrans X p h n),
    CxSh.Arrow.const_along]
  change (CxSh.Arrow.id _).rg.H i x = x
  rw [CxSh.Arrow.rg_id, Cx.Hom.id_H]
  rfl

public lemma pullH_frobenius (h : (p : Γ(X, ⊤)) = 0) (i : ℤ) :
    pullH R (X.frobenius p h) i = LinearMap.id :=
  pullH_iterateFrobenius R X p h 1 i

namespace SchPair

public abbrev iterFrobPair (P : SchPair) (p : ℕ) [Fact p.Prime]
    (h : (p : Γ(P.X, ⊤)) = 0) (n : ℕ) : P.Hom P :=
  ⟨P.X.iterateFrobenius p h n, fun _ hx => hx⟩

public theorem pull_iterFrobPair (P : SchPair) (h : (p : Γ(P.X, ⊤)) = 0) (n : ℕ) (i : ℤ) :
    (P.iterFrobPair p h n).pull R i = LinearMap.id := by
  let τ := EtSite.iterateFrobeniusTrans P.X p h n
  have e : ((P.iterFrobPair p h n).arrow R).along τ = .id _ := by
    refine CxSh.Arrow.ext rfl (fun x => heq_of_eq ?_)
    ext j z
    apply (P.bangSub _).ι_injective x j
    rw [CxSh.Arrow.along_app]
    have en := (τ.app x).actCx_nat (P.bangSub (coeff R P.X)).ι
    rw [Site.Gen.actCx_const] at en
    exact congrArg (fun a => a.f j z) en.symm
  ext x
  rw [Hom.pull_apply, ← CxSh.Arrow.along_rg_H _ τ, e, CxSh.Arrow.rg_id, Cx.Hom.id_H]
  rfl

public abbrev frobPair (P : SchPair) (p : ℕ) [Fact p.Prime]
    (h : (p : Γ(P.X, ⊤)) = 0) : P.Hom P :=
  ⟨P.X.frobenius p h, fun _ hx => hx⟩

public theorem pull_frobPair (P : SchPair) (h : (p : Γ(P.X, ⊤)) = 0) (i : ℤ) :
    (P.frobPair p h).pull R i = LinearMap.id :=
  pull_iterFrobPair R p P h 1 i

end SchPair
end Et

end OAI.NumberTheory.Transcendence
