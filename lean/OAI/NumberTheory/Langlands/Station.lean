module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Edifice.Fork
public import OAI.NumberTheory.Langlands.ED.Mix.MixKernel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dais
import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Coordinates for the two-pencil calculation

A station is a bundle rationally isomorphic to the carrier of a signal.
We spell out the elementary matrix calculus generically.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open ED Mix
open scoped Ac

namespace ED.Mix

variable {R : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith} {I : Type} [Fintype I] {B : R.Bundle}

def subProj (i : I) : Mor (copies I B).gen B.gen :=
  R.gen.map (bipro.proj _ i)

def subIncl (i : I) : Mor B.gen (copies I B).gen :=
  R.gen.map (bipro.incl (fun _ => B.inB) i)

lemma proj_sum (u : I → El B.gen) (i) :
    subProj i (∑ j, subIncl j (u j)) = u i := by
  rw [Mor.map_sum, Finset.sum_eq_single i]
  · erw [← Mor.seq_apply, subProj, subIncl, ← AF.map_seq, bipro.incl_proj,
      AF.map_aid, Mor.aid_apply]
  · intro j _ h
    erw [← Mor.seq_apply, subProj, subIncl, ← AF.map_seq, bipro.incl_proj_ne _ h,
      AF.map_zero, Mor.zero_apply]
  · simp

lemma proj_ext {x y : El (copies I B).gen} (h : ∀ i, subProj i x = subProj i y) :
    x = y := by
  apply (R.gen.biproIso (fun _ : I => B.inB)).hom_monic
  exact bipro.el_ext (fun i => by erw [AF.proj_biproIso_hom, AF.proj_biproIso_hom]; exact h i)

end ED.Mix

namespace ArithmeticIntersections.Arith.Signal

variable {R : Arith} {k : Type} [Field k] {s : k →+* R.k} {A : CommAlgCat.{0} k}

@[implicit_reducible] def elModule (x : Signal s A) : Module A (El x.carrier.gen) where
  smul a v := x.hom a v
  mul_smul a b v := congrArg (fun f => Mor.act f v) (x.hom_mul a b) |>.trans (Mor.seq_apply ..)
  one_smul v := congrArg (fun f => Mor.act f v) x.hom_one |>.trans (Mor.aid_apply ..)
  smul_zero _ := Mor.map_zero _
  smul_add _ := Mor.map_add _
  zero_smul v := congrArg (fun f => Mor.act f v) x.hom_zero |>.trans (Mor.zero_apply ..)
  add_smul a b v := congrArg (fun f => Mor.act f v) (x.hom_add a b) |>.trans (Mor.add_apply ..)

/-- A bundle with a rational trivialization. -/
structure Station (x : Signal s A) where
  B : R.Bundle
  e : IsoA B.gen x.carrier.gen
  rat : B.Rat x.carrier e.hom

namespace Station

variable {x : Signal s A} (S T : Station x) {I J : Type} [Fintype I] [Fintype J]

def leg (a : A) : Mor S.B.gen T.B.gen := S.e.hom ≫ₐ x.hom a ≫ₐ T.e.inv

abbrev chart : x.carrier.Chart := pin S.e S.rat

lemma reach (hx : x.Good) (a : A) :
    a ∈ hx.dais.reach S.chart T.chart ↔ S.B.Integral T.B (S.leg T a) :=
  hx.pin_dais ..

def coord (l : El (copies I S.B).gen) (i : I) : El x.carrier.gen :=
  S.e.hom (subProj i l)

lemma coord_zero (i : I) : S.coord 0 i = 0 := by simp [coord]

lemma coord_ext {l m : El (copies I S.B).gen} (h : ∀ i, S.coord l i = S.coord m i) : l = m :=
  proj_ext (fun _ => S.e.hom_monic (h _))

lemma coord_exists (u : I → El x.carrier.gen) : ∃ l, S.coord l = u :=
  ⟨∑ i, subIncl i (S.e.inv (u i)), funext fun i => by
    rw [coord, proj_sum, IsoA.inv_hom_apply]⟩

def col (a : I → A) : Mor x.carrier.gen (copies I S.B).gen :=
  ∑ i, (x.hom (a i) ≫ₐ S.e.inv) ≫ₐ subIncl i

lemma proj_col (a : I → A) (i : I) :
    S.col a ≫ₐ subProj i = x.hom (a i) ≫ₐ S.e.inv := by
  apply Mor.ext
  intro t
  simp only [Mor.seq_apply, col, Mor.sum_apply, proj_sum]

lemma coord_col (a : I → A) (t : El x.carrier.gen) (i : I) :
    S.coord (S.col a t) i = x.hom (a i) t := by
  rw [coord, ← Mor.seq_apply (S.col a), proj_col, Mor.seq_apply, IsoA.inv_hom_apply]

def mat (f : J → I → A) : Mor (copies I S.B).gen (copies J T.B).gen :=
  ∑ j, ∑ i, subProj i ≫ₐ S.leg T (f j i) ≫ₐ subIncl j

set_option backward.isDefEq.respectTransparency.types false in
lemma rel_mat (f : J → I → A) :
    relMatrix S.B T.B (fun j i => (S.leg T (f j i)).asRel) = (S.mat T f).asRel := by
  simp only [relMatrix, mat, RelA.sum_asRel, RelA.seq_asRel, subProj, subIncl]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma coord_mat (f : J → I → A) (l) (j : J) :
    T.coord (S.mat T f l) j = ∑ i, x.hom (f j i) (S.coord l i) := by
  simp only [coord, mat, Mor.sum_apply, Mor.seq_apply, ← Mor.map_sum, proj_sum]
  simp only [leg, Mor.seq_apply, Mor.map_sum, IsoA.inv_hom_apply]

end Station

end ArithmeticIntersections.Arith.Signal

namespace FundamentalCurve.Edifice

variable {A I : Type} [CommRing A] [Fintype I]
  {M : Type*} [AddCommGroup M] [Module A M]
  {v w u : Bool → A}

def spike (v : Bool → A) (f : I → Bool → A) (a : I) := ∑ i, v i * f a i

private lemma kill (hv : IsCoprime (v false) (v true)) (t : M)
    (ht : ∀ i, v i • t = 0) : t = 0 := by
  obtain ⟨a,b,e⟩ := hv
  rw [← one_smul A t, ← e, add_smul,mul_smul,mul_smul,ht,ht,smul_zero,smul_zero,add_zero]

set_option backward.isDefEq.respectTransparency.types false in
omit [Fintype I] in
lemma spike_inj (hv : IsCoprime (v false) (v true)) (hu : IsCoprime (u false) (u true))
    (f : I → Bool → A)
    (rows : ∀ i j, ∃ a, ∀ i', f a i' = if i = i' then u j else 0)
    (t s : M) (h : ∀ a, spike v f a • t = spike v f a • s) : t = s := by
  apply sub_eq_zero.mp
  refine kill hv _ (fun i => kill hu _ (fun j => ?_))
  obtain ⟨a,ha⟩ := rows i j
  have e : spike v f a = v i * u j := by simp [spike, ha]
  rw [← mul_smul, mul_comm, ← e, smul_sub,h,sub_self]

private lemma tilt_ker (hv : IsCoprime (v false) (v true)) (x : Bool → M) :
    ∑ i, tilt v i • x i = 0 ↔ ∃ t, ∀ i, x i = v i • t := by
  rw [Fintype.sum_bool, tilt, tilt, neg_smul, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · intro he
    obtain ⟨a,b,e⟩ := hv
    have swap (i j) : v i • x j = v j • x i := by
      cases i <;> cases j
      exacts [rfl, he, he.symm, rfl]
    refine ⟨a • x false + b • x true, fun i => ?_⟩
    rw [smul_add, smul_comm _ a, smul_comm (v i) b, swap i, swap i,
      ← mul_smul, ← mul_smul, ← add_smul, e, one_smul]
  · rintro ⟨_,h⟩
    rw [h,h, smul_comm]

lemma spike_range (hv : IsCoprime (v false) (v true)) (hw : IsCoprime (w false) (w true))
    (f : I → Bool → A) (g : Bool → I → A)
    (factor : ∀ j i, ∑ a, f a i * g j a = tilt v i * w j)
    (y : I → M) :
    ((∃ x : Bool → M, ∀ a, ∑ i, f a i • x i = y a) ∧
      (∀ j, ∑ a, g j a • y a = 0)) ↔
      ∃ t, ∀ a, spike v f a • t = y a := by
  have spike_eq (t : M) (a) :
      spike v f a • t = ∑ i, f a i • v i • t := by
    rw [spike, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm,mul_smul]
  have mul (x : Bool → M) (hx : ∀ a, ∑ i, f a i • x i = y a) (j) :
      ∑ a, g j a • y a = w j • ∑ i, tilt v i • x i := by
    simp only [← hx, Finset.smul_sum, ← mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_comm (w j), ← factor, Finset.sum_smul]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  constructor
  · rintro ⟨⟨x,hx⟩,hg⟩
    obtain ⟨t,ht⟩ := (tilt_ker hv x).mp (kill hw _ (fun j => by rw [← mul x hx, hg]))
    exact ⟨t,fun a => by simp only [spike_eq, ← hx, ht]⟩
  · rintro ⟨t,ht⟩
    simp only [spike_eq] at ht
    refine ⟨⟨fun i => v i • t, ht⟩, fun j => ?_⟩
    rw [mul (fun i => v i • t) ht, (tilt_ker hv _).mpr ⟨t, fun _ => rfl⟩, smul_zero]

end FundamentalCurve.Edifice

namespace ArithmeticIntersections.Arith.Signal.Station

open FundamentalCurve Edifice

variable {R : Arith} {k : Type} [Field k] {s : k →+* R.k} {A : CommAlgCat.{0} k}
  {x : Signal s A} (S T U : Station x) {I : Type} [Fintype I]
  {v w u : Bool → A}

lemma col_monic (hv : IsCoprime (v false) (v true)) (hu : IsCoprime (u false) (u true))
    (f : I → Bool → A)
    (rows : ∀ i j, ∃ a, ∀ i', f a i' = if i = i' then u j else 0) :
    (T.col (spike v f)).Monic := by
  let := x.elModule
  intro t s e
  apply spike_inj hv hu f rows
  intro a
  simpa only [coord_col] using! congrArg (T.coord · a) e

lemma inter (hv : IsCoprime (v false) (v true)) (hw : IsCoprime (w false) (w true))
    (f : I → Bool → A) (g : Bool → I → A)
    (factor : ∀ j i, ∑ a, f a i * g j a = tilt v i * w j) :
    (S.mat T f).range ⊓ (T.mat U g).ker = (T.col (spike v f)).range := by
  let := x.elModule
  ext y
  rw [Sb.mem_inf,Mor.mem_range,Mor.mem_ker,Mor.mem_range]
  constructor
  · rintro ⟨⟨l,hl⟩,hg⟩
    obtain ⟨t,ht⟩ := (spike_range hv hw f g factor (T.coord y)).mp
      ⟨⟨S.coord l, fun a => by rw [← hl, coord_mat]; rfl⟩, fun j => by
        simpa only [coord_mat,coord_zero] using! congrArg (U.coord · j) hg⟩
    exact ⟨t,T.coord_ext (fun i => by rw [coord_col]; exact ht i)⟩
  · rintro ⟨t,ht⟩
    obtain ⟨⟨z,hz⟩,hg⟩ := (spike_range hv hw f g factor (T.coord y)).mpr
      ⟨t,fun a => by rw [← ht, coord_col]; rfl⟩
    obtain ⟨l,rfl⟩ := S.coord_exists z
    exact ⟨⟨l,T.coord_ext (fun a => by rw [coord_mat]; exact hz a)⟩,
      U.coord_ext (fun j => by rw [coord_mat,coord_zero]; exact hg j)⟩

end ArithmeticIntersections.Arith.Signal.Station
