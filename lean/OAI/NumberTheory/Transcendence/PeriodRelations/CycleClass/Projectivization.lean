module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ChernCharacter
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Total

/-!
# Projective bundle package

Projectivizations and a generation theorem via Grassmannians (interfaces);
total and even versions of the projective bundle formula; statement of the
trace interpretation of power sums.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

section Geometry

variable {X Y T P : Scheme.{0}} {E : SheafM X}

/-- A map to a line bundle along a morphism, generating after pullback of scalars.
Here we use the concrete formulation of a line quotient, sending raw sections
to raw sections. Spanning is tested by hitting a local frame (from one stalk element). -/
structure LineQuotient (E : SheafM X) (f : T ⟶ X) (L : T.Line) where
  u : ModSh.Map f.map𝒪 E L.toMod
  gen (x : T) : ∃ m : E (f x), IsUnit (show T.Os x from u x m)

abbrev LineQuotient.eval {f : T ⟶ X} {L : T.Line} (q : LineQuotient E f L)
    (s : E.Raw) : T.Raw :=
  q.u.rawMap s

/-- Factorization of a line quotient as the pullback of another. -/
def LineQuotient.Factors {π : P ⟶ X} {L : P.Line} (q : LineQuotient E π L)
    {f : T ⟶ X} {M : T.Line} (r : LineQuotient E f M) (t : T ⟶ P) : Prop :=
  t ≫ π = f ∧ ∃ a : T.Rawˣ,
    T.principalLine a * t.lineMap L = M ∧
    ∀ s : E.Raw, a.val * t.rawMap (q.eval s) = r.eval s

/-- Universal projective bundle with O(1), quotient convention. -/
def Projectivizes (E : SheafM X) (π : P ⟶ X) (L : P.Line) : Prop :=
  ∃ q : LineQuotient E π L, ∀ (T : Scheme.{0}) (f : T ⟶ X)
    (M : T.Line) (r : LineQuotient E f M), ∃! t, q.Factors r t

/-- Conditions we use on a projectivization (including chart package, and
global projectivity in the strong sense—in our applications the base has
an ample line bundle). -/
structure SmoothProjectiveBundle (E : SheafM X) (n : ℕ) (π : P ⟶ X) (L : P.Line) : Prop where
  univ : Projectivizes E π L
  family : FamilySpace π n L
  smooth : Smooth π
  proj : IsProjective π

end Geometry

class ProjectiveBundles : Prop where
  exists_pb {k : Type} [CommRing k] (X : SchFT k) (hx : IsQuasiProjective X.π)
      (E : SheafM X.X) {n : ℕ} (he : E.VBOfRank n) :
    ∃ (P : SchFT k) (π : P ⟶ X) (L : P.X.Line), SmoothProjectiveBundle E n π.hom L
  kernel {X P : Scheme.{0}} {E : SheafM X} {π : P ⟶ X} {L : P.Line} {n : ℕ}
      (h : Projectivizes E π L) (he : E.VBOfRank (n+1)) :
    ∃ (F : SheafM P) (_ : F.VBOfRank n) (i : F.Hom (π.map𝒪.pullMod E))
      (p : (π.map𝒪.pullMod E).Hom L.toMod), SES i p

lemma SmoothProjectiveBundle.split [ProjectiveBundles] {X P : Scheme.{0}} {E : SheafM X} {π : P ⟶ X} {L : P.Line}
    {n : ℕ} (h : SmoothProjectiveBundle E (n+1) π L) (he : E.VBOfRank (n+1)) :
    ∃ (F : SheafM P) (hf : F.VBOfRank n),
      K0.pull π (K0.mk he.vb) = K0.mk hf.vb + K0.line L := by
  obtain ⟨F,hf,i,p,seq⟩ := ProjectiveBundles.kernel h.univ he
  refine ⟨F,hf,?_⟩
  rw [K0.pull_mk]
  exact K0.relation seq hf.vb _ L.vb

class GrassmannLift : Prop where
  lift {k : Type} [CommRing k] (X : SchFT k) (hx : IsQuasiProjective X.π) (x : K0 X.X) :
    ∃ (G : SchFT ℤ), Smooth G.π ∧ IsProjective G.π ∧
      ∃ (f : X.X ⟶ G.X) (y : K0 G.X), K0.pull f y = x

/-! ## Total BundleFormula -/

namespace Coh

universe u
variable {k R : Type} [CommRing k] [CommRing R] (H : Coh.{u} k R)
variable {X P : SchFT k}

section

variable (π : P ⟶ X) (n : ℕ) (h : H.g P 2)

def pbfTotal : (Fin n → H.Total X) →ₗ[R] H.Total P where
  toFun a := ∑ j, (H.incl P 2 h)^j.val * H.pullTotal π (a j)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

lemma pbfTotal_apply (a) :
    H.pbfTotal π n h a = ∑ j : Fin n, (H.incl P 2 h)^j.val * H.pullTotal π (a j) := rfl

lemma pbfTotal_incl (i : ℤ) (a : ∀ j : Fin n, H.g X (i - 2*j.val)) :
    H.pbfTotal π n h (fun j => H.incl X _ (a j)) =
      H.incl P i (H.pbfMap π n h i a) := by
  rw [pbfTotal_apply, pbfMap_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pullTotal_incl, incl_cup, incl_pow]

lemma proj_pbfTotal (a) (i : ℤ) :
    H.proj P i (H.pbfTotal π n h a) =
      H.pbfMap π n h i (fun j => H.proj X _ (a j)) := by
  rw [pbfTotal_apply, pbfMap_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← H.incl_pow P _ _ (show (j.val : ℤ)*2 = 2*j.val by omega),
    H.proj_incl_mul P (show 2*(j.val : ℤ) + (i - 2*j.val) = i by omega), proj_pullTotal]

def pbfEv : (Fin n → H.Ev X) →ₗ[R] H.Ev P where
  toFun a := ∑ j, (H.inclEv P 1 h)^j.val * H.pullEv π (a j)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

lemma pbfEv_apply (a) :
    H.pbfEv π n h a = ∑ j : Fin n, (H.inclEv P 1 h)^j.val * H.pullEv π (a j) := rfl

lemma ofEv_pbfEv (a) :
    H.ofEv P (H.pbfEv π n h a) =
      H.pbfTotal π n h (fun j => H.ofEv X (a j)) := by
  rw [pbfEv_apply, pbfTotal_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, ofEv_pullEv]
  rfl

end

namespace BundleFormula

variable {H} {c : H.C1} {good : SchFT k → Prop}
    (hb : H.BundleFormula c good) (hx : good X) (hp : good P)
    (π : P ⟶ X) {n : ℕ} {L : P.X.Line} (h : FamilySpace π.hom n L)

include hb hx hp h

lemma pbfTotal_reflects (a : Fin n → H.Total X) (j : Fin n) (i : ℤ)
    (hi : H.proj P (i + 2*j.val) (H.pbfTotal π n (c P L) a) = 0) :
    H.proj X i (a j) = 0 := by
  rw [proj_pbfTotal, ← map_zero (H.pbfMap π n (c P L) _)] at hi
  have e := congrFun ((hb.pbf hx hp π h _).injective hi) j
  rw [← add_sub_cancel_right i (2*(j.val : ℤ))]
  exact e

lemma pbfTotal_bijective :
    Function.Bijective (H.pbfTotal π n (c P L)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    funext j
    apply Total.ext
    intro i
    rw [Pi.zero_apply, map_zero]
    exact hb.pbfTotal_reflects hx hp π h a j i (by rw [ha, map_zero])
  · intro y
    induction y using Total.induction with
    | zero => exact ⟨_,map_zero _⟩
    | add y z hy hz =>
      obtain ⟨a,rfl⟩ := hy
      obtain ⟨b,rfl⟩ := hz
      exact ⟨_,map_add _ a b⟩
    | incl i y =>
      obtain ⟨a,rfl⟩ := (hb.pbf hx hp π h i).surjective y
      exact ⟨_, H.pbfTotal_incl ..⟩

lemma pbfEv_bijective :
    Function.Bijective (H.pbfEv π n (c P L)) := by
  constructor
  · intro a b e
    apply_fun (H.ofEv P) at e
    rw [ofEv_pbfEv, ofEv_pbfEv] at e
    funext j
    exact H.ofEv_injective X (congrFun ((hb.pbfTotal_bijective hx hp π h).injective e) j)
  · intro y
    obtain ⟨a,ha⟩ := (hb.pbfTotal_bijective hx hp π h).surjective (H.ofEv P y)
    have hxj (j : Fin n) : H.supportedIn X Even (a j) := by
      intro i hi
      apply hb.pbfTotal_reflects hx hp π h
      rw [ha]
      apply H.ofEv_supported
      rintro ⟨v,hv⟩
      exact hi ⟨v - j.val, by omega⟩
    refine ⟨fun j => ⟨a j, hxj j⟩, H.ofEv_injective P ?_⟩
    erw [ofEv_pbfEv]
    exact ha

end BundleFormula
end Coh

universe u

class TraceThm : Prop where
  trace {k R : Type} [CommRing k] [CommRing R] {H : Coh.{u} k R} {c : H.C1}
    {good : SchFT k → Prop} (hb : H.Splitting c good)
    {X P : SchFT k} (hx : good X)
    {E : SheafM X.X} {n : ℕ} (he : E.VBOfRank n)
    (π : P ⟶ X) {L : P.X.Line} (h : SmoothProjectiveBundle E n π.hom L)
    (i : ℕ) (a : Fin n → Fin n → H.Total X)
    (ha : ∀ j : Fin n, H.pbfTotal π n (c P L) (a j) = (H.incl P 2 (c P L))^(i+j.val)) :
    H.incl X (2*i) (H.psum c X i (K0.mk he.vb)) = ∑ j, a j j

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
