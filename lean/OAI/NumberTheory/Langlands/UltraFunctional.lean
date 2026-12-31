module

public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.IsCharge
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Charges on bounded ultraproducts

Applications include polynomial measurements. Given `K` with a matching
series `s`, if a sequence of charges is eventually bounded by delayed
mass, it passes to a limiting charge on `K.cat`, bounded by the mass
of `K.price`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits

namespace Fractions

variable {A B : TriCat.{0}} {F : A ⥤ B} {neg : A → Prop} (q : Fractions neg F)
include q

lemma triangleLift (e : TriCat.Exact F) {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (t : B.tri f g) :
    ∃ (x y z : A) (a : x ⟶ y) (b : y ⟶ z)
      (i : F.obj x ≅ X) (j : F.obj y ≅ Y) (k : F.obj z ≅ Z),
      A.tri a b ∧ F.map a ≫ j.hom = i.hom ≫ f ∧ F.map b ≫ k.hom = j.hom ≫ g := by
  obtain ⟨u,⟨i⟩⟩ := q.essSurj.mem_essImage X
  obtain ⟨y,⟨j⟩⟩ := q.essSurj.mem_essImage Y
  obtain ⟨x,s,a,hs,ha⟩ := q.roof (i.hom ≫ f ≫ j.inv)
  obtain ⟨z,b,r⟩ := A.cone a
  let h := asIso (F.map s) ≪≫ i
  have w : F.map a ≫ j.hom = h.hom ≫ f := by simp [← ha,h]
  have t' : B.tri (F.map a) (j.hom ≫ g) :=
    t.of_iso h.symm j.symm (.refl Z)
      (by rw [← cancel_mono j.hom, Category.assoc, Category.assoc, w]; simp) (by simp)
  obtain ⟨k,hk⟩ := (e r).cone_iso t'
  exact ⟨_,_,_,_,_,h,j,k,r,w,hk⟩

lemma charge_eq (e : TriCat.Exact F) {G : Type*} [AddCommGroup G] {W : A → G}
    (w : IsCharge W) (z : ∀ X, neg X → W X = 0)
    {x y} (i : F.obj x ≅ F.obj y) : W x = W y := by
  have step {u v} (s : u ⟶ v) (hs : IsIso (F.map s)) : W v = W u := by
    obtain ⟨_,_,t⟩ := A.cone s
    rw [w t.ext, z _ (q.isZero_iff.mp ((e t).iso₁_iff.mp hs)), add_zero]
  obtain ⟨_,s,g,hs,h⟩ := q.roof i.hom
  exact (step s hs).trans (step g (by rw [← h]; infer_instance)).symm

end Fractions

namespace BUP

open Filter Topology DG

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)] (K : BUP U C)

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- Lifting a function on raw objects, via representatives. -/
def value (f : K.pre.Obj → G) (X : K.cat.Obj) : G :=
  Classical.epsilon fun w => ∃ x, Nonempty (K.ob x ≅ X) ∧ w = f x

/-- The ultralimit on representatives, when well-defined. -/
def functional (W : ∀ i, (C i).triCat → G) : K.cat.triCat → G :=
  K.value fun x => limUnder U.f fun i => W i (x.1 i)

structure Descends (W : ∀ i, (C i).triCat → G) : Prop where
  isCharge : IsCharge (K.functional W)
  tendsto (x : K.pre.Obj) :
    Tendsto (fun i => W i (x.1 i)) U.f (𝓝 (K.functional W (K.ob x)))

variable {K}

lemma descends [Stable K.pre] (q : Fractions K.kernel K.q.h)
    [ContinuousAdd G] [T2Space G] {W : ∀ i, (C i).triCat → G}
    (w : ∀ᶠ i in U.f, IsCharge (W i))
    (c : ∀ x : K.pre.Obj, ∃ z, Tendsto (fun i => W i (x.1 i)) U.f (𝓝 z))
    (n : ∀ x : K.pre.Obj, K.kernel x → Tendsto (fun i => W i (x.1 i)) U.f (𝓝 0)) :
    K.Descends W := by
  let f : K.pre.triCat → G := fun x => limUnder U.f fun i => W i (x.1 i)
  have t (x) : Tendsto (fun i => W i (x.1 i)) U.f (𝓝 (f x)) :=
    tendsto_nhds_limUnder (c x)
  have wf : IsCharge f := by
    intro x y z e
    refine tendsto_nhds_unique (t y) (((t x).add (t z)).congr' ?_)
    filter_upwards [w] with i wi
    exact (wi (e.map (K.eval i).exact)).symm
  have neg (x) (h : K.kernel x) : f x = 0 :=
    tendsto_nhds_unique (t x) (n x h)
  have through {x X} (i : K.ob x ≅ X) : K.functional W X = f x := by
    obtain ⟨y,⟨j⟩,e⟩ : ∃ y, Nonempty (K.ob y ≅ X) ∧ K.functional W X = f y :=
      Classical.epsilon_spec (p := fun a => ∃ y, Nonempty (K.ob y ≅ X) ∧ a = f y)
        ⟨_,_,⟨i⟩,rfl⟩
    exact e.trans (q.charge_eq K.q.exact wf neg (j ≪≫ i.symm))
  constructor
  · rintro X Y Z ⟨_,_,e⟩
    obtain ⟨_,_,_,_,_,i,j,k,r,_,_⟩ := q.triangleLift K.q.exact e
    rw [through i, through j, through k]
    exact wf r.ext
  · intro x
    rw [through (x := x) (Iso.refl _)]
    exact t x

lemma Descends.tendsto_of_iso {W : ∀ i, (C i).triCat → G}
    (d : K.Descends W) {x X} (e : K.ob x ≅ X) :
    Tendsto (fun i => W i (x.1 i)) U.f (𝓝 (K.functional W X)) :=
  d.isCharge.iso e ▸ d.tendsto x

variable {E : Type*} [NormedAddCommGroup E] {W : ∀ i, (C i).triCat → E}
    {s : Series U C} {k : ℝ}

lemma Matches.descends_of_fractions [Stable K.pre] (m : K.Matches s)
    (q : Fractions K.kernel K.q.h) [ProperSpace E]
    (w : ∀ᶠ i in U.f, IsCharge (W i))
    (b : ∀ᶠ i in U.f, ∀ x, ‖W i x‖ ≤ k * (s.d i).mass x) :
    K.Descends W := by
  refine descends q w ?_ ?_
  · intro x
    let d := k * s.mass x.1 + 1
    have t := (m.bulk.mp x.2).tendsto_mass.const_mul k
    refine ⟨_, DSeries.tendsto_compact (isCompact_closedBall (0:E) d) ?_⟩
    filter_upwards [b, t.eventually_le_const (lt_add_one _)] with i bi h
    simpa using (bi (x.1 i)).trans h
  · intro x hx
    have t := (m.neg x.2).mp hx
    rw [DSeries.Neg] at t
    replace t := t.const_mul k
    rw [mul_zero] at t
    exact squeeze_zero_norm' (b.mono fun i bi => bi (x.1 i)) t

variable [Law] [U.CI]

lemma Matches.descends (m : K.Matches s) [ProperSpace E]
    (w : ∀ᶠ i in U.f, IsCharge (W i))
    (b : ∀ᶠ i in U.f, ∀ x, ‖W i x‖ ≤ k * (s.d i).mass x) :
    K.Descends W :=
  letI := m.valid.pre_stable
  m.descends_of_fractions m.valid.verdier.toFractions w b

lemma Descends.bound (d : K.Descends W) (m : K.Matches s)
    (b : ∀ᶠ i in U.f, ∀ x, ‖W i x‖ ≤ k * (s.d i).mass x) (X : K.cat.triCat) :
    ‖K.functional W X‖ ≤ k * (K.price s m.priced).mass X := by
  obtain ⟨x,⟨e⟩⟩ := m.valid.exists_rep X
  rw [← (K.price s m.priced).mass_iso e, m.mass]
  exact le_of_tendsto_of_tendsto (d.tendsto_of_iso e).norm
    ((m.bulk.mp x.2).tendsto_mass.const_mul k) (b.mono fun i bi => bi (x.1 i))

end BUP
end OAI.NumberTheory.Langlands
