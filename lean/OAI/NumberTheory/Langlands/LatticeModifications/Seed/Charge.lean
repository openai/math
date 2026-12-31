module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Veil
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal

import OAI.NumberTheory.Langlands.CoreBasic

/-!
# Costing one entry

Convenience wrappers for composing payments with visibility needed
only for the targeted entry. `Charge` general, `Billed` for a reduced
generic cut with thickness cap.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open CategoryTheory.Langlands
open Rates Lab
open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [SemTensor C] {X Y : C}
  {I : Type*} [Fintype I]

structure Charge (H : ℝ) (x : I → Sb X) (p : ℝ) (i : I)
    (ℓ : I → ℝ) (u e : ℝ) : Prop where
  mass : 0 ≤ p
  noise : 0 ≤ e
  pays : ∃ l h, 0 ≤ l ∧ 0 ≤ h ∧ ℓ ≤ l ∧ h i ≤ u ∧ Pays H x p l h (p * e)

variable {H p u e : ℝ} {x : I → Sb X} {ℓ : I → ℝ} {i : I}

lemma charge {h : I → ℝ} (hp : 0 ≤ p) (he : 0 ≤ e) (hu : 0 ≤ u) (hu' : h i ≤ u)
    (pay : Pays H x p ℓ h (p * e)) : Charge H x p i ℓ u e := by
  refine ⟨hp,he,ℓ ⊔ 0,h ⊔ 0,le_sup_right,le_sup_right,le_sup_left,sup_le hu' hu,?_⟩
  intro B r r'
  have clamp (a : ℝ) (v : Sb (win H B)) : spend (a ⊔ 0) v = spend a v := by
    rcases le_total a 0 with g|g
    · rw [sup_eq_right.mpr g, spend_nonpos le_rfl, spend_nonpos g]
    · rw [sup_eq_left.mpr g]
  simpa only [Pi.sup_apply, Pi.zero_apply, clamp] using pay B r r'

variable [LocalCore C] {ℓ' : I → ℝ} {u' e' p' : ℝ}

lemma Charge.mono (hx : Charge H x p i ℓ u e)
    (hl : ℓ' ≤ ℓ ⊔ 0) (hu : u ≤ u') (he : e ≤ e') :
    Charge H x p i ℓ' u' e' := by
  obtain ⟨l,h,hl0,hh,hl',hh',pay⟩ := hx.pays
  exact ⟨hx.mass, hx.noise.trans he, l,h,hl0,hh,hl.trans (sup_le hl' hl0),
    hh'.trans hu, pay.mono hx.mass le_rfl le_rfl le_rfl
      (mul_le_mul_of_nonneg_left he hx.mass)⟩

lemma Coupon.stakes {G : Type*} [Fintype G] {q : Coupon G} {x : G × I → Sb X}
    {slip : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ slip) (he : 0 ≤ e)
    (h : ∀ i, Charge H x p i (fun j => q.fee i.1 j.1) (q.fee i.1 i.1 + slip) e) :
    q.Stakes H x p slip e := by
  refine ⟨hp,hs,he,fun i => ?_⟩
  obtain ⟨_,u,_,_,l,v,pay⟩ := (h i).pays
  exact ⟨u,v,pay.mono hp le_rfl l le_rfl le_rfl⟩

variable [GenericKit.{0}] [LengthComplete C] {A B : FB C}

structure Billed (H : ℝ) (y : I → Sb (gen C A)) (p : ℝ) (i : I) (ℓ : I → ℝ) (u e : ℝ) :
    Prop extends Charge H (fun j => genRed H (y j)) p i ℓ u e where
  cap j : thick (genRed H (y j)) ≤ p

variable {y : I → Sb (gen C A)}

lemma Billed.mono (hy : Billed H y p i ℓ u e)
    (hl : ℓ' ≤ ℓ ⊔ 0) (hu : u ≤ u') (he : e ≤ e') :
    Billed H y p i ℓ' u' e' :=
  ⟨hy.toCharge.mono hl hu he, hy.cap⟩

lemma billed (hH : 0 < H) (hy : Charge H (fun j => genRed H (y j)) p i ℓ u e)
    (cap : ∀ j, rk (y j) ≤ p) : Billed H y p i ℓ u e :=
  ⟨hy,fun j => (thick_red hH _).le.trans (cap j)⟩

variable [TailTensor C]

lemma Billed.iso (hy : Billed H y p i ℓ u e) (f : IsoA A B) :
    Billed H (fun j => ((gen C).iso f).sub (y j)) p i ℓ u e := by
  change Billed H (fun j => ((gen C).map f.hom).push (y j)) p i ℓ u e
  obtain ⟨l,h,h₁,h₂,h₃,h₄,pay⟩ := hy.pays
  refine ⟨⟨hy.mass,hy.noise,l,h,h₁,h₂,h₃,h₄,?_⟩,?_⟩ <;>
    simp only [genRed_push f.hom_isIso.strictMono]
  · exact pay.iso ((win H).iso f)
  · exact fun j => (thick_push_le ..).trans (hy.cap j)

variable [Subsingleton (Eval C)]

lemma Charge.tensor (hx : Charge H x p i ℓ u e) (hy : Billed H y p' i ℓ' u' e') :
    Charge H (fun j => (x j).tensor (genRed H (y j))) (p*p') i (ℓ+ℓ') (u+u') (e+e') := by
  obtain ⟨l,h,pl,ph,vl,vh,pay⟩ := hx.pays
  obtain ⟨l',h',pl',ph',vl',vh',pay'⟩ := hy.pays
  refine ⟨mul_nonneg hx.mass hy.mass, add_nonneg hx.noise hy.noise,
    l+l', h+h', add_nonneg pl pl', add_nonneg ph ph', add_le_add vl vl',
    add_le_add vh vh',?_⟩
  rw [show p * p' * (e+e') = p*e*p'+p*(p'*e') by ring]
  exact pay.tensor pay' pl ph pl' ph' hx.mass (mul_nonneg hx.mass hx.noise)
    (mul_nonneg hy.mass hy.noise) hy.cap

lemma Billed.tensor {x : I → Sb (gen C B)} (hx : Billed H x p i ℓ u e)
    (hy : Billed H y p' i ℓ' u' e') :
    Billed (A := B ⊗ₒ A) H (fun j => (x j).tensor (y j)) (p*p') i (ℓ+ℓ') (u+u') (e+e') := by
  constructor <;> simp only [genRed_tensor]
  · exact hx.toCharge.tensor hy
  · exact fun j => (thick_tensor ..).trans
      (mul_le_mul (hx.cap j) (hy.cap j) (thick_nonneg _) hx.mass)


lemma Billed.free (hH : 0 < H) (eq : ∀ j, rk (y j) = p) :
    Billed H y p i 0 0 0 := by
  have hp : 0 ≤ p := (rk_nonneg _).trans (eq i).le
  refine billed hH (charge (h := 0) hp le_rfl le_rfl le_rfl ?_) (fun j => (eq j).le)
  rw [mul_zero]
  exact pays_red y (fun j => (eq j).ge) H

variable {K : LabelKit} (R : KitRep K (FB C)) {L M : Lab K}

lemma Billed.mul
    {x : I → Sb (gen C (R.wire L))} {y : I → Sb (gen C (R.wire M))}
    (hx : Billed H x p i ℓ u e) (hy : Billed H y p' i ℓ' u' e') :
    Billed (A := R.wire (L.prod M)) H (fun j => R.fiber.sub.mul (x j) (y j))
      (p*p') i (ℓ+ℓ') (u+u') (e+e') := by
  simp only [R.fiber.sub_mul, R.fiber_tensIso]
  exact (hx.tensor hy).iso (R.tensIso ..)

omit [Subsingleton (Eval C)] in
lemma Billed.act {x : I → Sb (gen C (R.wire L))} (hx : Billed H x p i ℓ u e) (g : Gate L M) :
    Billed (A := R.wire M) H (fun j => R.fiber.sub.act g (x j)) p i ℓ u e :=
  hx.iso (R.gate g)


lemma billed_weave {ι : Type*} [Fintype ι] {labs : ι → Lab K}
    (hR : len (FG C) (R.fiber.wire K.unit) = 1) (r : Parts L labs)
    (x : ∀ k, I → Sb (gen C (R.wire (labs k))))
    (p : ι → ℝ) (ℓ : ι → I → ℝ) (u e : ι → ℝ)
    (hH : 0 < H) (hx : ∀ k, Billed H (x k) (p k) i (ℓ k) (u k) (e k)) :
    Billed (A := R.wire L) H (fun j => R.fiber.sub.weave r (fun k => x k j))
      (∏ k, p k) i (∑ k, ℓ k) (∑ k, u k) (∑ k, e k) := by
  suffices h : ∀ {s M f} (w : Weaver.Plan labs s M f),
      Billed (A := R.wire M) H (fun j => R.fiber.sub.run (fun k => x k j) w)
        (∏ k ∈ s, p k) i (∑ k ∈ s, ℓ k) (∑ k ∈ s, u k) (∑ k ∈ s, e k) from
    h (Weaver.plan r)
  intros s M f w
  induction w with
  | nil =>
    simp only [Weaver.run, R.fiber.sub_unit, Finset.prod_empty, Finset.sum_empty]
    exact .free hH (fun _ => (Sb.rk_top _).trans hR)
  | cons k _ _ ih =>
    simp only [Weaver.run, Finset.prod_cons, Finset.sum_cons]
    exact (hx k).mul R ih
  | via g _ ih =>
    simp only [Weaver.run]
    exact ih.act R g

lemma billed_one {ι : Type*} [Fintype ι] {labs : ι → Lab K}
    (hR : len (FG C) (R.fiber.wire K.unit) = 1) (r : Parts L labs)
    (x : ∀ k, I → Sb (gen C (R.wire (labs k))))
    (p : ι → ℝ) (a : ι)
    (hH : 0 < H) (hx : Billed H (x a) (p a) i ℓ u e)
    (eq : ∀ k, k ≠ a → ∀ j, rk (x k j) = p k) :
    Billed (A := R.wire L) H (fun j => R.fiber.sub.weave r (fun k => x k j))
      (∏ k, p k) i ℓ u e := by
  classical
  have h (k : ι) : Billed H (x k) (p k) i
      (if k = a then ℓ else 0) (if k = a then u else 0) (if k = a then e else 0) := by
    split
    · subst k; exact hx
    · exact .free hH (eq k ‹_›)
  simpa using billed_weave R hR r x p
    (fun k => if k = a then ℓ else 0) (fun k => if k = a then u else 0)
    (fun k => if k = a then e else 0) hH h

end OAI.NumberTheory.Langlands.LatticeModifications.Seed
