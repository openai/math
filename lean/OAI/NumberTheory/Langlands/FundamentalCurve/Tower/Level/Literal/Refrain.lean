module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Pivots
import OAI.NumberTheory.Langlands.ED.Framed.Ratio

/-!
# Normalized systems
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal

open Analysis.Langlands

@[expose] public section

open ED Division

variable {d : Type} {C : Type} [CommRing C]

variable [Division] [Fintype d]
variable {k : Type} [Field k] [Algebra K0 k] [Algebra k C]
variable {p : Framed k d C} {r : Framed.Route d C} {D : Dial} {z : C}

open Trop System

def beat (p : Framed k d C) (r : Framed.Route d C) (x : d → GaussRat) : System k C :=
  single k (r 0 x)⁻¹ * p.system 0 x

lemma Dial.rel.beat_eq [Laws] (h : D.rel p z r) (W x) :
    beat p r x = single k (r W x)⁻¹ * p.system W x := by
  obtain ⟨u,s,t⟩ := p.ratio W 0 x
  have eq₁ : r W x = u * r 0 x := by
    apply Units.ext
    rw [Units.val_mul, h, h, s, t]; ring
  have eq₂ : p.system W x = single k u * p.system 0 x := by
    apply System.sub_injective
    rw [System.sub_mul, sub_single, p.sub_system, p.sub_system, s, t,
      Submodule.span_mul_span]
    simp [Set.image_insert_eq]
  rw [beat, eq₁, eq₂, ← mul_assoc, ← single_mul, mul_inv_rev, inv_mul_cancel_right]

/-- Positive part of the tropical expression, or the underlying system. -/
def refrain (p : Framed k d C) (r : Framed.Route d C)
    (l : List (d → ℚ)) : System k C :=
  (l.map (beat p r ∘ rationalRow)).prod

lemma refrain_repeatList (p : Framed k d C) (r : Framed.Route d C) (l m) :
    refrain p r (repeatList l m) = refrain p r l ^ m := by
  simp only [refrain, map_repeatList, prod_repeatList]

lemma Dial.rel.refrain_eq [Laws] (h : D.rel p z r) (l W) :
    refrain p r l = single k (Framed.walk r W (l.map rationalRow))⁻¹ *
      p.pathSystem W (l.map rationalRow) := by
  unfold refrain
  induction l generalizing W with
  | nil => simp [Framed.walk]
  | cons x l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, Function.comp_apply,
      h.beat_eq W, ih (W+twice (rationalRow x)),
      Framed.walk, mul_inv_rev, single_mul, p.pathSystem_cons, mul_mul_mul_comm]

variable {S : Type} [CommRing S] [Algebra k S] (f : C →ₐ[k] S)

omit [Division] [Algebra K0 k] in
lemma single_map (u : Cˣ) : single k (Units.map f.toMonoidHom u) = (single k u).map f := by
  apply System.sub_injective
  rw [System.sub_map, sub_single, sub_single, Submodule.map_span, Set.image_singleton]
  rfl

lemma beat_map (p : Framed k d C) (r : Framed.Route d C) (x) :
    beat (p.map f) (mapRoute f r) x = (beat p r x).map f := by
  rw [beat, beat, p.system_map, System.map_mul, ← single_map, map_inv]; rfl

lemma refrain_map (p : Framed k d C) (r : Framed.Route d C) (l) :
    refrain (p.map f) (mapRoute f r) l = (refrain p r l).map f := by
  unfold refrain
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.prod_cons, Function.comp_apply, beat_map,
      System.map_mul, ih]

def Script.song (g : Script (d → ℚ)) (p : Framed k d C) (r : Framed.Route d C) : Trop k C :=
  (refrain p r g.plus).term - (refrain p r g.minus).term

lemma Script.song_map (g : Script (d → ℚ)) (p : Framed k d C) (r : Framed.Route d C) :
    g.song (p.map f) (mapRoute f r) = Trop.map f (g.song p r) := by
  simp only [song, refrain_map, term_map, map_sub]

lemma Script.song_repeats (g : Script (d → ℚ)) (p : Framed k d C) (r : Framed.Route d C) (m) :
    (g.repeats m).song p r = m • g.song p r := by
  simp only [song, repeats, refrain_repeatList, term_pow, smul_sub]

open Forms

variable [Points k] [Points.FramesAPI k]
variable {E : Type} [AddCommGroup E] [Module ℚ E]

lemma Script.lift_song (g : Script (d → ℚ)) (p : Framed k d C) (r : Framed.Route d C)
    (b : E →ₗ[ℚ] Phi (.of k C)) (v : (d → ℚ) → E)
    (hv : ∀ x, b (v x) = p.phi (rationalRow x)) :
    Phi.LiftOf b (g.total (fun x => (2:ℚ) • Square.sq ℚ (v x))) (g.song p r) := by
  suffices ∀ l : List (d → ℚ),
      Phi.LiftOf b (l.map (fun x => (2:ℚ) • Square.sq ℚ (v x))).sum
        (refrain p r l).term from
    (this _).sub (this _)
  intro l
  unfold refrain
  induction l with
  | nil => simpa using (Phi.LiftOf.zero (f := b))
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, term_mul]
    refine Phi.LiftOf.add ?_ ih
    rw [Function.comp_apply, beat, term_mul, term_single, ← zero_add (_ • _)]
    refine Phi.LiftOf.add (.principal (prin_mem_principals k _)) ?_
    have h : Phi.LiftOf b (Square.sq ℚ (v x))
        ((2:ℚ)⁻¹ • (p.system 0 (rationalRow x)).term) :=
      .sq (by rw [hv]; exact p.lift_system ..)
    simpa only [smul_inv_smul₀ (two_ne_zero (α := ℚ))] using h.smul 2

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
