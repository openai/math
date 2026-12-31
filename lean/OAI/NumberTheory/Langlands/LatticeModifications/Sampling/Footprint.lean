module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Play
public import OAI.NumberTheory.Langlands.AG.MorphismsClosed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Selection

/-! # The ideal footprint of a selected pixel -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Langlands
open Langlands.AG Space GD Wall _root_.CategoryTheory

lemma defines_range {k : Type} [CommRing k] {X Y : Space k} {I : QIdeal Y} {f : X ⟶ Y}
    (h : I.Defines f) {A} (y : Y A) (p : PrimeSpectrum A) :
    I.val y ≤ p.asIdeal ↔ point y p ∈ Set.range (ptMap f) := by
  constructor
  · intro he
    have e : I.val (Y.map (toResidue p) y) = ⊥ := by
      rw [I.naturality, ideal_map_bot_iff]
      rw [← primeMap_toResidue p ⊥] at he
      exact he
    obtain ⟨x,hx⟩ := (h.mem _).mpr e
    exact ⟨point x ⊥,by rw [ptMap_point,hx,point_map,primeMap_toResidue]⟩
  · rintro ⟨x,hx⟩
    let P : Y.Pt → Prop := Pt.lift (fun z p => I.val z ≤ p.asIdeal) (by
      intros; rw [I.naturality,Ideal.map_le_iff_le_comap]; rfl)
    change P (point y p)
    rw [← hx]; clear hx
    cases x with
    | point B z q =>
      rw [ptMap_point]
      change I.val (f.app z) ≤ _
      rw [(h.mem _).mp ⟨z,rfl⟩]
      exact bot_le


variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable {Y : Deck O σ} {s : Y.special.gd.Pixel} {I : QIdeal Y.space}
variable (h : I.Defines (s.inc ≫ Y.spIncl)) {A : CommAlgCat.{0} R.k}

include h

lemma footprint_range (y : Y.space A) (p : PrimeSpectrum A) :
    I.val y ≤ p.asIdeal ↔ point y p ∈ ptMap Y.spIncl '' s.set := by
  rw [defines_range h, ← s.range, ptMap_comp', Set.range_comp]

variable {F : FieldOver R.toGround} {Z : Set (Y.space F.ring)}

lemma clings_footprint (c : Y.Clings Z s) (y : Y.space A) {a} (ha : a ∈ I.val y) :
    ∃ b < 1, ∀ f : A ⟶ F.ring, Y.space.map f y ∈ Z →
      ‖(f a : unitBall F.K)‖ ≤ b :=
  c y a fun p e => (footprint_range h y p).mpr e ha

lemma trace_source {P : Y.Span} [IsReduced A] (w : P.space A)
    (e : I.val (P.tgt.app w) = ⊥) :
    ∃ x z : s.space A, ∃ a, s.gd.Edge a x z ∧
      P.src.app w = Y.spIncl.app x.val ∧ P.tgt.app w = Y.spIncl.app z.val := by
  obtain ⟨z,hz⟩ := (h.mem _).mpr e

  change Y.spIncl.app z.val = P.tgt.app w at hz
  have hzero : Y.t.app (P.src.app w) = (0 : R.Coord A) := by
    have ht : Y.t.app (P.tgt.app w) = Y.t.app (P.src.app w) :=
      congrArg (·.app w) P.time
    rw [← ht, ← hz]
    change O.t.app (Y.map.app _) = _
    rw [Y.cart.w_app]
    exact (Y.special.map.app z.val).property
  obtain ⟨x,hx,-⟩ := Y.cart.exists_app (P.src.app w) ⟨_,hzero⟩ rfl
  let u : pb P.src Y.spIncl A := ⟨(w,x),hx.symm⟩
  let a := P.arr.app u
  have g : Y.special.gd.Edge a x z.val := by
    refine ⟨congrArg (·.app u) P.arr_src, Y.spIncl_injective ?_⟩
    rw [hz]
    exact congrArg (·.app u) P.arr_tgt
  have hm (p) : point x p ∈ s.set := by
    have q := s.stable (point a p)
    rw [ptMap_point,ptMap_point,g.1,g.2] at q
    exact q.mpr ((mem_red_iff _).mp z.property p)
  let b : s.space A := ⟨x,(mem_red_iff _).mpr hm⟩
  exact ⟨b,z,⟨b,z,_,g⟩,⟨rfl,rfl⟩,hx.symm,hz.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
