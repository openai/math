module

public import OAI.NumberTheory.Transcendence.Deep.Tray.U
public import OAI.NumberTheory.Transcendence.Deep.Tray.Trunc

/-!
# Charts in the tray category

Given an input `f : B.res.Hom P` for U. Consider trays `T` over this input
(`d : UBase f T`); fix filtration length L and a universe.

Say `d` is a **chart** if projective against families of morphisms
surjecting onto the product at the level of PD ideals. This includes
the empty family: `d` is weakly initial.

In particular it suffices that it represents choice of lifts of a
specified family of coordinates from P (`d.FreeOn`). This applies to
the universal tray. See also `chart_of_coord` for the main criterion
for de Rham examples.

T itself need not have the test universe or filtration length L.
For example we can start with an L-independent tray such as de Rham,
then truncate at L, getting another chart.
-/

public section

namespace OAI.NumberTheory.Transcendence.Tray

open Function

universe u

variable {B T A : Tray} {S : Tray.{u}} {P : PLRing}
    {f : B.res.Hom P} {L L' : ℕ∞}

namespace UBase
variable {d : UBase f T}

/-- Projective against families jointly surjective on PD ideals
(indexing families in `Type`). -/
@[expose] def Chart (d : UBase f T) (L : ℕ∞) : Prop :=
  ∀ ⦃S : Tray.{u}⦄ (_ : S.At L) (e : UBase f S)
    {ι : Type} {V : ι → Tray.{u}} (_ : ∀ i, (V i).At L)
    (p : ∀ i, S.Hom (V i)),
    Surjective (fun δ i => (p i).j δ) →
    ∀ (q : ∀ i, T.Hom (V i)), (∀ i, d.map (q i) = e.map (p i)) →
    ∃ φ, d.map φ = e ∧ ∀ i, (p i).comp φ = q i

namespace Chart
variable (h : Chart.{u} d L)
include h

lemma mono (le : L' ≤ L) : Chart.{u} d L' :=
  fun _ ha e _ _ ka => h (ha.mono le) e (fun i => (ka i).mono le)

lemma exists_map (ha : S.At L) (e : UBase f S) :
    ∃ φ, d.map φ = e := by
  obtain ⟨φ, hφ, -⟩ := h ha e (ι := Empty) (V := Empty.elim) (fun i => i.elim) (fun i => i.elim)
    (fun _ => ⟨0, funext (fun i => i.elim)⟩) (fun i => i.elim) (fun i => i.elim)
  exact ⟨φ, hφ⟩

lemma map_trunc {K} {φ : T.Hom A} (hφ : φ.IsTrunc K) (le : L ≤ K) :
    Chart.{u} (d.map φ) L := by
  intro S ha e _ _ ka p hp q hq
  obtain ⟨g, hg, kg⟩ := h ha e ka p hp (fun i => (q i).comp φ)
    (fun i => (map_comp ..).trans (hq i))
  refine ⟨hφ.lift g (ha.mono le), ?_, fun i => hφ.cancel.mp ?_⟩
  · rw [← map_comp, hφ.lift_comp, hg]
  · rw [Hom.comp_assoc, hφ.lift_comp, kg]

end Chart

lemma chart_id (T : Tray) (L : ℕ∞) : Chart.{u} (Hom.id T).ubase L := by
  intro S ha e _ _ ka p hp q hq
  exact ⟨e.base, ext_id rfl, fun i => congrArg base (hq i).symm⟩

/-! ## Via coordinates -/

variable {ι : Type*}

/-- Freely represents choice of lifts of coordinates. -/
structure FreeOn (d : UBase f T) (L : ℕ∞)
    (z : ι → P.Term) (t : ι → T.src.Term) : Prop where
  red (i) : T.red.term (t i) = d.residue.term (z i)
  lift {S : Tray.{u}} (ha : S.At L) (e : UBase f S)
      (w : ι → S.src.Term)
      (hw : ∀ i, S.red.term (w i) = e.residue.term (z i)) :
    ∃ φ, d.map φ = e ∧ ∀ i, φ.src.term (t i) = w i
  ext {S : Tray.{u}} (ha : S.At L) {φ ψ : T.Hom S}
      (he : d.map φ = d.map ψ)
      (ht : ∀ i, φ.src.term (t i) = ψ.src.term (t i)) : φ = ψ

lemma FreeOn.chart {z : ι → P.Term} {t : ι → T.src.Term}
    (h : FreeOn.{u} d L z t) : Chart.{u} d L := by
  intro S ha e κ V ka p hp q hq
  have hw (i) : ∃ w, S.red.term w = e.residue.term (z i) ∧
      ∀ j, (p j).src.term w = (q j).src.term (t i) := by
    obtain ⟨v, hv⟩ := S.red_term_surjective (e.residue.term (z i))
    have hs (j) : ∃ δ, (q j).src.term (t i) = (V j).shift ((p j).src.term v) δ := by
      apply (V j).exists_shift
      rw [← Hom.res_red_term, ← Hom.res_red_term, hv, h.red]
      exact PLRing.Hom.comp_eq (congrArg residue (hq j)) _
    choose δ hδ using hs
    obtain ⟨x, hx⟩ := hp δ
    refine ⟨S.shift v x, (S.red_shift ..).trans hv, fun j => ?_⟩
    rw [Hom.map_shift, hδ, show (p j).j x = δ j from congrFun hx j]
  choose w hw pw using hw
  obtain ⟨φ, hφ, kφ⟩ := h.lift ha e w hw
  refine ⟨φ, hφ, fun j => h.ext (ka j) (by rw [hq, map_comp, hφ]) (fun i => ?_)⟩
  rw [Hom.comp_src, PLRing.Hom.comp_term, kφ, pw]

section
variable {C Q : PLRing}
variable (a : C.Hom B.src) (c : C.Hom Q)
    (g : Q.Hom P) (q : Q.Hom T.src)
variable (hg : g.comp c = f.comp (B.red.comp a))
    (hq : q.comp c = d.base.src.comp a)
    (hr : T.red.comp q = d.residue.comp g)

include hg hq hr

/-- Chart criterion for de Rham trays.

We are given a diagram, with a base log ring C and a smooth lift Q
(mapping to P). The base tray B receives C. Our tray T receives Q at
the source level; we assume the diagram commutes, including after
reduction to residues.

Assume T is universal over (B,P) with such a map from Q.

Then smooth coordinates on Q give the chart property of T. -/
lemma chart_of_coord (hs : B.Safe L) (hc : PLRing.Hom.HasCoord.{u} c)
    (lift : ∀ {S : Tray.{u}}, S.At L → ∀ (e : UBase f S) (v : Q.Hom S.src),
      v.comp c = e.base.src.comp a →
      S.red.comp v = e.residue.comp g →
      ∃ φ, d.map φ = e ∧ φ.src.comp q = v)
    (uniq : ∀ {S : Tray.{u}}, S.At L → ∀ φ ψ : T.Hom S, d.map φ = d.map ψ →
      φ.src.comp q = ψ.src.comp q → φ = ψ) :
    Chart.{u} d L := by
  obtain ⟨κ, -, z, hz⟩ := hc
  refine FreeOn.chart (z := g.term ∘ z) (t := q.term ∘ z)
    ⟨fun i => PLRing.Hom.comp_eq hr (z i), ?_, ?_⟩
  · intro S ha e w hw
    have he : S.red.comp (e.base.src.comp a) = (e.residue.comp g).comp c := by
      rw [PLRing.Hom.comp_assoc, hg, ← PLRing.Hom.comp_assoc e.residue, e.comm,
        ← PLRing.Hom.comp_assoc e.base.res, Hom.res_red, PLRing.Hom.comp_assoc]
    obtain ⟨v, hv, kv, ev⟩ := (hz (S.red_isThick ha (e.base.safe hs))).lift he w
      (fun i => by rw [PLRing.Hom.comp_term]; exact hw i)
    obtain ⟨φ, hφ, kφ⟩ := lift ha e v kv hv
    exact ⟨φ, hφ, fun i => by rw [comp_apply, ← PLRing.Hom.comp_term, kφ, ev]⟩
  · intro S ha φ ψ he ht
    refine uniq ha φ ψ he ((hz (S.red_isThick ha ((d.map φ).base.safe hs))).uniq ?_ ?_ ?_)
    · have e := congrArg residue he
      rw [map_residue, map_residue] at e
      simp only [← PLRing.Hom.comp_assoc]
      rw [← Hom.res_red, ← Hom.res_red]
      simp only [PLRing.Hom.comp_assoc, hr]
      rw [← PLRing.Hom.comp_assoc, e]
      rfl
    · have e := congrArg (fun t => t.base.src) he
      rw [map_base, map_base, Hom.comp_src, Hom.comp_src] at e
      simp only [PLRing.Hom.comp_assoc, hq]
      rw [← PLRing.Hom.comp_assoc, e]
      rfl
    · intro i
      rw [PLRing.Hom.comp_term, PLRing.Hom.comp_term]
      exact ht i

/-- Variant: representability without the residue condition; here
(Q → P) should be epimorphic into integral associated logs. -/
lemma chart_of_coord_epi (hs : B.Safe L) (hc : PLRing.Hom.HasCoord.{u} c)
    (epi : ∀ {S : Tray.{u}} (x y : P.Hom S.res), x.comp g = y.comp g → x = y)
    (lift : ∀ {S : Tray.{u}} (b : B.Hom S) (v : Q.Hom S.src),
      v.comp c = b.src.comp a →
      ∃ φ, Hom.comp φ d.base = b ∧ φ.src.comp q = v)
    (uniq : ∀ {S : Tray.{u}}, ∀ φ ψ : T.Hom S,
      φ.comp d.base = ψ.comp d.base → φ.src.comp q = ψ.src.comp q → φ = ψ) :
    Chart.{u} d L := by
  refine chart_of_coord a c g q hg hq hr hs hc ?_
    (fun _ φ ψ he => uniq φ ψ (congrArg base he))
  intro S _ e v kv hv
  obtain ⟨φ, hφ, kφ⟩ := lift e.base v kv
  refine ⟨φ, UBase.ext hφ (epi _ _ ?_), kφ⟩
  rw [map_residue, PLRing.Hom.comp_assoc, ← hr, ← PLRing.Hom.comp_assoc, Hom.res_red,
    PLRing.Hom.comp_assoc, kφ, hv]

end
end UBase

namespace U

lemma freeOn (L : ℕ∞) (f : B.res.Hom P) :
    UBase.FreeOn.{u} (under L f) L id (Sum.map (x L f) (m L f)) where
  red i := by
    cases i with
    | inl a => exact congrArg Sum.inl (red_x L f a)
    | inr n => exact congrArg Sum.inr (red_m L f n)
  lift {S} ha e w hw := by
    have hx (a : P.A) : ∃ x, w (.inl a) = .inl x ∧ S.red0 x = e.residue.ring a := by
      have h := hw (.inl a)
      revert h
      cases w (.inl a) with
      | inl x => exact fun h => ⟨x, rfl, Sum.inl.inj h⟩
      | inr => intro h; cases h
    have hm (n : P.M) : ∃ m, w (.inr n) = .inr m ∧ S.redM m = e.residue.map n := by
      have h := hw (.inr n)
      revert h
      cases w (.inr n) with
      | inr m => exact fun h => ⟨m, rfl, Sum.inr.inj h⟩
      | inl => intro h; cases h
    choose x hx kx using hx
    choose m hm km using hm
    let d : UData f S := ⟨e, x, m, kx, km⟩
    refine ⟨lift d ha, lift_under d ha, fun i => ?_⟩
    cases i with
    | inl a => rw [hx]; exact congrArg Sum.inl (lift_x d ha a)
    | inr n => rw [hm]; exact congrArg Sum.inr (lift_m d ha n)
  ext _ _ _ he ht :=
    ext (congrArg UBase.base he)
      (fun a => Sum.inl.inj (ht (.inl a))) (fun n => Sum.inr.inj (ht (.inr n)))

/-- The universal tray is a chart in every universe. -/
lemma chart (L : ℕ∞) (f : B.res.Hom P) : UBase.Chart.{u} (under L f) L :=
  (freeOn L f).chart

end U
end OAI.NumberTheory.Transcendence.Tray
