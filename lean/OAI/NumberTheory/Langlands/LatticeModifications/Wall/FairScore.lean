module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sunny
public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreInj
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Hom.Present

/-!
# Tempered curve presentations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open Weather Shape _root_.OAI.NumberTheory.Langlands.Witt Filter

variable {R : Roster} {S : Shape R} {D : CFF.FunctionField R.k}

private lemma eventually_coset {n : ℕ} {E : Type} [Fintype E]
    (X : Coset n E (WittVector R.p D.Generic) (Laurent R.p D.Generic))
    (w : D.Places) :
    ∀ᶠ T : Finset D.Places in boundaries w, ∃ x,
      let a := Gauge.map (Laurent.map (D.reg T).val.toRingHom) x
      a.Sunny D w ∧ Coset.mk _ a = X := by
  obtain ⟨a,ha,hx⟩ := X.exists_sunny w
  filter_upwards [hx.1.eventually_outside] with T hT
  obtain ⟨x,rfl⟩ := (Gauge.atop_onRing_iff (D.reg T)).mp hT
  exact ⟨x,hx,ha⟩

lemma eventually_edge {n : ℕ} {E : Type} [Fintype E] {s : Step n E}
    {X Y : Coset n E (WittVector R.p D.Generic) (Laurent R.p D.Generic)}
    (h : s.Modifies (Laurent.pu R.p D.Generic) X Y) (w : D.Places) :
    ∀ᶠ T : Finset D.Places in boundaries w, ∃ x,
      let a := Gauge.map (Laurent.map (D.reg T).val.toRingHom) x
      a.Sunny D w ∧ Coset.mk _ a = X ∧
      Coset.mk _ (a * s.diag (Laurent.pu R.p D.Generic)) = Y := by
  obtain ⟨a,rfl,hx⟩ := X.exists_sunny w
  obtain ⟨b,hb,hy⟩ := h.sunny_adapter w
  filter_upwards [(hx.mul hb).1.eventually_outside] with T hT
  obtain ⟨x,ex⟩ := (Gauge.atop_onRing_iff (D.reg T)).mp hT
  refine ⟨x, ?_⟩
  rw [ex]
  exact ⟨hx.mul hb,Coset.mk_mul_map a b,hy⟩

private lemma eventually_slot (x : S.RatStrings D.Generic) (i : R.I)
    (w : D.Places) :
    ∀ᶠ T : Finset D.Places in boundaries w,
      ∃ y : (S.rationalTags (D.reg T) i).Framed,
        let y' := y.map (Tags.rationalHom _ _ _ (D.reg T).val.toRingHom)
        y'.string = x i ∧ y'.close.Sunny D w ∧ ∀ j, (y'.tail j).Sunny D w := by
  have he (j) : ((S.profile i).step j).Modifies (Laurent.pu R.p D.Generic)
      ((x i).prev j) ((x i).post j) := by
    have := (x i).modifies j
    rwa [Tags.rational_z] at this
  filter_upwards [eventually_coset ((x i).lat (Fin.last _)) w,
    eventually_all.mpr (fun j => eventually_edge (he j) w)] with T ht h
  obtain ⟨c,hc,hc'⟩ := ht
  choose a ha ha' using h
  let f := Tags.rationalHom R.p (S.profile i) R.σ (D.reg T).val.toRingHom
  obtain ⟨y,hy,yc,ya⟩ := f.present (fun e => Coset.rational_map_injective
    (f := (D.reg T).val.toRingHom) Subtype.val_injective e) (x i) c hc' a
    (fun j => by rw [Tags.rational_z]; exact ha' j)
  refine ⟨y, ?_, ?_, fun j => ?_⟩
  · rw [Tags.Framed.map_string]
    exact hy
  · rw [Tags.Framed.map_close,yc]
    exact hc
  · rw [Tags.Framed.map_tail,ya]
    exact ha j


private lemma good {x : S.Score D.Generic} {w : D.Places}
    (hc : ∀ i, (x i).close.Sunny D w)
    (ht : ∀ i j, ((x i).tail j).Sunny D w) :
    x.Temper D ∧ x.Balanced D := by
  have hp i j : ((x i).post j).Sunny D w := by
    rw [Tags.Framed.post_eq_tail,Tags.rational_z]
    exact (ht i j).mul (.diag _)
  have hl i j : ((x i).latFrame j).Atop (fair R.p D w) := by
    cases j using Fin.cases with
    | zero =>
      rw [Tags.Framed.latFrame_zero]
      exact (hc i).1.fair_F _
    | succ j => exact (hp i (.inl j)).1
  refine ⟨⟨fun i j => ?_, fun i => ?_,fun i => (hc i).1.fair_temper⟩,
    fun i j => (hp i j).2⟩
  · have hr : ((x i).prev j).Atop (fair R.p D w) := by
      cases j with
      | inl j => exact hl i _
      | inr j => exact Gauge.Atop.one
    have := hr.inv.mul (ht i j).1
    rw [Tags.Framed.tail,inv_mul_cancel_left] at this
    exact this.fair_temper
  · have := (hl i (Fin.last _)).inv.mul (hc i).1
    rw [Tags.Framed.close_eq,inv_mul_cancel_left] at this
    exact this.fair_temper

lemma exists_main (x : S.RatStrings D.Generic) (w : D.Places) :
    ∃ T : Finset D.Places, w ∉ T ∧ ∃ y : S.Score (D.reg T),
      let y' := y.map (D.reg T).val.toRingHom
      y'.strings = x ∧ y'.Temper D ∧ y'.Balanced D := by
  obtain ⟨T,hT,h⟩ := ((boundaries_good w).and
    (eventually_all.mpr fun i => eventually_slot x i w)).exists
  choose y hy hc ht using h
  exact ⟨T,hT,y,funext hy,good hc ht⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
