module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Codec
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Weave
import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.PortSide
import OAI.NumberTheory.Langlands.CAT0ConeTranslation

/-!
# Coarse grading

A hot tag plus the coarse tag erases the shifts controlled by the
coarse letters. Adding back the cold coarse tag now leaves just
separate tier readings.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

variable {A B T D X : Alphabet} {S : Static} {C : Climate S}

/-- If low packed reading x, coarse reading c, common part t:
x+c=t+full. -/
theorem Packed.merge {x : Port X A} {c : Port B A} {t : Port T B}
    (k : Packed x c t) (h : C.Valid) {u : ℝ} (hu : 0 ≤ u) :
    C.tag x u + C.tag c u = C.tag (t.trans c) u + C.thermal A u := by
  obtain ⟨w, hw⟩ := (t.trans c).factor_get x (fun _ _ => k.reads)
  have hw' : ∀ a, w.get (x.get a) = t.get (c.get a) := congrFun hw
  obtain ⟨Q, e, he⟩ := t.exists_gate
  have tget (b) : t.get b = (e.symm b).1 := by rw [← he]; rfl
  -- x and the complementary coarse letters give product coordinates.
  let f : A → X × Q := fun a => (x.get a, (e.symm (c.get a)).2)
  have fi : Function.Injective f := by
    intro a a' hh
    change (_, _) = (_, _) at hh
    obtain ⟨h1,h2⟩ := Prod.mk.inj hh
    apply k.full h1
    exact e.symm.injective <| Prod.ext (by rw [← tget, ← tget]; exact k.reads h1) h2
  have nq : Nat.card B = Nat.card T * Nat.card Q :=
    (Nat.card_congr e.symm.toEquiv).trans (Nat.card_prod _ _)
  have n : Nat.card A = Nat.card (X × Q) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := T))
    rw [← k.size, nq, Nat.card_prod, mul_left_comm]
  let g0 := Equiv.ofBijective f (Nat.bijective_iff_injective_and_card f |>.mpr ⟨fi,n⟩)
  let g : (X.prod Q).Gate A := ⟨g0.symm, trivial⟩
  have hx : C.tag x u = C.tag ((Port.left X Q).trans g.port) u :=
    h.tag_eq_hot hu (fun _ _ => Iff.rfl)
  have ht : C.tag (t.trans c) u = C.tag ((w.trans (.left X Q)).trans g.port) u :=
    h.tag_eq_hot hu (fun a a' => by
      change t.get (c.get a) = t.get (c.get a') ↔ w.get (x.get a) = w.get (x.get a')
      rw [hw', hw'])
  have hc : C.tag c u = C.tag ((w.prod (.refl Q)).trans g.port) u :=
    h.tag_eq_hot hu (fun a a' => by
      change _ ↔ (w.get (x.get a), (e.symm (c.get a)).2) =
        (w.get (x.get a'), (e.symm (c.get a')).2)
      rw [hw', hw', tget, tget]
      exact e.symm.injective.eq_iff.symm)
  rw [hx, ht, hc, Climate.tag_trans, Climate.tag_trans, Climate.tag_trans,
    ← h.run_thermal_gate g, ← Rack.run_add, ← Rack.run_add]
  rw [tag_left, tag_prod h, Climate.tag_refl, Climate.tag_trans, ← weave_zero, thermal_weave h,
    weave_add, weave_add, add_comm (C.thermal X u)]


theorem Packed.inner {x : Port X A} {c : Port B A} {t : Port T B}
    (k : Packed x c t) (h : C.Valid) {u : ℝ} (hu : 0 ≤ u) :
    pairing (C.tag x u) (C.tag c u) =
      u ^ 2 * (Real.log (Nat.card X) + Real.log (Nat.card B) - Real.log (Nat.card A)) := by
  have hz := congrArg (fun z => pairing z z) (k.merge h hu)
  simp only [← Score2.coneAdd_eq, pairing_coneAdd_self, h.pairing_tag, h.pairing_tag_thermal] at hz
  have hsize := congrArg (fun n : ℕ => Real.log n) k.size
  simp only [Nat.cast_mul] at hsize
  rw [Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne'),
    Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')] at hsize
  rw [← Climate.tag_refl, h.pairing_tag] at hz
  linear_combination hz / 2 - 3 / 2 * u^2 * hsize

theorem Packed.grade {x : Port X (A.prod B)} {t : Port T A}
    (k : Packed x (.left ..) t) (h : C.Valid) {u : ℝ} (hu : 0 ≤ u) :
    C.tag x u + C.tag (.left A B) u + C.tag (.left A B) (-u) =
      C.tag t u ⋈ₛ C.thermal B u := by
  rw [k.merge h hu, tag_left, Climate.tag_trans, ← weave_zero, thermal_weave h, weave_add,
    weave_add, zero_add, add_zero, (placed_tag h t u).cancel h]

theorem ViaFine.merge {x : Port X (A.prod B)} {t : Port T B}
    (k : ViaFine x t) (h : C.Valid) {u : ℝ} (hu : 0 ≤ u) :
    C.tag x u + C.tag (.left A B) u = C.thermal A u ⋈ₛ C.tag t u := by
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  let f : A × T → A × X := fun (a,z) => (a, x.get (a,t.put b z))
  have fi : Function.Injective f := by
    rintro ⟨a,z⟩ ⟨a',z'⟩ e
    change (_, _) = (_, _) at e
    obtain ⟨rfl, h⟩ := Prod.mk.inj e
    rw [k.fiber, Port.get_put, Port.get_put] at h
    rw [h]
  have n : Nat.card (A × T) = Nat.card (A × X) := by
    rw [Nat.card_prod, Nat.card_prod, k.size]
  let g0 := Equiv.ofBijective f (Nat.bijective_iff_injective_and_card f |>.mpr ⟨fi,n⟩)
  let g : (A.prod X).Gate (A.prod T) := ⟨g0.symm, trivial⟩
  let p := (Port.refl A).prod t
  let q := g.port.trans p
  have get (y : A.prod B) : ((Port.right A X).trans q).get y = x.get y :=
    (k.fiber ..).mpr (t.get_put ..)
  have hx : C.tag x u = C.tag ((Port.right A X).trans q) u :=
    h.tag_eq_hot hu (fun y y' => by rw [get, get])
  have ha : C.tag (.left A B) u = C.tag ((Port.left A X).trans q) u :=
    h.tag_eq_hot hu (fun _ _ => Iff.rfl)
  rw [ha, hx, add_comm, Climate.tag_trans, Climate.tag_trans,
    ← Rack.run_add, ← h.thermal_prod]
  unfold q
  rw [Rack.run_trans, h.run_thermal_gate]
  change C.tag ((Port.refl A).prod t) u = _
  rw [tag_prod h, Climate.tag_refl]

theorem ViaFine.grade {x : Port X (A.prod B)} {t : Port T B}
    (k : ViaFine x t) (h : C.Valid) {u : ℝ} (hu : 0 ≤ u) :
    C.tag x u + C.tag (.left A B) u + C.tag (.left A B) (-u) =
      (0 : S.Flag A) ⋈ₛ C.tag t u := by
  rw [k.merge h hu, tag_left, weave_add, ← h.thermal_add, add_neg_cancel, h.thermal_zero, add_zero]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
