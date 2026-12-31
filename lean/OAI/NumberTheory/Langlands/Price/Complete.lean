module

public import OAI.NumberTheory.Langlands.PriceCost
public import OAI.NumberTheory.Langlands.Price.Display
public import OAI.NumberTheory.Langlands.Price.Scale
public import OAI.NumberTheory.Langlands.Price.MapBounded

/-!
# Completeness and bounded functors
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology

variable {ι : Type*} {C D E : TriCat.{0}} {P : Price C} {Q : Price D} {R : Price E}
  {F : C ⥤ D} {G : D ⥤ E} {d : ℝ}

section

variable {X : ι → C}

lemma Bounded.of_iso (h : P.Bounded X) {Y} (i : ∀ j, Nonempty (X j ≅ Y j)) :
    P.Bounded Y := by
  obtain ⟨a,b,t⟩ := h
  exact ⟨a,b, fun j => ⟨P.high_iso (t j).1 (i j).some, P.low_iso (t j).2 (i j).some⟩⟩

lemma bounded_const (P : Price C) (X : C) : P.Bounded (fun _ : ι => X) := by
  obtain ⟨a,b,t⟩ := P.bounded X
  exact ⟨a,b,fun _ => t⟩

lemma Bounded.ext {A B} (a : P.Bounded A) (b : P.Bounded B)
    (t : ∀ j, C.ext (A j) (X j) (B j)) : P.Bounded X := by
  obtain ⟨l,u,h⟩ := a
  obtain ⟨l',u',k⟩ := b
  refine ⟨min l l', max u u', fun j => ⟨?_, ?_⟩⟩
  · exact P.high_ext (t j) (P.high_mono (h j).1 (min_le_left ..))
      (P.high_mono (k j).1 (min_le_right ..))
  · exact P.low_ext (t j) (P.low_mono (h j).2 (le_max_left ..))
      (P.low_mono (k j).2 (le_max_right ..))

lemma Bounded.susp (h : P.Bounded X) {Y} (t : ∀ j, C.susp (X j) (Y j)) : P.Bounded Y := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a+1,b+1, fun j => ⟨(P.high_susp (t j)).mpr (h j).1, (P.low_susp (t j)).mpr (h j).2⟩⟩

lemma Bounded.coneObj {Y} (h : P.Bounded X) (k : P.Bounded Y) (f : ∀ j, X j ⟶ Y j) :
    P.Bounded (fun j => C.coneObj (f j)) := by
  choose T s using fun j => C.exists_susp (X j)
  exact k.ext (h.susp s) (fun j => (C.coneObj_ext _).rot (s j))

lemma Bounded.comp (h : P.Bounded X) {κ : Type*} (f : κ → ι) : P.Bounded (fun j => X (f j)) := by
  obtain ⟨a,b,t⟩ := h
  exact ⟨a,b, fun _ => t _⟩

lemma Bounded.map (h : P.Bounded X) (s : P.Sends Q F d) :
    Q.Bounded (fun j => F.obj (X j)) := by
  obtain ⟨a,b,t⟩ := h
  have s' := s.strict (show d < d+1 by linarith)
  exact ⟨_, _, fun j => ⟨s'.high (t j).1, s'.low (t j).2⟩⟩

end

lemma cost_map (Q : Price D) {X Y : C} (e : TriCat.Exact F) (f : X ⟶ Y) :
    Q.cost (F.map f) = Q.mass (F.obj (C.coneObj f)) :=
  Q.mass_iso (e.coneObj f).some

lemma Display.cost (h : P.Display Q F) {X Y : C} (f : X ⟶ Y) :
    Q.cost (F.map f) = P.cost f := by
  rw [Q.cost_map h.exact, h.mass]; rfl

lemma Display.mapBounded (h : P.Display Q F) : P.MapBounded Q F :=
  ⟨⟨0,h.sends⟩, ⟨1, by simp [h.mass]⟩⟩

namespace MapBounded

lemma refl (P : Price C) : P.MapBounded P (𝟭 C) := (Display.refl P).mapBounded

lemma mass_pos (h : P.MapBounded Q F) :
    ∃ K > 0, ∀ X, Q.mass (F.obj X) ≤ K * P.mass X := by
  obtain ⟨K,m⟩ := h.mass
  exact ⟨max 1 K, lt_of_lt_of_le one_pos (le_max_left ..), fun X =>
    (m X).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (P.mass_nonneg X))⟩

lemma trans (h : P.MapBounded Q F) (k : Q.MapBounded R G) : P.MapBounded R (F ⋙ G) where
  phase := ⟨_, h.phase.choose_spec.trans k.phase.choose_spec⟩
  mass := by
    obtain ⟨K,m⟩ := h.mass
    obtain ⟨L,pos,n⟩ := k.mass_pos
    refine ⟨L*K, fun X => (n _).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (m X) pos.le

lemma of_iso (h : P.MapBounded Q F) {F'} (i : F ≅ F') : P.MapBounded Q F' where
  phase := ⟨_, h.phase.choose_spec.of_iso i⟩
  mass := ⟨_, fun X => (Q.mass_iso (i.app X)).ge.trans (h.mass.choose_spec X)⟩

lemma cost (h : P.MapBounded Q F) (e : TriCat.Exact F) :
    ∃ K, ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Q.cost (F.map f) ≤ K * P.cost f := by
  obtain ⟨K,m⟩ := h.mass
  exact ⟨K, fun _ _ f => (Q.cost_map e f).le.trans (m _)⟩

lemma tendsto_cost (h : P.MapBounded Q F) (e : TriCat.Exact F)
    {X Y : ι → C} {f : ∀ j, X j ⟶ Y j} {s : Filter ι}
    (t : Tendsto (fun j => P.cost (f j)) s (𝓝 0)) :
    Tendsto (fun j => Q.cost (F.map (f j))) s (𝓝 0) := by
  obtain ⟨K,m⟩ := h.cost e
  exact squeeze_zero (fun _ => Q.cost_nonneg _) (fun j => m (f j)) (by simpa using t.const_mul K)

lemma summable_cost (h : P.MapBounded Q F) (e : TriCat.Exact F)
    {X Y : ι → C} {f : ∀ j, X j ⟶ Y j} (s : Summable (fun j => P.cost (f j))) :
    Summable (fun j => Q.cost (F.map (f j))) := by
  obtain ⟨K,m⟩ := h.cost e
  exact Summable.of_nonneg_of_le (fun _ => Q.cost_nonneg _) (fun j => m (f j)) (s.mul_left K)

end MapBounded

lemma DirectSummit.map {X f} (s : P.DirectSummit X f) (e : TriCat.Exact F)
    (h : P.MapBounded Q F) :
    Q.DirectSummit (fun i => F.obj (X i)) (fun i => F.map (f i)) :=
  ⟨s.bounded.map h.phase.choose_spec, h.summable_cost e s.summable⟩

lemma InverseSummit.map {X f} (s : P.InverseSummit X f) (e : TriCat.Exact F)
    (h : P.MapBounded Q F) :
    Q.InverseSummit (fun i => F.obj (X i)) (fun i => F.map (f i)) :=
  ⟨s.bounded.map h.phase.choose_spec, h.summable_cost e s.summable⟩

variable {P' : Price C}

lemma Complete.of_mapBounded (h : P.Complete)
    (toNew : P.MapBounded P' (𝟭 C)) (toOld : P'.MapBounded P (𝟭 C)) : P'.Complete where
  direct _ _ s := by
    obtain ⟨Y,g,c,t⟩ := h.direct (s.map C.exact_id toOld)
    exact ⟨Y,g,c,toNew.tendsto_cost C.exact_id t⟩
  inverse _ _ s := by
    obtain ⟨Y,g,c,t⟩ := h.inverse (s.map C.exact_id toOld)
    exact ⟨Y,g,c,toNew.tendsto_cost C.exact_id t⟩

lemma Close.mapBounded (h : P.Close P' d) : P.MapBounded P' (𝟭 C) :=
  ⟨⟨_, h.disp.sends⟩, ⟨_, h.mass⟩⟩

lemma Complete.of_close (h : P.Complete) (d : P.Close P' d) : P'.Complete :=
  h.of_mapBounded d.mapBounded d.symm.mapBounded

lemma mapBounded_scale (P : Price C) {k : ℝ} (hk : 0 < k) (α : ℝ) :
    P.MapBounded (P.scale k α) (𝟭 C) :=
  ⟨⟨_, (P.disp_scale ..).sends⟩, ⟨k, fun X => (P.scale_mass hk α X).le⟩⟩

lemma Complete.scale (h : P.Complete) {k : ℝ} (hk : 0 < k) (α : ℝ) :
    (P.scale k α).Complete := by
  apply h.of_mapBounded (P.mapBounded_scale hk α)
  simpa [scale_inv _ hk] using (P.scale k α).mapBounded_scale (inv_pos.mpr hk) (-α)

lemma Display.complete [F.IsEquivalence] (h : P.Display Q F) (c : Q.Complete) :
    P.Complete where
  direct X f s := by
    obtain ⟨Y,g,k,t⟩ := c.direct (s.map h.exact h.mapBounded)
    let e := F.objObjPreimageIso Y
    refine ⟨_, (fun i => F.preimage (g i ≫ e.inv)), (fun i => F.map_injective ?_), ?_⟩
    · rw [F.map_comp, F.map_preimage, F.map_preimage, ← Category.assoc, k]
    · simpa only [← h.cost, F.map_preimage, Q.cost_comp_iso]
  inverse X f s := by
    obtain ⟨Y,g,k,t⟩ := c.inverse (s.map h.exact h.mapBounded)
    let e := F.objObjPreimageIso Y
    refine ⟨_, (fun i => F.preimage (e.hom ≫ g i)), (fun i => F.map_injective ?_), ?_⟩
    · rw [F.map_comp, F.map_preimage, F.map_preimage, Category.assoc, k]
    · simpa only [← h.cost, F.map_preimage, Q.cost_iso_comp]

end OAI.NumberTheory.Langlands.Price
