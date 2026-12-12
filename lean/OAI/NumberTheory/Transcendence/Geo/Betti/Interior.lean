module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Subdivision
public import OAI.NumberTheory.Transcendence.Geo.Betti.Germ
public import OAI.NumberTheory.Transcendence.Geo.Betti.Relative
public import OAI.NumberTheory.Transcendence.Lefschetz.TopCart

/-!
# Excision for interior covers

For test cochains and ordinary singular cochains. We work with
embeddings of spaces, covering by the interiors of their images.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial Topology Set

namespace OAI.NumberTheory.Transcendence.Betti

open Cx

/-! ### Algebra -/

/-- Surjective chain map with acyclic kernel. -/
theorem qiso_of_surj_kernel {M N : Cx} (a : M ⟶ₖ N)
    (hs : ∀ i, Function.Surjective (a.f i))
    (he : ∀ i x, M.Cycle x → a.f i x = 0 →
      ∃ y, M.d (sub_add_cancel i 1) y = x ∧ a.f _ y = 0) :
    a.Qiso := by
  refine fiber.acyclic_iff.mp fun i => exact_iff.mpr ?_
  intro c hc
  obtain ⟨hm, hn⟩ := (fiber.cycle_iff _).mp hc
  obtain ⟨x, hx⟩ := hs _ (fiber.snd c)
  obtain ⟨y, hy, hy0⟩ := he i (fiber.fst c - M.d (sub_add_cancel i 1) x)
    (hm.sub (cycle_d ..)) (by rw [map_sub, ← a.comm, hx, hn, sub_self])
  refine ⟨fiber.mk (y + x) 0, fiber.ext ?_ ?_⟩
  · rw [fiber.fst_d, fiber.fst_mk, map_add, hy, sub_add_cancel]
  · simp [hy0, hx]

private theorem fiber_square {M N M' N' : Cx} {a : M ⟶ₖ N} {a' : M' ⟶ₖ N'}
    {u : M ⟶ₖ M'} {v : N ⟶ₖ N'} (w : a'.comp u = v.comp a)
    (hu : ∀ i, Function.Surjective (u.f i)) (hv : ∀ i, Function.Surjective (v.f i))
    (hl : ∀ i y, v.f i y = 0 → ∃ x, a.f i x = y ∧ u.f i x = 0)
    (he : ∀ i x, M.Cycle x → a.f i x = 0 → u.f i x = 0 →
      ∃ y, M.d (sub_add_cancel i 1) y = x ∧ a.f _ y = 0 ∧ u.f _ y = 0) :
    (fiber.map u v w).Qiso := by
  refine qiso_of_surj_kernel _ (fun _ => (hu _).prodMap (hv _)) ?_
  intro i c hc h0
  obtain ⟨hm, hn⟩ := (fiber.cycle_iff _).mp hc
  have hm0 : u.f i (fiber.fst c) = 0 := congrArg fiber.fst h0
  have hn0 : v.f _ (fiber.snd c) = 0 := congrArg fiber.snd h0
  obtain ⟨x, hx, hx0⟩ := hl _ _ hn0

  obtain ⟨y, hy, hay, huy⟩ := he i (fiber.fst c - M.d (sub_add_cancel i 1) x)
    (hm.sub (cycle_d ..)) (by rw [map_sub, ← a.comm, hx, hn, sub_self])
    (by rw [map_sub, ← u.comm, hx0, map_zero, hm0, sub_self])
  refine ⟨fiber.mk (y + x) 0, fiber.ext ?_ ?_, ?_⟩
  · rw [fiber.fst_d, fiber.fst_mk, map_add, hy, sub_add_cancel]
  · simp [hay, hx]
  · ext <;> simp [huy, hx0]

/-! ### Extension with vanishing -/

namespace Test

variable {X Y : Test} {A : Type} [AddCommGroup A] {i : ℤ}

theorem extend_vanishing {j : X ⟶ Y} (hj : Function.Injective j.map)
    {W : Set Y} (c : (X.cochain A).E i) (hc : (res (j.map ⁻¹' W)).f i c = 0) :
    ∃ d, (pull A j).f i d = c ∧ (res W).f i d = 0 := by
  classical
  cases i with
  | negSucc _ => exact ⟨0, Subsingleton.elim .., map_zero _⟩
  | ofNat n =>
    obtain ⟨b, hb⟩ := pull_surjective _ hj c
    refine ⟨fun s => if Y.In W s then 0 else b s, ?_, ?_⟩
    · suffices ∀ s : X.K _⦋n⦌,
          (if Y.In W (j.app.app _ s) then 0 else b (j.app.app _ s)) = c s
        from funext this
      intro s
      split
      · rename_i hs
        have h : X.In (j.map ⁻¹' W) s := by
          intro x
          have := hs x
          rw [j.eval_app] at this
          exact this
        exact ((res_zero_iff n rfl c).mp hc s h).symm
      · exact congrFun hb s
    · exact (res_zero_iff n rfl _).mpr fun _ hs => ite_eq_left hs

theorem Reflects.pull_zero_iff {f : X ⟶ Y} (hf : Reflects f)
    (he : IsEmbedding f.map) (c : (Y.cochain A).E i) :
    (pull A f).f i c = 0 ↔ (res (range f.map)).f i c = 0 := by
  simpa using hf.pull_eq_iff he c 0

/-! ### Excision -/

theorem locallyZero_interior {U V : Set Y}
    (h : ∀ y, y ∈ interior U ∨ y ∈ interior V)
    (c : (Y.cochain A).E i) (hu : (res U).f i c = 0) (hv : (res V).f i c = 0) :
    LocallyZero c := by
  intro y
  rcases h y with h | h
  · exact ⟨_, isOpen_interior, h, res_zero_mono hu interior_subset⟩
  · exact ⟨_, isOpen_interior, h, res_zero_mono hv interior_subset⟩

variable {D E : Test}

/-- Relative pull is a quasi-isomorphism for a cover by
two embeddings whose interiors cover. We assume admissibility
is induced from that of the target. -/
theorem interior_qiso (u : D ⟶ X) (v : E ⟶ Y) (f : X ⟶ Y) (g : D ⟶ E)
    (hc : TopCart u.map g.map f.map v.map)
    (hv : IsEmbedding v.map) (hf : IsEmbedding f.map)
    (h : ∀ y, y ∈ interior (range v.map) ∨ y ∈ interior (range f.map))
    (rv : Reflects v) (rf : Reflects f) (rg : Reflects g)
    (hs : Y.Subdivides)
    (w : (pull A u).comp (pull A f) = (pull A g).comp (pull A v)) :
    (fiber.map _ _ w).Qiso := by
  have hg := hc.flip.isEmbedding_f hf
  refine fiber_square w (fun _ => pull_surjective _ hf.injective)
    (fun _ => pull_surjective _ hg.injective) ?_ ?_
  · intro i c hz
    obtain ⟨d, hd, hd0⟩ := extend_vanishing hv.injective (W := range f.map) c
      (by rw [← hc.flip.range_f]; exact (rg.pull_zero_iff hg c).mp hz)
    exact ⟨d, hd, (rf.pull_zero_iff hf d).mpr hd0⟩

  · intro i c hd hzv hzf
    rw [rv.pull_zero_iff hv] at hzv
    rw [rf.pull_zero_iff hf] at hzf
    obtain ⟨b, hb, h0⟩ := hs.exact (sub_add_cancel i 1) c
      (locallyZero_interior h c hzv hzf) hd
    exact ⟨b, hb, (rv.pull_zero_iff hv b).mpr (h0 _ hzv),
      (rf.pull_zero_iff hf b).mpr (h0 _ hzf)⟩

end Test

variable {A : Type} [AddCommGroup A]
variable {X Y D E : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace D] [TopologicalSpace E]

private abbrev asTest (f : C(X, Y)) : Test.all X ⟶ Test.all Y :=
  Test.singular.map (TopCat.ofHom f)

theorem relPull_interior (u : C(D, X)) (v : C(E, Y)) (f : C(X, Y)) (g : C(D, E))
    (hc : TopCart u g f v)
    (hv : IsEmbedding v) (hf : IsEmbedding f)
    (h : ∀ y, y ∈ interior (range v) ∨ y ∈ interior (range f)) :
    (relPull A u v f g (ContinuousMap.ext hc.comm)).Qiso :=
  Test.interior_qiso (asTest u) (asTest v) (asTest f) (asTest g) hc hv hf h
    (Test.reflects_all _) (Test.reflects_all _) (Test.reflects_all _)
    Test.subdivides_all (by
      rw [← Test.pull_comp, ← Test.pull_comp]
      exact congrArg _ (Test.Hom.ext (ContinuousMap.ext hc.comm)))

theorem relPull_opens (u : C(D, X)) (v : C(E, Y)) (f : C(X, Y)) (g : C(D, E))
    (hc : TopCart u g f v)
    (hv : IsOpenEmbedding v) (hf : IsOpenEmbedding f)
    (h : ∀ y, y ∈ range v ∨ y ∈ range f) :
    (relPull A u v f g (ContinuousMap.ext hc.comm)).Qiso :=
  relPull_interior u v f g hc hv.isEmbedding hf.isEmbedding
    (by rw [hv.isOpen_range.interior_eq, hf.isOpen_range.interior_eq]; exact h)

theorem topCart_inter (U V : Set X) :
    TopCart (inclusion (inter_subset_left (s := U) (t := V)))
      (inclusion inter_subset_right) Subtype.val Subtype.val := by
  refine TopCart.of_isEmbedding (.inclusion _) .subtypeVal continuous_subtype_val
    (fun _ => rfl) ?_
  rw [Subtype.range_coe]
  exact fun x hx => ⟨⟨x, x.property, hx⟩, rfl⟩

/-- Restrict from `(X,V)` to `(U,U∩V)`. -/
theorem relPull_inter (U V : Set X) (h : interior U ∪ interior V = univ) :
    (relPull A (.inclusion (inter_subset_left (s := U) (t := V))) (Test.cmVal V)
      (Test.cmVal U) (.inclusion inter_subset_right) rfl).Qiso :=
  relPull_interior _ _ _ _ (topCart_inter U V) .subtypeVal .subtypeVal (by
    change ∀ x : X, x ∈ interior (range (Subtype.val : V → X)) ∨
      x ∈ interior (range (Subtype.val : U → X))
    rw [Subtype.range_coe, Subtype.range_coe]
    exact fun x => Or.symm (show x ∈ interior U ∪ interior V from h.symm ▸ mem_univ _))

end OAI.NumberTheory.Transcendence.Betti
