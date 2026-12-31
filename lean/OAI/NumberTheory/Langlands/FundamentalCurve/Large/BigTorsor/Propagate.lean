module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Large.Net
public import OAI.NumberTheory.Langlands.FundamentalCurve.Large.Piece
public import OAI.NumberTheory.Langlands.FundamentalCurve.Large.BigTorsor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Joint

/-!
# Keeping the transition functions small

Choose sections cover-locally on our single weakly terminal test. For arbitrary
restrictions of two of these sections to an arbitrary common source test, we
want the transition function to land in a small subgroup. It suffices to
arrange this on pullback products over the generating edges (and the diagonal).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Large

open Sites CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}
variable {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace BigTorsor

variable (P : BigTorsor D G) (B : Piece G)

/-- Transition function takes values in our small subgroup. -/
def Near (s t : P.obj X) : Prop :=
  ∀ x, P.coord s t x ∈ B.subgroup

namespace Near

theorem refl (s : P.obj X) : P.Near B s s := by
  intro x; rw [P.coord_self]; exact B.subgroup.one_mem

variable {P B} {s t u : P.obj X}

theorem symm (h : P.Near B s t) : P.Near B t s := by
  intro x; rw [← P.coord_inv]; exact B.subgroup.inv_mem (h x)

theorem trans (h : P.Near B s t) (h' : P.Near B t u) : P.Near B s u := by
  intro x; rw [← P.coord_mul s t]; exact B.subgroup.mul_mem (h x) (h' x)

theorem res (h : P.Near B s t) (f : Y ⟶ X) :
    P.Near B (P.res f s) (P.res f t) := by
  intro y; rw [P.coord_res]; exact h _

theorem of_locally [IsSite D]
    (h : Locally X (fun _ f => P.Near B (P.res f s) (P.res f t))) :
    P.Near B s t := by
  intro x
  obtain ⟨Y, f, y, -, h, rfl⟩ := h.point x
  specialize h y
  rw [P.coord_res] at h
  exact h

end Near

variable {C : D.Test} {c : VCover C} (p : (i : c.ι) → P.obj (c.Y i))

/-- Desired condition on all the local frames. -/
def Bounded : Prop :=
  ∀ {Y : D.Test} (i j : c.ι) (a : Y ⟶ c.Y i) (b : Y ⟶ c.Y j),
    P.Near B (P.res a (p i)) (P.res b (p j))

/-- Same condition above two given arrows to C. -/
private def Above (f g : X ⟶ C) : Prop :=
  ∀ {Y : D.Test} (u : Y ⟶ X) (i j : c.ι) (a : Y ⟶ c.Y i) (b : Y ⟶ c.Y j),
    u ≫ f = a ≫ c.f i → u ≫ g = b ≫ c.f j →
    P.Near B (P.res a (p i)) (P.res b (p j))

theorem locally_lift (c : VCover C) (g : X ⟶ C) :
    Locally X (fun Y v => ∃ (i : c.ι) (a : Y ⟶ c.Y i), v ≫ g = a ≫ c.f i) :=
  (c.covering.locally (P := fun _ v => ∃ i a, v = a ≫ c.f i)
    (fun i _ a => ⟨i, a, rfl⟩)).pull g

variable [IsSite D]

private def link (diag : Above P B p (𝟙 C) (𝟙 C)) : Link C where
  R := Above P B p
  refl f _ u i j a b ha hb := diag (u ≫ f) i j a b (by simpa) (by simpa)
  symm h _ u i j a b ha hb := (h u j i b a hb ha).symm
  trans := by
    intro X f g k h h' Y u i j a b ha hb
    -- Compare through a local frame over the middle arrow.
    apply Near.of_locally
    refine (locally_lift c (u ≫ g)).mono ?_
    rintro Z v ⟨m, d, hd⟩
    rw [← P.res_comp, ← P.res_comp]
    rw [← Category.assoc] at hd
    exact (h (v ≫ u) i m (v ≫ a) d (by simp [ha]) hd).trans
      (h' (v ≫ u) m j d (v ≫ b) hd (by simp [hb]))
  res v _ _ h _ u i j a b ha hb := h (u ≫ v) i j a b (by simpa) (by simpa)
  empty h _ _ _ u _ _ _ _ _ _ x := (h.false (locMap u x)).elim

-- One pair of charts over one edge: it is enough to include a small family in B.
private theorem one_edge (f g : X ⟶ C) (i j : c.ι) :
    ∃ (I : Type) (x : I → G), ∀ B : Piece G, (∀ t, x t ∈ B.subgroup) →
      ∀ {Y : D.Test} (u : Y ⟶ X) (a : Y ⟶ c.Y i) (b : Y ⟶ c.Y j),
        u ≫ f = a ≫ c.f i → u ≫ g = b ≫ c.f j →
        P.Near B (P.res a (p i)) (P.res b (p j)) := by
  obtain ⟨Z, r, a₀, -, sq₁, -⟩ := (c.vflat i).exists_square f
  obtain ⟨W, s, b₀, -, sq₂, -⟩ := (c.vflat j).exists_square (r ≫ g)
  refine ⟨W.base.space, P.coord (P.res (s ≫ a₀) (p i)) (P.res b₀ (p j)), ?_⟩
  intro B h Y u a b ha hb
  obtain ⟨v, hv, rfl⟩ := sq₁.exists_lift _ _ ha
  obtain ⟨w, rfl, rfl⟩ := sq₂.exists_lift v b (by rw [← Category.assoc, hv, hb])
  rw [Category.assoc, P.res_comp w, P.res_comp w]
  exact Near.res h w

variable [T2Space G]

private theorem all_edges {S : Type} (e : S → Edge C) :
    ∃ B : Piece G, ∀ s, Above P B p (e s).left (e s).right := by
  choose I x hx using fun s => one_edge P p (e s).left (e s).right
  obtain ⟨B, h⟩ := Piece.exists_containing
    (fun t : (s : S) × (i : c.ι) × (j : c.ι) × I s i j => x t.1 t.2.1 t.2.2.1 t.2.2.2)
  exact ⟨B, fun s _ u i j => hx s i j B (fun r => h ⟨s, i, j, r⟩) u⟩

theorem exists_bounded (w : Web D) {c : VCover w.C} (p : (i : c.ι) → P.obj (c.Y i)) :
    ∃ B : Piece G, P.Bounded B p := by
  let diag : Edge w.C := ⟨w.C, 𝟙 _, 𝟙 _⟩
  obtain ⟨B, h⟩ := all_edges P p (fun s : Option w.I => s.elim diag w.edge)
  refine ⟨B, ?_⟩
  intro X i j a b
  have t : Above P B p (a ≫ c.f i) (b ≫ c.f j) :=
    w.total (link P B p (h none)) (fun s => h (some s)) _ _
  exact t (𝟙 _) i j a b (Category.id_comp _) (Category.id_comp _)

end BigTorsor
end OAI.NumberTheory.Langlands.FundamentalCurve.Large
