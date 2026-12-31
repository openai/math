module

public import OAI.NumberTheory.Langlands.Tensor.Format.Legs

/-! # Changing sites -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Format

variable {X Y Z α β ι : Type}
variable (A : Format X α) (B : Format X β) (f : X → Y)

theorem map_id : A.map id = A := by ext; simp

theorem map_map (g : Y → Z) : (A.map f).map g = A.map (g ∘ f) := by
  ext z a b
  simp only [map_eqAt, Function.comp_apply]
  constructor
  · exact fun h x e => h _ e x rfl
  · rintro h _ e x rfl; exact h x e

theorem map_const (y : Y) : A.map (fun _ => y) = single y := by
  ext z a b
  rw [map_eqAt, single_eqAt]
  exact ⟨fun h e => A.sep fun x => h x e.symm,
    fun h x e => by cases h e.symm; exact A.eqAt_refl ..⟩

theorem map_congr {g : X → Y} (h : ∀ x ∈ A.support, f x = g x) :
    A.map f = A.map g := by
  ext y a b
  simp only [map_eqAt]
  refine forall_congr' fun x => ?_
  by_cases hx : x ∈ A.support
  · rw [h x hx]
  · simp [A.on_support hx a b]

theorem support_map [DecidableEq Y] : (A.map f).support = A.support.image f := by
  ext y
  simp only [mem_support, map_eqAt, Finset.mem_image]
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨x,hx⟩ := not_forall.mp h
    obtain ⟨e,n⟩ := Classical.not_imp.mp hx
    exact ⟨x,⟨a,b,n⟩,e⟩
  · rintro ⟨x,⟨a,b,n⟩,rfl⟩
    exact ⟨a,b,fun h => n (h x rfl)⟩

theorem map_diag [DecidableEq Y] (s : Finset X) (hs : s.Nonempty) :
    (diag (α := α) s hs).map f = diag (s.image f) (hs.image f) := by
  ext y a b
  simp only [map_eqAt, diag_eqAt, Finset.mem_image]
  exact ⟨fun h ⟨x,hx,e⟩ => h x e hx, fun h x e hx => h ⟨x,hx,e⟩⟩

theorem map_single (x : X) : (single (α := α) x).map f = single (f x) := by
  ext y a b
  rw [map_eqAt, single_eqAt]
  simp only [single_eqAt]
  exact ⟨fun h e => h x e.symm rfl, by rintro h _ e rfl; exact h e.symm⟩

theorem map_prod : (A.prod B).map f = (A.map f).prod (B.map f) := by
  ext
  simp [forall_and]

theorem map_pi [Finite ι] {α : ι → Type} (C : ∀ i, Format X (α i)) :
    (pi C).map f = pi (fun i => (C i).map f) := by
  ext
  simp only [map_eqAt, pi_eqAt]
  exact ⟨fun h i x e => h x e i, fun h x e i => h i x e⟩

theorem map_legs [Finite ι] {α : ι → Type} (x : ι → X) :
    (legs (α := α) x).map f = legs (f ∘ x) := by
  simp only [legs, map_pi, map_single, Function.comp_def]

variable {A B}

theorem On.map {s} [DecidableEq Y] (h : A.On s) :
    (A.map f).On (s.image f) := by
  rw [on_iff, support_map]
  exact Finset.image_subset_image (on_iff.mp h)

theorem map_direct [DecidableEq Y] {α : ι → Type}
    (s : Finset X) (hs : s.Nonempty) (C : ∀ i, Format X (α i)) (h : ∀ i, (C i).On s) :
    (direct s hs C h).map f = direct (s.image f) (hs.image f)
      (fun i => (C i).map f) (fun i => (h i).map f) := by
  ext y u v
  rw [map_eqAt]
  constructor
  · intro k hy
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp hy
    obtain ⟨i,a,b,rfl,rfl,_⟩ := k x e hx
    exact ⟨i,a,b,rfl,rfl,fun z hz => (direct_eqAt_same ..).mp (k z hz)⟩
  · intro k x e hx
    obtain ⟨i,a,b,r,s,h⟩ := k (Finset.mem_image.mpr ⟨x,hx,e⟩)
    exact ⟨i,a,b,r,s,h x e⟩

variable {s : Finset X}

theorem on_diag (hs : s.Nonempty) : (diag (α := α) s hs).On s :=
  fun _ hn _ _ hx => (hn hx).elim

theorem on_single {x} (hx : x ∈ s) : (single (α := α) x).On s :=
  (on_diag _).mono (Finset.singleton_subset_iff.mpr hx)

theorem On.prod (h : A.On s) (k : B.On s) : (A.prod B).On s :=
  fun _ hx _ _ => ⟨h hx _ _,k hx _ _⟩

theorem On.pi [Finite ι] {α : ι → Type} {C : ∀ i, Format X (α i)}
    (h : ∀ i, (C i).On s) : (pi C).On s :=
  fun _ hx _ _ i => h i hx _ _

theorem On.pull (h : A.On s) (f : β ↪ α) : (A.pull f).On s :=
  fun _ hx _ _ => h hx _ _

end OAI.NumberTheory.Langlands.Tensor.Format
