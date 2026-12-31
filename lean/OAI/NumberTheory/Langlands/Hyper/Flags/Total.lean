module

public import OAI.NumberTheory.Langlands.Hyper.Flags.Ambient

/-!
# Total complex

Explicit cochain definition of the hypercohomology in col:support, using
the manuscript resolution. Cochains are given as functions on all paths, with
values outside the specified cells irrelevant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper.Flags

variable {k : Type} [Field k] [CharZero k] {B Q : Type*}
  [Ring B] [Algebra k B] [AddCommGroup Q] [Module k Q]
  {b : DGA k B} {g : Grade k Q}

variable (r : ℕ → Attach b g)

/-- Total differential. -/
def D (f : Cochain (W b g)) : Cochain (W b g) :=
  fun s => δ f s + sgn k (len s - 1) • d r (f s)

lemma D_zero : D r 0 = 0 := funext fun s => by simp [D, δ_zero]

lemma D_add (f v) : D r (f + v) = D r f + D r v :=
  funext fun s => by
    simp only [D, δ_add, Pi.add_apply, map_add, smul_add]
    exact add_add_add_comm ..

lemma D_sub (f v) : D r (f - v) = D r f - D r v := by
  rw [eq_sub_iff_add_eq, ← D_add, sub_add_cancel]

lemma D_nil (f) : D r f [] = -d r (f []) := by
  simp [D, δ, len_nil]

lemma D_D (f) : D r (D r f) = 0 := by
  funext s
  let v : Cochain (W b g) := fun t => sgn k (len t - 1) • d r (f t)
  let ε := sgn k (len s - 1)
  let m := (-ε) • d r
  have anti : δ v s = (-ε) • d r (δ f s) := by
    refine (δ_congr ?_).trans (δ_map m f)
    intro t _ ht
    have e : sgn k (len t - 1) = -ε := by
      rw [ht, sub_eq_add_neg _ 1, sgn_add, sgn_neg, sgn_one, mul_neg_one]
    dsimp only [v]
    rw [e]
    rfl
  change δ (δ f + v) s + ε • d r (δ f s + ε • d r (f s)) = 0
  rw [δ_add, square, zero_add, anti, map_add, map_smul, dd, smul_zero,
    add_zero, neg_smul, neg_add_cancel]

/-- Total cochains including the augmentation (the cone). -/
def Total (U : Set ℕ) (m : ℤ) (f : Cochain (W b g)) : Prop :=
  ∀ s, Cell U s → Value (carrier s) (m+1-len s) (f s)

/-- Total cochains (hypercohomology uses these). -/
def Plain (U : Set ℕ) (m : ℤ) (f : Cochain (W b g)) : Prop :=
  Total U m f ∧ f [] = 0

variable {U V : Set ℕ} {m n : ℤ} {f v : Cochain (W b g)}

lemma D_local {s} (hs : Cell U s) (h : ∀ t, Cell U t → f t = v t) :
    D r f s = D r v s := by
  have : δ f s = δ v s := δ_congr fun _ ts _ => h _ (hs.shrink ts)
  rw [D, D, this, h s hs]

namespace Total

lemma zero : Total U m (0 : Cochain (W b g)) := fun _ _ => .zero

lemma add (hf : Total U m f) (hv : Total U m v) : Total U m (f+v) :=
  fun s hs => (hf s hs).add (hv s hs)

lemma sub (hf : Total U m f) (hv : Total U m v) : Total U m (f-v) :=
  fun s hs => (hf s hs).sub (hv s hs)

lemma restr (h : Total U m f) (le : V ⊆ U) : Total V m f :=
  fun s hs => h s (hs.mono le)

lemma diff (h : Total U m f) : Total U (m+1) (D r f) := by
  intro s hs
  apply Value.add
  · exact δ_prop _ Value.zero (fun _ _ => Value.sub) (fun t ts _ => by
      rw [show m+1+1-len s = m+1-len t by omega]
      exact (h t (hs.shrink ts)).mono (hs.narrow ts))
  · rw [show m+1+1-len s = m+1-len s+1 by omega]
    exact ((h s hs).diff r).smul _

lemma empty (h : Total U m f) :
    ∃ x, b.Homog (m+1) x ∧ ι b g x = f [] := by
  have hx := h [] Cell.nil
  rw [len_nil, sub_zero] at hx
  exact ⟨_, (aug b g).homog hx.hom, hx.here.root⟩

lemma extend (h : Total U m f) (V : Set ℕ) :
    ∃ v, Total V m v ∧ ∀ s, Cell U s → v s = f s := by
  classical
  refine ⟨fun s => if Cell U s then f s else 0, fun s _ => ?_, fun _ hs => ite_eq_left hs⟩
  dsimp only
  split
  · next hs => exact h s hs
  · exact .zero

end Total

lemma Plain.diff (h : Plain U m f) : Plain U (m+1) (D r f) :=
  ⟨h.1.diff r, by rw [D_nil, h.2, map_zero, neg_zero]⟩

variable (b g)

/-- Put a base element on the empty cell. -/
def root (x : B) (s : Path) : W b g :=
  if s = [] then ι b g x else 0

lemma root_nil (x) : root b g x [] = ι b g x := ite_eq_left rfl

lemma root_zero : root b g 0 = 0 := funext fun s => by simp [root]

/-- Constant inclusion. -/
def edge (x : B) := δ (root b g x)

lemma edge_nil (x) : edge b g x [] = 0 := by rw [edge, δ]

lemma edge_apply (x s) : edge b g x s = if len s = 1 then ι b g x else 0 := by
  by_cases h : len s = 1
  · rw [ite_eq_left h]
    obtain ⟨_, rfl⟩ := List.length_eq_one_iff.mp (by simpa [len] using h)
    rw [edge, δ, δ, sub_zero, root_nil]
  · rw [ite_eq_right h]
    exact δ_vanish fun t _ e => ite_eq_right (fun z => h (by rw [z, len_nil] at e; omega))

lemma edge_add (x y) : edge b g (x+y) = edge b g x + edge b g y :=
  funext fun s => by
    rw [Pi.add_apply, edge_apply, edge_apply, edge_apply]
    split <;> simp

variable {b g} {x : B}

lemma Total.root' (hx : b.Homog n x) (e : m = n-1) : Total U m (root b g x) := by
  intro s _
  rw [root]
  split
  · next eq =>
      rw [eq, len_nil, sub_zero, e, sub_add_cancel]
      exact .base hx
  · exact .zero

lemma plain_edge (hx : b.Homog m x) : Plain U m (edge b g x) := by
  refine ⟨fun s _ => ?_, edge_nil ..⟩
  rw [edge_apply]
  split
  · next e => rw [e, add_sub_cancel_right]; exact .base hx
  · exact .zero

lemma D_root (x) : D r (root b g x) = edge b g x - root b g (b.d x) := by
  funext s
  by_cases e : s = []
  · rw [e, D_nil, root_nil, d_ι, Pi.sub_apply, edge_nil, root_nil, zero_sub]
  have h y : root b g y s = 0 := ite_eq_right e
  rw [D, Pi.sub_apply, h, map_zero, smul_zero, add_zero, h, sub_zero]
  rfl

lemma D_root_eq (z : b.d x = 0) : D r (root b g x) = edge b g x := by
  rw [D_root, z, root_zero, sub_zero]

lemma D_edge (x) : D r (edge b g x) = edge b g (b.d x) := by
  have h := D_D r (root b g x)
  rw [D_root, D_sub, D_root, b.dd, root_zero, sub_zero] at h
  exact sub_eq_zero.mp h

def Closed (U : Set ℕ) (f : Cochain (W b g)) : Prop :=
  ∀ s, Cell U s → D r f s = 0

def Primitive (U : Set ℕ) (m : ℤ) (f v : Cochain (W b g)) : Prop :=
  Total U (m-1) v ∧ ∀ s, Cell U s → D r v s = f s

def Exact (U : Set ℕ) (m : ℤ) : Prop :=
  ∀ f, Total U m f → Closed r U f → ∃ v, Primitive r U m f v

/-- A coboundary among plain (unaugmented) cochains. -/
def Boundary (U : Set ℕ) (m : ℤ) (f : Cochain (W b g)) : Prop :=
  ∃ v, Primitive r U m f v ∧ v [] = 0

/-- Injectivity of constant inclusion on cohomology. -/
def Mono (U : Set ℕ) (m : ℤ) : Prop :=
  ∀ x, b.Homog m x → b.d x = 0 → Boundary r U m (edge b g x) →
    ∃ y, b.Homog (m-1) y ∧ b.d y = x

/-- Represented by a constant. -/
def FromBase (U : Set ℕ) (m : ℤ) (f : Cochain (W b g)) : Prop :=
  ∃ x, b.Homog m x ∧ b.d x = 0 ∧ Boundary r U m (f - edge b g x)

/-- Surjectivity of constant inclusion on cohomology. -/
def Epi (U : Set ℕ) (m : ℤ) : Prop :=
  ∀ f, Plain U m f → Closed r U f → FromBase r U m f

variable {r}

lemma fromBase_iff (e : f [] = 0) :
    FromBase r U m f ↔ ∃ v, Primitive r U m f v := by
  constructor
  · rintro ⟨x, hx, z, v, ⟨hv, eq⟩, _⟩
    refine ⟨_, hv.add (.root' hx rfl), fun s hs => ?_⟩
    rw [D_add, D_root_eq r z, Pi.add_apply, eq s hs, Pi.sub_apply, sub_add_cancel]
  rintro ⟨v, hv, eq⟩
  obtain ⟨x, hx, xe⟩ := hv.empty
  rw [sub_add_cancel] at hx
  have z : b.d x = 0 := by
    have h := eq [] Cell.nil
    rw [D_nil, ← xe, d_ι, e, neg_eq_zero] at h
    exact ι_inj b g (h.trans (map_zero _).symm)
  refine ⟨x, hx, z, _, ⟨hv.sub (.root' hx rfl), fun s hs => ?_⟩, ?_⟩
  · rw [D_sub, D_root_eq r z, Pi.sub_apply, eq s hs]; rfl
  · rw [Pi.sub_apply, root_nil, xe, sub_self]

lemma Exact.epi (h : Exact r U m) : Epi r U m :=
  fun _ hf z => (fromBase_iff hf.2).mpr (h _ hf.1 z)

lemma edge_boundary_iff (hx : b.Homog m x) (z : b.d x = 0) :
    Boundary r U m (edge b g x) ↔
      ∃ v, Total U (m-1) v ∧ Closed r U v ∧ v [] = ι b g x := by
  constructor
  · rintro ⟨v, ⟨hv, eq⟩, e⟩
    refine ⟨_, (Total.root' hx rfl).sub hv, fun s hs => ?_, ?_⟩
    · rw [D_sub, D_root_eq r z, Pi.sub_apply, eq s hs, sub_self]
    · rw [Pi.sub_apply, root_nil, e, sub_zero]
  rintro ⟨v, hv, zv, e⟩
  refine ⟨_, ⟨(Total.root' hx rfl).sub hv, fun s hs => ?_⟩, ?_⟩
  · rw [D_sub, D_root_eq r z, Pi.sub_apply, zv s hs, sub_zero]
  · rw [Pi.sub_apply, root_nil, e, sub_self]

lemma mono_of_exact (h : Exact r U (m-1)) : Mono r U m := by
  intro x hx z bd
  obtain ⟨v, hv, zv, e⟩ := (edge_boundary_iff hx z).mp bd
  obtain ⟨w, hw, eq⟩ := h v hv zv
  obtain ⟨y, hy, ye⟩ := hw.empty
  rw [sub_add_cancel] at hy
  refine ⟨-y, (b.piece _).neg_mem hy, ι_inj b g ?_⟩
  rw [map_neg, map_neg, ← d_ι r, ye, ← D_nil, eq _ Cell.nil, e]

/-- Cone acyclicity holds also upon restricting coefficients (including augmentation)
to an additional grade, specified via compatible grade projections. The fixed
subspaces at each flag form the coefficients in question. Give projections on W,
but properties only needed on the appropriate values. -/
theorem Exact.graded (h : Exact r U m)
    (P : Path → W b g →ₗ[k] W b g)
    (pres : ∀ s, Cell U s → ∀ q x, Value (carrier s) q x →
      Value (carrier s) q (P s x) ∧ P s (P s x) = P s x ∧ d r (P s x) = P s (d r x))
    (compat : ∀ s t, Cell U s → List.Sublist t s → ∀ x, Here (carrier t) x → P t x = P s x)
    (hf : Total U m f) (z : Closed r U f)
    (grade : ∀ s, Cell U s → P s (f s) = f s) :
    ∃ v, Primitive r U m f v ∧ ∀ s, Cell U s → P s (v s) = v s := by
  obtain ⟨w, hw, eq⟩ := h f hf z
  refine ⟨fun s => P s (w s), ⟨fun s hs => (pres s hs _ _ (hw s hs)).1,
    fun s hs => ?_⟩, fun s hs => (pres s hs _ _ (hw s hs)).2.1⟩
  have aux : δ (fun t => P t (w t)) s = P s (δ w s) :=
    (δ_congr (fun t ts _ => compat s t hs ts _ (hw t (hs.shrink ts)).here)).trans (δ_map ..)
  rw [D, aux, (pres s hs _ _ (hw s hs)).2.2, ← map_smul, ← map_add, ← D,
    eq s hs, grade s hs]

end OAI.NumberTheory.Langlands.Hyper.Flags
