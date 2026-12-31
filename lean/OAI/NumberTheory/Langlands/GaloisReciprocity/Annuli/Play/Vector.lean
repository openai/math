module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play.Stair
public import OAI.NumberTheory.Langlands.Digit.DirectPi

/-!
# Product blocks and vector digital contours
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands.Digit Function Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play

open Pi (evalAddMonoidHom)
open Classical

variable {p : ℕ} [Fact p.Prime]
variable {I : Type} {D E : I → Type} [∀ i, AddCommGroup (D i)] [∀ i, AddCommGroup (E i)]

/-- Map components. -/
def each (f : ∀ i, D i →+ E i) : (∀ i, D i) →+ (∀ i, E i) :=
  AddMonoidHom.pi fun i => (f i).comp (evalAddMonoidHom _ i)

lemma each_apply (f : ∀ i, D i →+ E i) (x) i : each f x i = f i (x i) := rfl

/-- Block product, no computational data required on I. -/
def blocks (X : ∀ i, DRaw p (D i)) : DRaw p (∀ i, D i) := dPi X

lemma blocks_mono {X Y : ∀ i, DRaw p (D i)} (h : X ≤ Y) : blocks X ≤ blocks Y :=
  dPi_mono h

variable (X Y : ∀ i, DRaw p (D i)) (f : ∀ i, D i →+ E i)

lemma each_exact {F : I → Type} [∀ i, AddCommGroup (F i)] (g : ∀ i, E i →+ F i)
    (h : ∀ i, Exact (f i) (g i)) : Exact (each f) (each g) := by
  intro y
  constructor
  · intro hy
    choose x hx using fun i => (h i (y i)).mp (congrFun hy i)
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    exact funext fun i => (h i _).mpr ⟨x i, rfl⟩

lemma blocks_sup : blocks (fun i => X i ⊔ Y i) = blocks X ⊔ blocks Y :=
  dPi_sup

lemma blocks_map : blocks (fun i => (X i).map (DA.loc p (f i))) =
    (blocks X).map (DA.loc p (each f)) := by
  rw [blocks, blocks, dPi, dPi, Submodule.map_iSup]
  refine iSup_congr fun i => ?_
  rw [←Submodule.map_comp, ←Submodule.map_comp, ←DA.loc_comp, ←DA.loc_comp]
  congr 2
  refine AddMonoidHom.ext fun x => funext fun j => ?_
  change Pi.single i _ j = f j (Pi.single i x j)
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]

variable [Fintype I]

lemma mem_blocks {x} : x ∈ blocks X ↔ ∀ i, DA.loc p (evalAddMonoidHom _ i) x ∈ X i :=
  mem_dPi

lemma blocks_inf : blocks (fun i => X i ⊓ Y i) = blocks X ⊓ blocks Y := by
  ext
  rw [mem_blocks, Submodule.mem_inf, mem_blocks, mem_blocks, ←forall_and]
  exact Iff.rfl

lemma blocks_comap (Y : ∀ i, DRaw p (E i)) :
    blocks (fun i => (Y i).comap (DA.loc p (f i))) =
      (blocks Y).comap (DA.loc p (each f)) := by
  ext
  rw [mem_blocks, Submodule.mem_comap, mem_blocks]
  refine forall_congr' fun i => ?_
  rw [Submodule.mem_comap, ←LinearMap.comp_apply, ←DA.loc_comp,
    ←LinearMap.comp_apply (DA.loc p (evalAddMonoidHom E i)), ←DA.loc_comp]
  rfl

lemma blocks_bar (t) : blocks (fun i => bar p (D i) t) = bar p (∀ i, D i) t := by
  rw [blocks]
  unfold bar
  rw [dPi_shift, dPi_std]

lemma blocks_tread (i t) :
    blocks (fun j => tread p (D j) i t) = tread p (∀ j, D j) i t := by
  unfold tread
  rw [blocks_map, blocks_bar]
  rfl

lemma blocks_stair {n : ℕ} (x : Fin n → ℝ) :
    blocks (fun j => stair p (D j) x) = stair p (∀ j, D j) x := by
  unfold stair
  simp_rw [←blocks_tread (D := D)]
  unfold blocks dPi
  simp_rw [Submodule.map_iSup]
  exact iSup_comm

open MeasureTheory in
/-- Fiber distances of a block product. -/
lemma blocks_dSq [API] [∀ i, Finite (D i)] [∀ i, PPower p (D i)]
    (hx : ∀ i, IsLat (X i)) (hy : ∀ i, IsLat (Y i)) :
    (fiber p _).dSq (blocks X) (blocks Y) =
      ∑ i, (fiber p _).dSq (X i) (Y i) := by
  unfold Geometry.dSq
  rw [←Finset.mul_sum, ←integral_finsetSum]
  · congr 1
    apply integral_congr_ae
    filter_upwards with t
    rw [Finset.sum_add_distrib]
    have e (X Y : ∀ i, DRaw p (D i)) (hx : ∀ i, IsLat (X i)) (hy : ∀ i, IsLat (Y i)) :
        boxGap p (shift t (dPi X)) (dPi Y) =
          ∑ i, boxGap p (shift t (X i)) (Y i) := by
      rw [←dPi_shift]
      exact gap_dPi (fun i => (hx i).shift t) hy
    exact congrArg₂ _ (e _ _ hx hy) (e _ _ hy hx)
  · exact fun i _ =>
      ((fiber p _).integrableOn_gap_delta (hx i) (hy i) _).add
        ((fiber p _).integrableOn_gap_delta (hy i) (hx i) _)

/-! ## Vector staircase -/

abbrev Vec (p n : ℕ) (I : Type) := I → C p n

variable {n a b : ℕ}

def vtrim (p) (I : Type) (h : a ≤ n) : Vec p n I →+ Vec p a I := each fun _ => trim p h

namespace Cut

variable (h : Cut n a b)

def ins (p) (I : Type) : Vec p b I →+ Vec p n I := each fun _ => h.inc p
def head (p) (I : Type) : Vec p n I →+ Vec p a I := vtrim p I h.le

variable (I) (p)

omit [Fintype I]
lemma ins_inj : Injective (h.ins p I) := Injective.piMap (fun _ => h.inj p)
omit [Fact p.Prime]
lemma head_surj : Surjective (h.head p I) := Surjective.piMap (fun _ => trim_surj p h.le)
lemma exact : Exact (h.ins p I) (h.head p I) := each_exact _ _ (fun _ => h.exact_inc p)

end Cut

/-- Compatible rotations of vector registers. -/
structure Dress (p : ℕ) (I : Type) where
  act (n : ℕ) : Vec p n I ≃+ Vec p n I
  commute {n a : ℕ} (h : a ≤ n) (x) : vtrim p I h (act n x) = act a (vtrim p I h x)

def Dress.refl (p : ℕ) (I : Type) : Dress p I where
  act _ := .refl _
  commute _ _ := rfl

omit [Fact p.Prime] [Fintype I] in
lemma Dress.ins (B : Dress p I) (h : Cut n a b) (x) :
    B.act n (h.ins p I x) = h.ins p I (B.act b x) := by
  have e y : h.ins p I (vtrim p I h.le' y) = p ^ a • y :=
    funext fun i => h.inc_trim (y i)
  have s : Surjective (vtrim p I h.le') := Surjective.piMap fun _ => trim_surj p h.le'
  obtain ⟨y, rfl⟩ := s x
  rw [←B.commute, e, e, map_nsmul]

/-- Diagonal contour. -/
def diagonal (p : ℕ) [Fact p.Prime] (x : I → Fin n → ℝ) : DRaw p (Vec p n I) :=
  blocks (fun i => stair.cyclic p (x i))

namespace diagonal

variable (x y : I → Fin n → ℝ)

lemma uniform (z) : diagonal p (fun _ : I => z) = stair p (Vec p n I) z :=
  blocks_stair z

lemma lat : IsLat (diagonal p x) := IsLat.dPi (fun i => stair.lat (x i))

lemma le {t} (h : ∀ i j, t ≤ x i j) : diagonal p x ≤ bar p _ t := by
  rw [←blocks_bar]
  exact blocks_mono fun i => stair.stair_le _ (h i)

lemma ge {t} (h : ∀ i j, x i j ≤ t) : bar p _ t ≤ diagonal p x := by
  rw [←blocks_bar]
  exact blocks_mono fun i => stair.le_cyclic _ (h i)

lemma const (t) :
    diagonal p (fun _ : I => fun _ : Fin n => t) = bar p _ t :=
  le_antisymm (le _ fun _ _ => le_rfl) (ge _ fun _ _ => le_rfl)

lemma dSq [API] (hx : ∀ i, Antitone (x i)) (hy : ∀ i, Antitone (y i)) :
    (fiber p _).dSq (diagonal p x) (diagonal p y) =
      ∑ i, ∑ j, (x i j - y i j) ^ 2 := by
  unfold diagonal
  rw [blocks_dSq _ _ (fun i => stair.lat _) (fun i => stair.lat _)]
  exact Finset.sum_congr rfl fun i _ => stair.dSq _ _ (hx i) (hy i)

lemma splice (h : Cut n a b) (t)
    (hk : ∀ i j, x i (h.last j) ≤ t)
    (hq : ∀ i j, t ≤ x i (h.first j)) :
    diagonal p x =
      (diagonal p (fun i => x i ∘ h.last)).map (DA.loc p (h.ins p I)) ⊔
      (bar p _ t ⊓
        (diagonal p (fun i => x i ∘ h.first)).comap (DA.loc p (h.head p I))) := by
  unfold diagonal Cut.ins Cut.head vtrim
  rw [←blocks_map, ←blocks_comap, ←blocks_bar, ←blocks_inf, ←blocks_sup]
  exact congrArg blocks (funext fun i => stair.splice _ h _ (hk i) (hq i))

end diagonal

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play
