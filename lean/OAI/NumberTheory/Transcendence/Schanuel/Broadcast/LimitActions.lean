module

public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Ultralimit
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Model
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Busemann

/-!
# Raw old registers

Raw wires on Type, by modeling alphabets as old registers and using ancient
states there. The health condition is being parallel to the anchor line.
We also supply the limit API and lifting of W-symmetries preserving templates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Broadcast

open Circuit CAT DyadicLimit Filter Topology

variable (B : Broadcast)

def oldModel : Model B.Reg where
  c := 1
  pos := zero_lt_one
  obj := B.old
  map := B.oldPerm
  zip := B.oldZip
  nil := ⟨Equiv.refl _, fun _ => Subsingleton.elim (α := B Unit) ..⟩
  map_id _ := rfl
  map_symm _ := rfl
  map_trans _ _ := rfl
  map_par _ _ := rfl
  map_swap _ _ := rfl
  map_assoc _ _ _ := rfl
  map_left _ := rfl
  map_right _ := rfl
  map_shuttle _ _ := rfl

def Raw := B.oldModel.St B.Late

namespace Raw

variable {B} {X Y : Type}

local notation:max "S" B:max => Model.St (oldModel B) (Late B)

instance : MetricSpace (B.Raw X) := inferInstanceAs (MetricSpace (S B X))
instance : Space (B.Raw X) := inferInstanceAs (Space (S B X))
instance : CompleteSpace (B.Raw X) := inferInstanceAs (CompleteSpace (S B X))
instance : WSpace (B.Raw X) := inferInstanceAs (WSpace (S B X))
instance : DiskSpace (B.Raw X) := inferInstanceAs (DiskSpace (S B X))
instance : Wires B.Raw := inferInstanceAs (Wires (S B))
instance : IsometricGates B.Raw := inferInstanceAs (IsometricGates (S B))
instance : Nice B.Raw := inferInstanceAs (Nice (S B))
instance : Saturated B.Raw := inferInstanceAs (Saturated (S B))
instance : PreservesInterpolation B.Raw := inferInstanceAs (PreservesInterpolation (S B))

theorem alphabet (x : B.Raw X) : Alphabet X := x.ok

section
variable [Alphabet X]

def late : B.Raw X ≃ B.Late (B.old X) :=
  B.oldModel.valEquiv B.Late X

theorem dist_late (x y : B.Raw X) : dist (late x) (late y) = dist x y :=
  (one_mul _).symm

theorem isometry_late : Isometry (late (B := B) (X := X)) :=
  Isometry.of_dist_eq dist_late

theorem wMap_late : WMap (late (B := B) (X := X)) :=
  Model.wMap_val (M := B.oldModel) (E := B.Late)

theorem isometry_late_symm : Isometry (late (B := B) (X := X)).symm := by
  apply Isometry.of_dist_eq
  intro x y
  rw [← dist_late, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem wMap_late_symm : WMap (late (B := B) (X := X)).symm where
  continuous := isometry_late_symm.continuous
  map u v h := by
    apply late.injective
    rw [Equiv.apply_symm_apply]
    exact (wMap_late.map v u (fun z => by rw [← h, Equiv.apply_symm_apply])).symm

variable [Alphabet Y]

theorem late_run (e : X ≃ Y) (x : B.Raw X) :
    late (run e x) = run (B.oldPerm e) (late x) := rfl

theorem late_pack (x : B.Raw X) (y : B.Raw Y) :
    late (x ⊠ y) = run (B.oldZip X Y) (late x ⊠ late y) := rfl

end

instance [Alphabet X] : Nonempty (B.Raw X) :=
  Nonempty.map late.symm inferInstance

instance [Subsingleton X] : Subsingleton (B.Raw X) :=
  ⟨fun x y =>
    letI := x.alphabet
    letI : Subsingleton (B.old X).X := ‹Subsingleton X›
    late.injective (Subsingleton.elim ..)⟩

/-! ## Raw limits -/

def Lim (b : ℕ → B X) (x : B.Raw X) : Prop :=
  letI := x.alphabet
  Late.Lim b (late x)

theorem lim_def [Alphabet X] (b : ℕ → B X) (x : B.Raw X) :
    Lim b x ↔ Late.Lim b (late x) := Iff.rfl

def rep (x : B.Raw X) : ℕ → B X :=
  letI := x.alphabet
  (late x).rep

theorem lim_rep (x : B.Raw X) : Lim x.rep x :=
  letI := x.alphabet
  (late x).lim_rep

local notation "U" => (hyperfilter ℕ : Filter ℕ)

variable {x y : B.Raw X} {b c : ℕ → B X}

theorem exists_lim [Alphabet X] (h : UL.Near (hyperfilter ℕ) b (fun n => B.ghz X (-n) 0)) :
    ∃ x : B.Raw X, Lim b x := by
  obtain ⟨a, ha⟩ := Late.exists_of_near (B.old X) h
  exact ⟨late.symm a, ha⟩

theorem Lim.unique (hx : Lim b x) (hy : Lim b y) : x = y :=
  letI := x.alphabet
  late.injective (Late.Lim.unique hx hy)

theorem Lim.congr (hx : Lim b x) (h : ∀ᶠ n in U, b n = c n) : Lim c x :=
  Late.Lim.congr hx h

theorem Lim.eq (hx : Lim b x) (hy : Lim c y) (h : ∀ n, b n = c n) : x = y :=
  (hx.congr (Eventually.of_forall h)).unique hy

theorem Lim.dist (hx : Lim b x) (hy : Lim c y) :
    Tendsto (fun n => dist (b n) (c n)) U (𝓝 (dist x y)) := by
  let := x.alphabet
  rw [← dist_late]
  exact Late.Lim.dist hx hy

theorem Lim.run (hx : Lim b x) (e : X ≃ Y) :
    Lim (fun n => run e (b n)) (run e x) :=
  letI := x.alphabet
  letI : Alphabet Y := Alphabet.of_equiv e
  Late.Lim.run hx (B.oldPerm e)

theorem Lim.pack (hx : Lim b x) {c : ℕ → B Y} {y : B.Raw Y} (hy : Lim c y) :
    Lim (fun n => b n ⊠ c n) (x ⊠ y) :=
  letI := x.alphabet
  letI := y.alphabet
  ((Late.Lim.pack hx hy).run (B.oldZip X Y)).congr (Eventually.of_forall fun _ => run_id _)

/-! ## Anchor and health -/

section
variable (B X Y) [Alphabet X] [Alphabet Y]

def axis : Line (B.Raw X) :=
  (B.ancLine X).map isometry_late_symm

theorem late_axis (t : ℝ) : late (axis B X t) = B.anc X t := rfl

theorem axis_speed : (axis B X).speed = √(width X) := rfl

theorem lim_axis (t : ℝ) : Lim (fun n => B.ghz X (-n) t) (axis B X t) := B.lim_anc X t

theorem axis_prod : axis B (X × Y) = (axis B X).pack (axis B Y) :=
  Line.ext fun t => late.injective (B.anc_prod X Y t)

variable {X Y}

theorem run_axis (e : X ≃ Y) (t : ℝ) : run e (axis B X t) = axis B Y t :=
  late.injective (B.run_anc e t)

end

def Healthy (x : B.Raw X) : Prop :=
  letI := x.alphabet
  x ∈ (axis B X).parallel

theorem healthy_axis (B : Broadcast) (X : Type) [Alphabet X] (t : ℝ) :
    Healthy (axis B X t) :=
  (axis B X).mem_parallel t

theorem closed_healthy : IsClosed {x : B.Raw X | Healthy x} := by
  cases isEmpty_or_nonempty (B.Raw X)
  · exact isClosed_discrete _
  · let := (Classical.ofNonempty (α := B.Raw X)).alphabet
    exact (axis B X).isClosed_parallel

theorem geo_healthy : Geoconvex {x : B.Raw X | Healthy x} := by
  intro x hx y hy
  let := x.alphabet
  exact (axis B X).geoconvex_parallel hx hy

theorem wet_healthy : WClosed {x : B.Raw X | Healthy x} := fun u hu =>
  letI := (u 1).alphabet
  (axis B X).wClosed_parallel u hu

theorem healthy_pack (x : B.Raw X) (y : B.Raw Y) :
    Healthy (x ⊠ y) ↔ Healthy x ∧ Healthy y := by
  let := x.alphabet
  let := y.alphabet
  change _ ∈ (axis B (X × Y)).parallel ↔ _
  rw [axis_prod]
  exact Line.mem_parallel_pack ..

theorem healthy_map [Alphabet X] [Alphabet Y] {f : B.Raw X → B.Raw Y} (hi : Isometry f)
    (ha : ∀ t, f (axis B X t) = axis B Y t) (x : B.Raw X) :
    Healthy (f x) ↔ Healthy x := by
  have h : (axis B X).map hi = axis B Y := Line.ext ha
  change f x ∈ (axis B Y).parallel ↔ _
  rw [← h]
  exact Line.map_mem_parallel ..

theorem healthy_run (e : X ≃ Y) (x : B.Raw X) : Healthy (run e x) ↔ Healthy x :=
  letI := x.alphabet
  letI : Alphabet Y := Alphabet.of_equiv e
  healthy_map (X := X) (Y := Y) (B := B) (f := run e) (isometry_run (X := B.Raw) e)
    (run_axis B e) x

end Raw

/-! ## Isometric actions on broadcast registers -/

structure IsometricAction (X : Type) where
  push : B X → B X
  isometry : Isometry push
  wet : WMap push
  fixed [Alphabet X] {a b : ℝ} (h : a ≤ b) : push (B.ghz X a b) = B.ghz X a b

variable {B} {X : Type}

open Raw

namespace IsometricAction

/-- To construct a button we may work on actual alphabets. -/
def extend (f : ∀ [Alphabet X], B.IsometricAction X) : B.IsometricAction X where
  push x :=
    letI := B.alphabet x
    f.push x
  isometry :=
    Isometry.of_dist_eq fun x y =>
      letI := B.alphabet x
      f.isometry.dist_eq x y
  wet := by
    cases isEmpty_or_nonempty (B X)
    · exact ⟨continuous_of_discreteTopology, fun u => isEmptyElim (u 1)⟩
    · let : Alphabet X := B.alphabet Classical.ofNonempty
      exact f.wet
  fixed h := f.fixed h

variable (p : B.IsometricAction X)

theorem exists_press :
    ∃ g : B.Raw X → B.Raw X, Isometry g ∧ WMap g ∧
      ∀ ⦃b x⦄, Lim b x → Lim (fun n => p.push (b n)) (g x) := by
  cases isEmpty_or_nonempty (B.Raw X)
  · exact ⟨id, isometry_id, ⟨continuous_id, fun u => isEmptyElim (u 1)⟩, fun _ x => isEmptyElim x⟩
  let := (Classical.ofNonempty (α := B.Raw X)).alphabet
  have hb : (fun n => p.push ((B.old X).base n)) = (B.old X).base :=
    funext fun n => p.fixed (neg_nonpos.mpr <| Nat.cast_nonneg n)
  obtain ⟨g, gi, gw, gl⟩ := Late.lift (B.old X) (B.old X) (fun _ => p.push)
    (fun _ => p.isometry) (fun _ => p.wet) (by rw [hb])
  exact ⟨late.symm ∘ g ∘ late, isometry_late_symm.comp (gi.comp isometry_late),
    wMap_late_symm.comp (gw.comp wMap_late), fun _ _ h => gl h⟩

def press : B.Raw X → B.Raw X := p.exists_press.choose

theorem isometry_press : Isometry p.press := p.exists_press.choose_spec.1

theorem wet_press : WMap p.press := p.exists_press.choose_spec.2.1

end IsometricAction

theorem Raw.Lim.press {b : ℕ → B X} {x : B.Raw X} (hx : Lim b x) (p : B.IsometricAction X) :
    Lim (fun n => p.push (b n)) (p.press x) :=
  p.exists_press.choose_spec.2.2 hx

theorem IsometricAction.fixed_axis (p : B.IsometricAction X) [Alphabet X] (t : ℝ) :
    p.press (axis B X t) = axis B X t :=
  (((lim_axis B X t).press p).congr
    ((eventually_bottom t).mono fun _ => p.fixed)).unique (lim_axis B X t)

theorem IsometricAction.healthy_press (p : B.IsometricAction X) (x : B.Raw X) :
    Healthy (p.press x) ↔ Healthy x :=
  letI := x.alphabet
  healthy_map p.isometry_press p.fixed_axis x

end OAI.NumberTheory.Transcendence.Schanuel.Broadcast
