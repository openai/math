module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ArithmeticSeeds
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Shape
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.WireProducts

/-! Shape and crew bounds read from menu. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open OAI.NumberTheory.Transcendence.Schanuel.Presentation VolumeComparison

@[simp] def logo : ResidueForm → Seed.Shape
  | .src | .seg .. => .O
  | .tile t => .ghz 0 (max t 0)
  | .perm f => .perm (logo f)
  | .tensor f g => .perm (.tensor (logo f) (logo g))

@[simp] def face : SeedLeafForm → Seed.Shape
  | .known _ f => .tensor (logo f) .O
  | .shot _ f => .perm (.gate .leaf (.tensor (.tensor .O (logo f)) .O))
  | .tensor f g => .perm (.tensor (face f) (face g))
  | .perm f => .perm (face f)

@[simp] def shape : Menu → Seed.Shape
  | .leaf f => face f
  | .seg t f g => .seg (t ()) (shape f) (shape g)

lemma grounded_logo (f : ResidueForm) : (logo f).Grounded := by
  induction f <;> simp_all
lemma grounded_face (f : SeedLeafForm) : (face f).Grounded := by
  induction f <;> simp_all [grounded_logo]
lemma grounded_shape (f : Menu) : (shape f).Grounded := by
  induction f <;> simp_all [grounded_face]

variable {ι : Type} (K : ArithmeticPlans ι)

def size : Pile → ℝ
  | .one => 1
  | .join p q => size p + size q

lemma crew_modes {s : ι → ℝ} {u : Filter ι} {k R D : ℝ}
    (h : Crew s u k R D K.M) (p : Pile) :
    Crew s u k R (size p * D) (K.modes p) := by
  induction p with
  | one => simpa [size]
  | join _ _ i j => rw [size, add_mul]; exact i.prod j

variable [Digit] (G : Reg ι → Type*) {X : Type} [Alphabet X]

lemma fits_lay (e : SeedExpr X) :
    (K.lay G e).Fits Digit.val (fun _ => True) := by
  induction e <;> simp_all [powered_row]

lemma shape_lay (hk : 0 < K.k) (e : SeedExpr X) (i : ι) :
    (K.lay G e).shape_one K.k i = logo e.form := by
  induction e <;> simp_all [mul_div_cancel_left₀ _ hk.ne']

variable {G} {P : SeedTable} (g : K.GateEvaluation P G) {p : Pile}

lemma fits_bake (b : SeedLeaf P X p) :
    (K.clippedMesh g b).Fits Digit.val (fun _ => True) := by
  induction b <;> simp_all [fits_lay]

lemma shape_bake (hk : 0 < K.k) (b : SeedLeaf P X p) (i : ι) :
    (K.clippedMesh g b).shape_one K.k i = face b.form := by
  induction b <;> simp_all [shape_lay _ _ hk]

lemma fits_render (x : SeedTree P X p) :
    (K.render g x).Fits Digit.val (fun _ => True) := by
  induction x <;> simp_all [fits_bake]

lemma shape_render (hk : 0 < K.k) (x : SeedTree P X p) :
    (K.render g x).HasShape K.k (shape x.menu) := by
  intro i
  induction x <;> simp_all [shape_bake _ _ hk, SeedTree.menu]

lemma format_render (hk : 0 < K.k) (x : SeedTree P X p) :
    (K.render g x).Format Digit.val ((shape x.menu).bound * K.k) :=
  (shape_render K g hk x).format hk (fits_render K g x)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
