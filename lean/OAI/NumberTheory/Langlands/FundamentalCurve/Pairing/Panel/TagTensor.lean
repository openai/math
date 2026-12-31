module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.TagDensity
public import OAI.Analysis.Langlands.PSquare.SquareSequence
public import OAI.Analysis.Langlands.Square.SquareRat

/-! # Lifting tensors to tags -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel

open Analysis.Langlands

open CategoryTheory Forms Filter Topology HeckeLFunctions

variable {k : Type} [Field k] [Points k]
  {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
  {B : CommAlgCat.{0} k} {d : Deco B}
  {W : Type*} [AddCommGroup W]

variable (F : Panel K b B) (m : Marking K b) (f : Symbol d →+ W)

/-- Tagging a realization, typically in Ω(B). -/
def Says (z : W) (v : K.V n) : Prop :=
  ∃ x, F.Tagged m x (m.vector v) ∧ f x = z

variable {F m f} {z z' : W} {v v' : K.V n}

theorem Says.zero : F.Says m f 0 0 :=
  ⟨0, by rw [map_zero]; exact Tagged.zero, map_zero f⟩

theorem Says.add (h : F.Says m f z v) (h' : F.Says m f z' v') :
    F.Says m f (z+z') (v+v') := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := h'
  exact ⟨_, by rw [map_add]; exact hx.add hy, map_add f x y⟩

variable [Module ℝ W] (F m f)

/-- Realize a tag tensor. -/
def prints : Square ℚ (F.tags m d) →ₗ[ℚ] Square ℝ W :=
  Square.map_rat (f.comp (F.ink m d).toAddMonoidHom)

theorem prints_mul (x y) : F.prints m f (Square.mul ℚ x y) =
    Square.mul ℝ (f (F.ink m d x)) (f (F.ink m d y)) :=
  Square.map_rat_mul ..

/-- Tag tensor approximating a target. -/
def Records (t : K.T n) (y : ℕ → Square ℝ W) : Prop :=
  ∃ x : ℕ → Square ℚ (F.tags m d), (∀ j, F.prints m f (x j) = y j) ∧
    Tendsto (fun j => F.tensorTag m d (x j)) atTop (𝓝 (m.goal t))

variable {F m f} {t : K.T n} {y z : ℕ → Square ℝ W}

theorem Records.diff (hy : F.Records m f t y) (hz : F.Records m f t z) :
    F.Records m f 0 (y-z) := by
  obtain ⟨x,hx,ht⟩ := hy
  obtain ⟨x',hx',ht'⟩ := hz
  refine ⟨x-x', by simp [hx,hx'], ?_⟩
  simpa using ht.sub ht'

variable {g : K.V n →ₗ[ℝ] W}

theorem lift_says (h : ∀ v, F.Says m f (g v) v) (a : Square ℝ (K.V n)) :
    ∃ x, F.prints m f x = Square.map g a ∧
      F.tensorTag m d x = m.goal (PSquare.algebraic a) := by
  induction a using Square.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨x,hx,hx'⟩ := ha
    obtain ⟨y,hy,hy'⟩ := hb
    exact ⟨x+y, by simp [hx,hy,hx',hy']⟩

  | mul v w =>
    obtain ⟨x,hx,he⟩ := h v
    obtain ⟨y,hy,he'⟩ := h w
    refine ⟨Square.mul ℚ ⟨(_, _),hx⟩ ⟨(_, _),hy⟩, ?_, ?_⟩
    · rw [prints_mul, Square.map_mul, ← he, ← he']
      rfl
    · rw [tensorTag, Square.mapP_rat_mul, PSquare.algebraic, Square.mapP_mul, m.goal_mul]
      rfl

theorem records_via (h : ∀ v, F.Says m f (g v) v) {a} (ha : PSquare.Via t a) :
    F.Records m f t (fun j => Square.map g (a j)) := by
  choose x hx he using fun j => lift_says h (a j)
  refine ⟨x,hx,?_⟩
  simp only [he]
  exact (m.goal.continuous.tendsto t).comp ha

namespace HasSimple

/-- Realize a raw tensor. -/
def inscribe (s : F.HasSimple d) (f : Symbol d →+ W) :
    K.TRaw b →ₗ[ℚ] Square ℝ W :=
  Square.map_rat (f.comp s.write.toAddMonoidHom)

variable (s : F.HasSimple d) (f)

theorem inscribe_mul (x y) :
    s.inscribe f (Square.mul ℚ x y) = Square.mul ℝ (f (s.write x)) (f (s.write y)) :=
  Square.map_rat_mul ..

theorem prints_liftTag (m : Marking K b) (x) :
    F.prints m f (Square.map (s.liftTag m) x) = s.inscribe f x := by
  induction x using Square.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | mul => rw [Square.map_mul, prints_mul, inscribe_mul]; rfl

theorem records (x : ℕ → K.TRaw b) (hx : Tendsto (fun j => m.mark (x j)) atTop (𝓝 (m.goal t))) :
    F.Records m f t (fun j => s.inscribe f (x j)) := by
  refine ⟨_,fun j => s.prints_liftTag f m (x j),?_⟩
  simpa only [tensorTag_liftTag] using hx

end HasSimple
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
