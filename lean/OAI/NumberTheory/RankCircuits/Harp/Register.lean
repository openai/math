module

public import OAI.NumberTheory.RankCircuits.Harp.Duet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Harp

open EC ScaleSeq Stencil MatTrop
variable {g : Scale} {r : Row} {t : ℝˢ} {E : Env}

/-- Row pool. -/
@[internal] def register (E : Env) (r : Row) (t : ℝˢ) : Pool E Col :=
  Pool.mk (opack (peg E r)) (opack (price E r t))

@[simp] theorem register_rate (i) : (register E r t).rate i = price E r t i := by standardize; rfl
@[simp] theorem register_root (i) : (register E r t).root i = peg E r i := by standardize; rfl

@[simp] theorem register_rod (v) :
    (register E r t).rod v = oneRow E r v := by
  standardize
  funext x
  change (Spectral.Pool.rod _ _ _) = Rack.oneRow _ _ _
  rw [Rack.oneRow_apply,Spectral.Pool.rod,finsum_eq_sum_of_fintype]

theorem Zone.small (c : Zone g) : g.Small Col :=
  ⟨inferInstance, by trop⟩

theorem fine_rate (c : Zone g) (ht : |t| ≤ clockCap) {s} (h : Sized s) :
    Fine E g (rate s E r t) := by
  have b := rate_bounds h E r ht
  generalize rate s E r t = q at *
  trop only [b,c]

theorem register_ready (c : Zone g) (ht : |t| ≤ clockCap) :
    (register E r t).Ready g :=
  ⟨by trop,c.small,fun i => by
    rw [register_rate,← axis_rate]; exact fine_rate c ht (axis_sized _)⟩

/-- Profile: shape on column axes. -/
@[internal] def profile (E : Env) (r : Row) (t : ℝˢ)
    (v : Cols) (q : ℝˢ) (b : Tile) : Vec :=
  opack fun i => (register E r t).factor q i * v b i

theorem profile_entry (v q b i) :
    profile E r t v q b i = (register E r t).factor q i * v b i := by standardize; rfl

theorem register_factor (q i) :
    (register E r t).factor q i =
      (hsqrt (rowPrice E r t) / hsqrt q) / colScale i := by
  rw [Pool.factor,register_rate,price,
    show hsqrt (rowPrice E r t / colScale i ^ 2) =
      hsqrt (rowPrice E r t) / colScale i from ?_]
  · ring
  have p : 0 ≤ rowPrice E r t := (rowPrice_pos _ _ _).le
  have h : 0 ≤ colScale i := by trop
  standardize with p h
  rw [Real.sqrt_div p,Real.sqrt_sq h]

theorem profile_weight {s} (hs : Sized s) (b) :
    profile E r t (vec s) (rate s E r t) b = weight s b := by
  refine arr_ext fun i => ?_
  rw [profile_entry,register_factor,weight_apply]
  have p : 0 < rowPrice E r t := rowPrice_pos _ _ _
  have h : 0 ≤ size s := by trop
  have : hsqrt (rate s E r t) = hsqrt (rowPrice E r t) * size s := by
    standardize with p h; rw [Real.sqrt_mul p.le,Real.sqrt_sq h]
  rw [this,div_mul_eq_div_div,div_self (by trop)]
  ring

/-- A playable rate/profile. -/
structure Spans (E : Env) (g : Scale) (r : Row) (t : ℝˢ)
    (v : Cols) (q : ℝˢ) : Prop where
  fine : Fine E g q
  mod (b) : g.Mod (hvnorm (profile E r t v q b))

variable {v : Cols} {q : ℝˢ}

theorem Spans.mods (h : Spans E g r t v q) (b i) :
    g.Mod ((register E r t).factor q i * v b i) := by
  rw [← profile_entry]; trop [h.mod b,entry_le_hvnorm (profile E r t v q b) i]

theorem register_valid (c : Zone g) (u) :
    (register E r t).Valid g u ↔ Spans E g r t u.vec u.rate ∧ Priced u.test := by
  refine ⟨fun h => ⟨⟨h.fine,fun b => ?_⟩,h.priced⟩,
    fun h => ⟨h.1.fine,h.2,h.1.mods⟩⟩
  have : ∀ i, g.Mod (profile E r t u.vec u.rate b i) := by
    intro i; rw [profile_entry]; exact h.mod b i
  obtain ⟨_,_,p,m⟩ := Legal.exists_mod_bound (by legal) this
  trop [hvnorm_bound _ p m]

theorem Stencil.Sound.spans (c : Zone g) (ht : |t| ≤ clockCap)
    {s} (h : Stencil.Sound g s) :
    Spans E g r t (vec s) (rate s E r t) :=
  ⟨fine_rate c ht h.sized,
   fun b => by rw [profile_weight h.sized]; exact h.mod b⟩

end Harp
end OAI.NumberTheory.RankCircuits
