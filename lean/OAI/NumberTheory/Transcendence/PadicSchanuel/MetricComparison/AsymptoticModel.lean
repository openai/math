module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Selection

/-!
# Uniform height bounds and vanishing differences

Two ultrafilters control scaled logarithmic heights. A model has bounded scaled height and a vanishing difference from the family being modeled.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Filter
open scoped Kronecker

variable {p : Plan}

structure HeightScale (f : SelectedScales p) where
  site : Places.Place
  tf : ℕ → ℕ → ℝ
  tf_pos : ∀ n b, 0 < tf n b
  low : ∀ n, ∀ᶠ b in cloud, site.a ≤ 1 / tf n b

def HeightScale.arch (f : SelectedScales p) : HeightScale f where
  site := .arch 1
  tf := p.t
  tf_pos := p.t_pos
  low n := by
    filter_upwards [(p.t_small n).eventually (ge_mem_nhds zero_lt_one)] with b hb
    rw [Places.Place.a_arch, le_div_iff₀ (p.t_pos n b), one_mul]
    exact hb

abbrev OperatorFamily (f : SelectedScales p) (X : Rack) :=
  ∀ (i : f.I) (b : ℕ), Matrix (X (f.n i) b) (X (f.n i) b) ℂ

variable {f : SelectedScales p} {X Y : Rack}

def OperatorFamily.par (A : OperatorFamily f X) (B : OperatorFamily f Y) : OperatorFamily f (X.prod Y) :=
  fun i b => A i b ⊗ₖ B i b

namespace HeightScale

variable (e : HeightScale f)

def Bound (c : ℝ) (A : OperatorFamily f X) : Prop :=
  ∀ᶠ i in f.V, ∀ᶠ b in cloud, MatrixHeight.LocalBound e.site (c / e.tf (f.n i) b) (A i b)

def Mild (A : OperatorFamily f X) : Prop :=
  ∃ c, e.Bound c A

def Tiny (A : OperatorFamily f X) : Prop :=
  ∀ c, e.Bound c A

structure Models (A B : OperatorFamily f X) : Prop where
  mild : e.Mild B
  tiny : e.Tiny (A - B)

variable {e} {c c' : ℝ} {A B : OperatorFamily f X}

lemma Bound.zero : e.Bound c (0 : OperatorFamily f X) :=
  .of_forall fun _ => .of_forall fun _ => .zero

lemma Bound.one : e.Bound 0 (1 : OperatorFamily f X) :=
  .of_forall fun _ => .of_forall fun _ => by rw [zero_div]; exact .one

lemma Bound.relax (h : e.Bound c A) (le : c ≤ c') :
    e.Bound c' A :=
  h.mono fun _ hi => hi.mono fun _ hb =>
    hb.mono (div_le_div_of_nonneg_right le (e.tf_pos ..).le)

lemma Bound.neg (h : e.Bound c A) : e.Bound c (-A) :=
  h.mono fun _ hi => hi.mono fun _ hb => hb.neg

lemma Bound.add (h : e.Bound c A) (k : e.Bound c B) :
    e.Bound (1+c) (A+B) := by
  filter_upwards [h,k] with i hi ki
  filter_upwards [hi,ki,e.low (f.n i)] with b hb kb lb
  rw [add_div]
  exact (hb.add kb).mono (add_le_add_left lb _)

lemma Bound.mul (h : e.Bound c A) (k : e.Bound c' B) :
    e.Bound (c+c') (A*B) := by
  filter_upwards [h,k] with i hi ki
  filter_upwards [hi,ki] with b hb kb
  rw [add_div]
  exact hb.mul kb

lemma Bound.par {B : OperatorFamily f Y} (h : e.Bound c A) (k : e.Bound c' B) :
    e.Bound (c+c') (A.par B) := by
  filter_upwards [h,k] with i hi ki
  filter_upwards [hi,ki] with b hb kb
  rw [add_div]
  exact hb.kronecker kb

lemma Mild.zero : e.Mild (0 : OperatorFamily f X) := ⟨0,.zero⟩
lemma Mild.one : e.Mild (1 : OperatorFamily f X) := ⟨_,.one⟩

lemma Mild.add (h : e.Mild A) (k : e.Mild B) : e.Mild (A+B) :=
  let ⟨c,h⟩ := h
  let ⟨d,k⟩ := k
  ⟨_, (h.relax (le_max_left c d)).add (k.relax (le_max_right ..))⟩

lemma Mild.mul (h : e.Mild A) (k : e.Mild B) : e.Mild (A*B) :=
  ⟨_, h.choose_spec.mul k.choose_spec⟩

lemma Mild.par {B : OperatorFamily f Y} (h : e.Mild A) (k : e.Mild B) :
    e.Mild (A.par B) :=
  ⟨_, h.choose_spec.par k.choose_spec⟩

lemma Tiny.zero : e.Tiny (0 : OperatorFamily f X) := fun _ => .zero
lemma Tiny.mild (h : e.Tiny A) : e.Mild A := ⟨0, h _⟩

lemma Tiny.neg (h : e.Tiny A) : e.Tiny (-A) := fun c => (h c).neg

lemma Tiny.add (h : e.Tiny A) (k : e.Tiny B) : e.Tiny (A+B) := by
  intro c
  simpa using (h (-1+c)).add (k _)

lemma Tiny.mul (h : e.Tiny A) (k : e.Mild B) : e.Tiny (A*B) := by
  obtain ⟨d,k⟩ := k
  intro c
  simpa using (h (c-d)).mul k

lemma Mild.mul_tiny (h : e.Mild A) (k : e.Tiny B) : e.Tiny (A*B) := by
  obtain ⟨c,h⟩ := h
  intro d
  simpa using h.mul (k (-c+d))

lemma Tiny.par {B : OperatorFamily f Y} (h : e.Tiny A) (k : e.Mild B) :
    e.Tiny (A.par B) := by
  obtain ⟨d,k⟩ := k
  intro c
  simpa using (h (c-d)).par k

lemma Mild.par_tiny {B : OperatorFamily f Y} (h : e.Mild A) (k : e.Tiny B) :
    e.Tiny (A.par B) := by
  obtain ⟨c,h⟩ := h
  intro d
  simpa using h.par (k (-c+d))

lemma Mild.models (h : e.Mild A) : e.Models A A :=
  ⟨h, by rw [sub_self]; exact .zero⟩

lemma Models.one : e.Models (1 : OperatorFamily f X) 1 :=
  Mild.one.models

lemma Models.left (h : e.Models A B) : e.Mild A := by
  simpa using h.tiny.mild.add h.mild

lemma Models.symm (h : e.Models A B) : e.Models B A :=
  ⟨h.left, by simpa using h.tiny.neg⟩

lemma Models.trans {C : OperatorFamily f X} (h : e.Models A B) (k : e.Models B C) :
    e.Models A C :=
  ⟨k.mild, by simpa using h.tiny.add k.tiny⟩

lemma Models.mul {A' B' : OperatorFamily f X} (h : e.Models A B) (k : e.Models A' B') :
    e.Models (A * A') (B * B') :=
  ⟨h.mild.mul k.mild, by
    simpa only [sub_mul, mul_sub, sub_add_sub_cancel]
      using (h.tiny.mul k.left).add (h.mild.mul_tiny k.tiny)⟩

lemma Models.par {A' B' : OperatorFamily f Y} (h : e.Models A B) (k : e.Models A' B') :
    e.Models (A.par A') (B.par B') := by
  refine ⟨h.mild.par k.mild, ?_⟩
  have : A.par A' - B.par B' = (A-B).par A' + B.par (A'-B') := by
    ext
    simp [OperatorFamily.par, sub_mul, mul_sub]
  rw [this]
  exact (h.tiny.par k.left).add (h.mild.par_tiny k.tiny)

lemma Tiny.of_zero (h : ∀ᶠ i in f.V, ∀ᶠ b in cloud, A i b = 0) :
    e.Tiny A :=
  fun _ => h.mono fun _ hi => hi.mono fun _ hb => by rw [hb]; exact .zero

lemma Mild.models_of_eq (h : e.Mild B) (eq : ∀ᶠ i in f.V, ∀ᶠ b in cloud, A i b = B i b) :
    e.Models A B :=
  ⟨h,.of_zero (eq.mono fun _ hi => hi.mono fun _ hb => sub_eq_zero.mpr hb)⟩

lemma Models.congr {A' B' : OperatorFamily f X} (h : e.Models A B)
    (eq : ∀ᶠ i in f.V, ∀ᶠ b in cloud, A' i b = A i b)
    (eq' : ∀ᶠ i in f.V, ∀ᶠ b in cloud, B' i b = B i b) :
    e.Models A' B' :=
  (h.left.models_of_eq eq).trans (h.trans (h.mild.models_of_eq eq').symm)

end HeightScale
end OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison
