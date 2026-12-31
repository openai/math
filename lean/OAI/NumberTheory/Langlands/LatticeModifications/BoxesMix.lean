module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sound

/-!
# Combining plates through further limits

Subobject calculus. The width and rank units may both change, even for
different stages going into one mixture. The index change allows taking an
existing product of UFrames as inner argument and reassociating.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Filter
open scoped Topology

/-- `W` sees a sample at `outer : K → J` under `V` and
`inner : K → I` under `U` with the correct product order.
Definitional recomposition is useful under tensor operations. -/
@[ext]
structure Fuses {I J K : Type*} (V : UFrame J) (U : UFrame I) (W : UFrame K) where
  outer : K → J
  inner : K → I
  together {p : J → I → Prop} : (∀ᶠ j in V.f, ∀ᶠ i in U.f, p j i) →
    ∀ᶠ k in W.f, p (outer k) (inner k)

namespace Fuses

variable {I J K : Type*} {U : UFrame I} {V : UFrame J} {W : UFrame K}

@[simps] def prod (V : UFrame J) (U : UFrame I) : Fuses V U (V.prod U) :=
  ⟨Prod.fst, Prod.snd, id⟩

@[simps] def add {A B : Type*} {D : UFrame A} {W' : UFrame B}
    (f : Fuses V U W) (g : Fuses D W W') : Fuses (D.prod V) U W' where
  outer b := (g.outer b, f.outer (g.inner b))
  inner b := f.inner (g.inner b)
  together {p} h := by
    change ∀ᶠ a in D.f, ∀ᶠ j in V.f, ∀ᶠ i in U.f, p (a, j) i at h

    have : ∀ᶠ a in D.f, ∀ᶠ k in W.f, p (a, f.outer k) (f.inner k) :=
      h.mono fun a ha => f.together (p := fun j => p (a, j)) ha
    exact g.together this

lemma tendsto {α : Type*} [TopologicalSpace α] (f : Fuses V U W)
    {x : J → I → α} {y : J → α} {z : α}
    (hx : ∀ᶠ j in V.f, Tendsto (x j) U.f (𝓝 (y j))) (hy : Tendsto y V.f (𝓝 z)) :
    Tendsto (fun k => x (f.outer k) (f.inner k)) W.f (𝓝 z) := by
  intro s hs
  exact f.together (p := fun j i => x j i ∈ s)
    ((hx.and (hy.eventually (eventually_eventually_nhds.mpr hs))).mono fun _ h => h.1 h.2)

end Fuses

namespace Sound

open scoped ENNReal

/-- Choose final units to be factors per outer stage times stage units. -/
structure Mix {I J K : Type*} {V : UFrame J} {U : UFrame I} {W : UFrame K}
    (f : Fuses V U W) (S : J → Sound U) (T : Sound W) where
  /-- Unit width of final market in stage widths. -/
  stride : J → ℝ
  /-- Unit length (width × rank). -/
  par : J → ℝ
  stride_pos : ∀ j, 0 < stride j
  par_pos : ∀ j, 0 < par j
  width : ∀ k, T.width k = (S (f.outer k)).width (f.inner k) * stride (f.outer k)
  scale : ∀ k, T.scale k = (S (f.outer k)).scale (f.inner k) * par (f.outer k)


namespace Mix

universe u w v
variable {I : Type u} {J : Type*} {K : Type u} {V : UFrame J} {U : UFrame I} {W : UFrame K}
  {f : Fuses V U W} {S : J → Sound U} {T : Sound W} (m : Mix f S T)

@[simps]
def add {A B : Type*} {D : UFrame A} {W' : UFrame B} {g : Fuses D W W'}
    {S : A → J → Sound U} {T : A → Sound W} {T' : Sound W'}
    (m : ∀ a, Mix f (S a) (T a)) (n : Mix g T T') :
    Mix (f.add g) (fun p => S p.1 p.2) T' where
  stride p := (m p.1).stride p.2 * n.stride p.1
  par p := (m p.1).par p.2 * n.par p.1
  stride_pos _ := mul_pos ((m _).stride_pos _) (n.stride_pos _)
  par_pos _ := mul_pos ((m _).par_pos _) (n.par_pos _)
  width k := by rw [n.width, (m _).width, mul_assoc]; rfl
  scale k := by rw [n.scale, (m _).scale, mul_assoc]; rfl

variable {C : J → I → Ac.{v}} [∀ j i, Abel (C j i)] [∀ j i, Measured (C j i)]
  [Serre.Available.{max u v}]
  {X Y : ∀ j i, C j i}


lemma raw_gap (x y : ∀ j i, Sb (X j i)) :
    Tendsto (fun j => ((elen _).eGap ((S j).sub (x j)) ((S j).sub (y j))) /
        ENNReal.ofReal (m.par j)) V.f
      (𝓝 ((elen _).eGap (T.sub fun k => x (f.outer k) (f.inner k))
        (T.sub fun k => y (f.outer k) (f.inner k)))) := by
  have ex (g : J → ℝ≥0∞) : ∃ l, Tendsto g V.f (𝓝 l) :=
    ⟨_, Ultrafilter.le_nhds_lim (V.ultra.map g)⟩
  obtain ⟨l, hl⟩ := ex (fun j =>
    (elen _).eGap ((S j).sub (x j)) ((S j).sub (y j)) / ENNReal.ofReal (m.par j))
  convert hl using 2
  refine tendsto_nhds_unique (T.tendsto_eGap ..) ?_
  simp_rw [m.scale, div_mul_eq_div_div, ENNReal.ofReal_div_of_pos (m.par_pos _)]
  refine f.tendsto (x := fun j i => ENNReal.ofReal (gap (x j i) (y j i) / (S j).scale i) /
    ENNReal.ofReal (m.par j)) ?_ hl
  filter_upwards with j
  exact ENNReal.Tendsto.div_const ((S j).tendsto_eGap ..)
    (.inr (ENNReal.ofReal_pos.mpr (m.par_pos j)).ne')

include m in
lemma raw_le {x y : ∀ j i, Sb (X j i)}
    (h : ∀ᶠ j in V.f, (S j).sub (x j) ≤ (S j).sub (y j)) :
    T.sub (fun k => x (f.outer k) (f.inner k)) ≤ T.sub fun k => y (f.outer k) (f.inner k) := by
  rw [← (elen_faithful _).eGap_eq_zero]
  refine tendsto_nhds_unique (m.raw_gap ..) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with j hj
  rw [(elen_faithful _).eGap_eq_zero.mpr hj, ENNReal.zero_div]

/-- Combining plates. -/
def blend (_m : Mix f S T) (x : ∀ j, Sb ((S j).base (X j))) :
    Sb (T.base (fun k => X (f.outer k) (f.inner k))) :=
  T.sub fun k => ((S _).sub_surjective (x (f.outer k))).choose (f.inner k)

lemma blend_raw (x : ∀ j, Sb ((S j).base (X j))) (y : ∀ j i, Sb (X j i))
    (hy : ∀ᶠ j in V.f, (S j).sub (y j) = x j) :
    m.blend x = T.sub (fun k => y (f.outer k) (f.inner k)) := by
  let w j := ((S j).sub_surjective (x j)).choose
  have : ∀ᶠ j in V.f, (S j).sub (w j) = (S j).sub (y j) :=
    hy.mono fun j h => ((S j).sub_surjective (x j)).choose_spec.trans h.symm
  exact le_antisymm (m.raw_le (this.mono fun _ h => h.le))
    (m.raw_le (this.mono fun _ h => h.ge))

@[simp]
lemma blend_sub (x : ∀ j i, Sb (X j i)) :
    m.blend (fun j => (S j).sub (x j)) = T.sub (fun k => x (f.outer k) (f.inner k)) :=
  m.blend_raw _ _ (.of_forall fun _ => rfl)

private lemma raw (x : ∀ j, Sb ((S j).base (X j))) :
    ∃ y : ∀ j i, Sb (X j i), x = fun j => (S j).sub (y j) := by
  choose y hy using fun j => (S j).sub_surjective (x j)
  exact ⟨y, (funext hy).symm⟩

variable {x y : ∀ j, Sb ((S j).base (X j))}

lemma blend_mono (h : ∀ᶠ j in V.f, x j ≤ y j) : m.blend x ≤ m.blend y := by
  obtain ⟨a, rfl⟩ := raw x
  obtain ⟨b, rfl⟩ := raw y
  simpa only [blend_sub] using m.raw_le h

lemma blend_congr (h : ∀ᶠ j in V.f, x j = y j) : m.blend x = m.blend y :=
  le_antisymm (m.blend_mono (h.mono fun _ h => h.le)) (m.blend_mono (h.mono fun _ h => h.ge))

variable (x y)


lemma blend_sup : m.blend (fun j => x j ⊔ y j) = m.blend x ⊔ m.blend y := by
  obtain ⟨a, rfl⟩ := raw x
  obtain ⟨b, rfl⟩ := raw y
  simp_rw [← sub_sup]
  rw [blend_sub (x := fun j => a j ⊔ b j), blend_sub, blend_sub, ← sub_sup]
  rfl


lemma blend_inf : m.blend (fun j => x j ⊓ y j) = m.blend x ⊓ m.blend y := by
  obtain ⟨a, rfl⟩ := raw x
  obtain ⟨b, rfl⟩ := raw y
  simp_rw [← sub_inf]
  rw [blend_sub (x := fun j => a j ⊓ b j), blend_sub, blend_sub, ← sub_inf]
  rfl

lemma blend_bot : m.blend (X := X) (fun _ => ⊥) = ⊥ :=
  (m.blend_raw _ (fun _ => ⊥) (.of_forall fun _ => sub_bot _)).trans (sub_bot _)

lemma blend_top : m.blend (X := X) (fun _ => ⊤) = ⊤ :=
  (m.blend_raw _ (fun _ => ⊤) (.of_forall fun _ => sub_top _)).trans (sub_top _)

lemma blend_push (g : ∀ j i, Mor (X j i) (Y j i)) :
    m.blend (fun j => ((S j).map (g j)).push (x j)) =
      (T.map (fun k => g (f.outer k) (f.inner k))).push (m.blend x) := by
  obtain ⟨a, rfl⟩ := raw x
  simp_rw [← sub_push]
  rw [blend_sub (x := fun j i => (g j i).push (a j i)), blend_sub, ← sub_push]

lemma blend_pull (g : ∀ j i, Mor (Y j i) (X j i)) :
    m.blend (fun j => ((S j).map (g j)).pull (x j)) =
      (T.map (fun k => g (f.outer k) (f.inner k))).pull (m.blend x) := by
  obtain ⟨a, rfl⟩ := raw x
  simp_rw [← sub_pull]
  rw [blend_sub (x := fun j i => (g j i).pull (a j i)), blend_sub, ← sub_pull]

lemma blend_eGap :
    Tendsto (fun j => (elen _).eGap (x j) (y j) / ENNReal.ofReal (m.par j)) V.f
      (𝓝 ((elen _).eGap (m.blend x) (m.blend y))) := by
  obtain ⟨a, rfl⟩ := raw x
  obtain ⟨b, rfl⟩ := raw y
  simpa only [blend_sub] using m.raw_gap a b

lemma blend_sb :
    Tendsto (fun j => (elen _).sb (x j) / ENNReal.ofReal (m.par j)) V.f
      (𝓝 ((elen _).sb (m.blend x))) := by
  simpa [blend_bot] using m.blend_eGap x (fun _ => ⊥)

section Tau

variable [∀ j i, Tau (C j i)]

lemma blend_push_op (t : ℝ) :
    m.blend (fun j => (((S j).shutter _).op (m.stride j * t)).push (x j)) =
      ((T.shutter _).op t).push (m.blend x) := by
  simp only [shutter, ← mul_assoc]
  rw [m.blend_push x (fun j i => tau ((S j).width i * m.stride j * t) (X j i))]
  simp_rw [m.width]

lemma blend_pull_op (t : ℝ) :
    m.blend (fun j => (((S j).shutter _).op (m.stride j * t)).pull (x j)) =
      ((T.shutter _).op t).pull (m.blend x) := by
  simp only [shutter, ← mul_assoc]
  rw [m.blend_pull x (fun j i => tau ((S j).width i * m.stride j * t) (X j i))]
  simp_rw [m.width]

end Tau

lemma add_blend {A : Type*} {B : Type u} {D : UFrame A} {W' : UFrame B}
    {g : Fuses D W W'} {S : A → J → Sound U} {T : A → Sound W} {T' : Sound W'}
    (m : ∀ a, Mix f (S a) (T a)) (n : Mix g T T')
    {C : A → J → I → Ac.{v}} [∀ a j i, Abel (C a j i)] [∀ a j i, Measured (C a j i)]
    {X : ∀ a j i, C a j i} (x : ∀ a j, Sb ((S a j).base (X a j))) :
    (add m n).blend (X := fun p => X p.1 p.2) (fun p => x p.1 p.2) =
      n.blend (X := fun a k => X a (f.outer k) (f.inner k)) (fun a => (m a).blend (x a)) := by
  choose y hy using fun a => raw (x a)
  rw [show x = _ from funext hy]
  simp_rw [blend_sub _ (fun p : A × J => y p.1 p.2), blend_sub]
  rfl

end Mix

variable {I J K : Type*} {V : UFrame J} {U : UFrame I} {W : UFrame K}
  (f : Fuses V U W) (S : J → Sound U)

@[simps]
def joint : Sound W where
  width k := (S (f.outer k)).width (f.inner k)
  unit k := (S (f.outer k)).unit (f.inner k)
  width_pos _ := width_pos ..
  unit_pos _ := unit_pos ..

@[simps]
def jointMix : Mix f S (joint f S) where
  stride _ := 1
  par _ := 1
  stride_pos _ := one_pos
  par_pos _ := one_pos
  width _ := (mul_one _).symm
  scale _ := (mul_one _).symm

variable {η : J → ℝ}

@[simps]
def lens (hη : ∀ j, 0 < η j) : Sound W where
  width k := (S (f.outer k)).width (f.inner k) * η (f.outer k)
  unit k := (S (f.outer k)).unit (f.inner k)
  width_pos _ := mul_pos (width_pos ..) (hη _)
  unit_pos _ := unit_pos ..

@[simps]
def lensMix (hη : ∀ j, 0 < η j) : Mix f S (lens f S hη) where
  stride := η
  par := η
  stride_pos := hη
  par_pos := hη
  width _ := rfl
  scale _ := mul_right_comm ..

end Sound

end OAI.NumberTheory.Langlands.LatticeModifications
