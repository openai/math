module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesMix
public import OAI.NumberTheory.Langlands.LatticeModifications.Shaft

/-!
# Combining pictures with a change of meter and zoom
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sound.Mix


open Filter
open scoped ENNReal Topology

universe u v
variable {I : Type u} {J : Type*} {K : Type u} {V : UFrame J} {U : UFrame I} {W : UFrame K}
  {f : Fuses V U W} {S : J → Sound U} {T : Sound W} (m : Mix f S T)
  {C : J → I → Ac.{v}} [∀ j i, Abel (C j i)] [∀ j i, Measured (C j i)]
  [Serre.Available.{max u v}] [∀ j i, Tau (C j i)]
  {X : ∀ j i, C j i}

/-- The mixture represents the given final picture. -/
def Paints (x : ∀ j, (S j).Pic (X j)) (a : T.Pic (fun k => X (f.outer k) (f.inner k))) : Prop :=
  m.blend (fun j => (x j).val) = a.val

variable {m}
  {x y : ∀ j, (S j).Pic (X j)} {a b : T.Pic (fun k => X (f.outer k) (f.inner k))}

lemma Paints.unique (hx : m.Paints x a) (hy : m.Paints x b) : a = b :=
  Snapshot.ext (hx.symm.trans hy)

lemma Paints.sup (hx : m.Paints x a) (hy : m.Paints y b) :
    m.Paints (fun j => x j ⊔ y j) (a ⊔ b) := by
  unfold Paints at *
  simp only [Snapshot.val_sup, blend_sup, hx, hy]

lemma Paints.inf (hx : m.Paints x a) (hy : m.Paints y b) :
    m.Paints (fun j => x j ⊓ y j) (a ⊓ b) := by
  unfold Paints at *
  simp only [Snapshot.val_inf, blend_inf, hx, hy]

lemma paints_bot (m : Mix f S T) : m.Paints (X := X) (fun _ => ⊥) ⊥ :=
  m.blend_bot

lemma Paints.le (hx : m.Paints x a) (hy : m.Paints y b)
    (h : ∀ᶠ j in V.f, x j ≤ y j) : a ≤ b := by
  rw [← Snapshot.val_le, ← hx, ← hy]
  exact m.blend_mono h

lemma Paints.congr (hx : m.Paints x a) (h : ∀ᶠ j in V.f, x j = y j) :
    m.Paints y a :=
  (m.blend_congr (h.mono (fun _ h => congrArg Snapshot.val h.symm))).trans hx

lemma Paints.lower (hx : m.Paints x a) (t : ℝ) :
    m.Paints (fun j => lower (m.stride j * t) (x j)) (lower t a) := by
  unfold Paints at *
  simp_rw [Snapshot.val_lower, blend_push_op, hx]

lemma Paints.film (hx : m.Paints x a) (t : ℝ) :
    m.Paints (fun j => (x j).film (m.stride j * t)) (a.film t) := by
  unfold Paints at *
  simp_rw [Snapshot.val_film, ← Mor.pull_bot, blend_inf, blend_pull_op, blend_bot, hx]

lemma Paints.rank (hx : m.Paints x a) :
    Tendsto (fun j => rk (x j) / m.par j) V.f (𝓝 (rk a)) := by
  have h := m.blend_sb (fun j => (x j).val)
  rw [hx] at h
  simp_rw [Snapshot.rk_eq]
  simpa only [Function.comp_def, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (m.par_pos _).le] using (ENNReal.tendsto_toReal a.lt.ne).comp h

lemma Paints.gap (hx : m.Paints x a) (hy : m.Paints y b) :
    Tendsto (fun j => gap (x j) (y j) / m.par j) V.f (𝓝 (gap a b)) := by
  simpa only [Langlands.gap, sub_div] using hx.rank.sub (hx.inf hy).rank

lemma Paints.clip (hx : m.Paints x a) (hy : m.Paints y b) (t : ℝ) :
    Tendsto (fun j => clip (x j) (y j) (m.stride j * t) / m.par j)
      V.f (𝓝 (clip a b t)) := by
  simpa only [_root_.OAI.NumberTheory.Langlands.LatticeModifications.clip, sub_div] using (hx.gap hy).sub ((hx.lower t).gap hy)

variable (m) (x)

lemma paintable {M : ℝ} (h : ∀ᶠ j in V.f, rk (x j) / m.par j ≤ M) :
    ∃ a, m.Paints x a := by
  refine ⟨⟨_, ?_⟩, rfl⟩
  refine lt_of_le_of_lt (le_of_tendsto (m.blend_sb (fun j => (x j).val)) ?_)
    (ENNReal.ofReal_lt_top (r := M))
  filter_upwards [h] with j hj
  simpa only [ENNReal.ofReal_div_of_pos (m.par_pos j), Snapshot.rk_eq,
    ENNReal.ofReal_toReal (x j).lt.ne] using (ENNReal.ofReal_le_ofReal hj)

lemma paintable_of_rank {r : ℝ}
    (h : Tendsto (fun j => rk (x j) / m.par j) V.f (𝓝 r)) :
    ∃ a, m.Paints x a :=
  m.paintable x (h.eventually (ge_mem_nhds (lt_add_one r)))

open Classical in
/-- Combined picture, when paintable. -/
def portrait :=
  if h : ∃ a, m.Paints x a then h.choose else ⊥

lemma paints_portrait (h : ∃ a, m.Paints x a) :
    m.Paints x (m.portrait x) := by
  rw [portrait, dite_eq_left h]
  exact h.choose_spec

variable {m x}

lemma Paints.portrait (hx : m.Paints x a) : m.portrait x = a :=
  (m.paints_portrait x ⟨_, hx⟩).unique hx

lemma Paints.shows (hx : m.Paints x a) (raw : ∀ j i, Sb (X j i))
    (h : ∀ᶠ j in V.f, (S j).Shows (raw j) (x j)) :
    T.Shows (fun k => raw (f.outer k) (f.inner k)) a :=
  (m.blend_raw _ _ h).symm.trans hx

end OAI.NumberTheory.Langlands.LatticeModifications.Sound.Mix
