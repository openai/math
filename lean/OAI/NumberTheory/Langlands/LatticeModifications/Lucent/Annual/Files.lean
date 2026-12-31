module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Rack

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

universe u
namespace Annual
variable {I : Type u} {J : Type} {U : UFrame I} {V : UFrame J}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, Tau (C i)]
  [Serre.Available.{u}] {P : Depot J} {A : Annual U V P C}
  {x y : A.Pages} {a b : A.packed}

lemma Files.paints (h : A.Files x a) :
    A.mix.Paints (X := A.box) (fun j => rack _ (x j)) a := by
  choose raw hr using fun j r => (A.stripe j).exists_shows (x j r)
  exact (A.mix.blend_raw _ _ (.of_forall fun j => (shows_rack (hr j)).val)).trans
    (h raw (.of_forall hr))

lemma files (h : A.mix.Paints (X := A.box) (fun j => rack _ (x j)) a) : A.Files x a := by
  intro raw hr
  exact h.shows _ (hr.mono fun j hj => shows_rack hj)

lemma Files.unique (hx : A.Files x a) (hy : A.Files x b) : a = b :=
  hx.paints.unique hy.paints

lemma Files.sup (hx : A.Files x a) (hy : A.Files y b) :
    A.Files (fun j r => x j r ⊔ y j r) (a ⊔ b) :=
  files ((hx.paints.sup hy.paints).congr (.of_forall fun _ => (rack_sup ..).symm))

lemma Files.inf (hx : A.Files x a) (hy : A.Files y b) :
    A.Files (fun j r => x j r ⊓ y j r) (a ⊓ b) :=
  files ((hx.paints.inf hy.paints).congr (.of_forall fun _ => (rack_inf ..).symm))

lemma files_bot (A : Annual U V P C) : A.Files (fun _ _ => ⊥) ⊥ :=
  files (A.mix.paints_bot.congr (.of_forall fun _ => (rack_bot ..).symm))

lemma Files.lower (hx : A.Files x a) (t : ℝ) :
    A.Files (fun j r => lower (A.mix.stride j * t) (x j r)) (lower t a) :=
  files ((hx.paints.lower t).congr (.of_forall fun _ => (rack_lower ..).symm))

lemma Files.le (hx : A.Files x a) (hy : A.Files y b)
    (h : ∀ᶠ j in V.f, ∀ r, x j r ≤ y j r) : a ≤ b :=
  hx.paints.le hy.paints (h.mono fun _ hj => rack_mono _ hj)

lemma Files.eq (hx : A.Files x a) (hy : A.Files y b)
    (h : ∀ᶠ j in V.f, ∀ r, x j r = y j r) : a = b :=
  le_antisymm (hx.le hy (h.mono fun _ hj r => (hj r).le))
    (hy.le hx (h.mono fun _ hj r => (hj r).ge))

lemma Files.gap (hx : A.Files x a) (hy : A.Files y b) :
    Tendsto (fun j => ∑ r, gap (x j r) (y j r) / A.mix.par j) V.f (𝓝 (gap a b)) := by
  simpa only [gap_rack, Finset.sum_div] using! hx.paints.gap hy.paints

lemma Files.rank (hx : A.Files x a) :
    Tendsto (fun j => ∑ r, rk (x j r) / A.mix.par j) V.f (𝓝 (rk a)) := by
  simpa only [rank_rack, Finset.sum_div] using! hx.paints.rank

def mount (A : Annual U V P C) (x : A.Pages) : A.packed :=
  A.mix.portrait (X := A.box) (fun j => rack _ (x j))

lemma mounts {R : ℝ}
    (h : ∀ᶠ j in V.f, ∑ r, rk (x j r) / A.mix.par j ≤ R) : A.Files x (A.mount x) := by
  apply files
  apply A.mix.paints_portrait
  apply A.mix.paintable (M := R) (X := A.box)
  simpa only [rank_rack, Finset.sum_div] using h

lemma files_finsetSup {τ : Type*} (t : Finset τ) {d : τ → A.Pages} {f : τ → A.packed}
    (h : ∀ i, A.Files (d i) (f i)) :
    A.Files (fun j r => t.sup (fun i => d i j r)) (t.sup f) := by
  classical
  induction t using Finset.induction with
  | empty => simpa only [Finset.sup_empty] using A.files_bot
  | insert i t _ ih =>
    simp only [Finset.sup_insert]
    exact (h i).sup ih

end Annual

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
