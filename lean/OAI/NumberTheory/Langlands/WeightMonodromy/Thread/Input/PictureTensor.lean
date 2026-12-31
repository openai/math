module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Plate
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorAPI
import OAI.NumberTheory.Langlands.SensorTransform
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PaintProof
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Tensor and gate transformations for pictures

By `PictureAPI`, pictures with good data have convergent presentations
in terms of canonical sensor panels. This property lets us transform
them without asking for freshness of the new, transformed data.
-/

public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Input

open Langlands

open MT Analysis.Langlands.Square Plate _root_.Filter Topology Langlands.EN
open Langlands.Bose (Body)

variable [PictureAPI] {K : Type} [Field K] {T : Thermal K}
  {G : Geo finiteKit} (C : Input T G)
  {ι : Type} [Fintype ι] {L : Lab finiteKit}
  {q : ℕ} {b : ι → ℝ} {y : T.Tag → ι → L → K}

attribute [local irreducible] picture

lemma tendsto_picture {P : ℕ → Plate ι} {p : Plate ι}
    (hy : T.Fresh q y) (hp : Good q b p) (h : Develop q b P p) :
    Tendsto (fun n => C.picture L (P n).tap (P n).ink y) atTop
      (𝓝 (C.picture L p.tap p.ink y)) :=
  C.pictureLaw.tends L hy hp.ht (fun n => (h.good n).ht) h.tb h.tc
    (fun i => ⟨_,interval_narrow q (b i), hp.hg i, fun n => (h.good n).hg i⟩) h.gb h.gc

lemma warm_show {p : Plate ι} {t : ℝ} {B : Body} {f}
    (hy : T.Fresh q y) (hp : Good q b p) (h : Stock q b p t B f) :
    warm (C.showPanel (T.sensor L B f y)) (-t) = C.picture L p.tap p.ink y := by
  rw [← C.pictureLaw.realized L hy hp.ht h.tap (fun i => ⟨_,h.valid i⟩) h.ink, warm_neg]

section

variable {A B : Lab finiteKit} {p : Profile} {κ : Type} [Fintype κ]

@[expose] noncomputable def render (T : Thermal K) (L : Lab finiteKit) (p : Profile)
    (g : ι → Image) (y : T.Tag → ι → L → K) (n : ℕ) : Panel T L :=
  T.sensor L (sketch p n) (fun i => paint (g i) n) y

structure Viewed (L : Lab finiteKit) (p : Profile) (g : ι → Image)
    (y : T.Tag → ι → L → K) (x : State G L) : Prop where
  ok (n : ℕ) : (render T L p g y n).Valid C.M
  tends : Tendsto (fun n : ℕ => warm (C.showPanel (render T L p g y n)) (-(n:ℝ)))
    atTop (𝓝 x)

omit [PictureAPI] in
lemma Viewed.eq {C : Input T G} {g} {x} (h : C.Viewed L p g y x) :
    C.picture L p g y = x := by
  rw [picture]
  exact h.tends.limUnder_eq

variable [SensorAPI]

lemma viewed {g : ι → Image}
    (hy : T.Fresh q y) (hp : IsTap p)
    (hg : ∀ i, ∃ I, Narrow (Real.log q) I ∧ Mask (g i) I) :
    C.Viewed L p g y (C.picture L p g y) := by
  choose I hn hm using hg
  choose b hb using fun i => interval_exists (hn i)
  have h : Good q b ⟨p,g⟩ := ⟨hp,fun i => (hm i).widen (hb i)⟩
  have ha := h.approx hy.q_pos
  constructor
  · exact fun n => C.M.sensorLaw.valid L hy _
      (fun i => ⟨_, (h.stock hy.q_pos n).valid i⟩)
  · exact (C.tendsto_picture hy h ha).congr fun n =>
      (C.warm_show hy (ha.good n) (h.stock hy.q_pos n)).symm

variable {C}

lemma Viewed.gate {g} {x} (h : C.Viewed L p g y x) (e : L.Gate B) :
    C.Viewed B p g (fun t i => y t i ∘ e.symm) (push e x) := by
  have hr (n) : render T B p g (fun t i => y t i ∘ e.symm) n =
      (render T L p g y n).gate e :=
    (T.gate_sensor ..).symm
  constructor
  · intro n
    rw [hr]
    exact (C.M.sensorLaw.gate (h.ok n) e).1
  · refine (h.tends.pushState e).congr fun n => ?_
    rw [hr,C.pictureLaw.show_gate (h.ok n),push_warm]

lemma Viewed.prod {g} {k} {x} {x'} {z : T.Tag → κ → B → K}
    (h : C.Viewed L p g y x) (h' : C.Viewed B p k z x') :
    C.Viewed (L.prod B) p (Sum.elim g k)
      (fun t => Sum.elim (fun i => y t i ∘ Prod.fst) (fun j => z t j ∘ Prod.snd))
      (x ⊗ₑ x') := by
  have hr (n) : render T (L.prod B) p (Sum.elim g k)
      (fun t => Sum.elim (fun i => y t i ∘ Prod.fst) (fun j => z t j ∘ Prod.snd)) n =
      (render T L p g y n).prod (render T B p k z n) := by
    unfold render
    rw [T.prod_sensor]
    congr 1
    funext i
    cases i <;> rfl
  constructor
  · intro n
    rw [hr]
    exact (C.M.sensorLaw.prod (h.ok n) (h'.ok n)).1
  · refine (h.tends.tens h'.tends).congr fun n => ?_
    rw [hr,C.pictureLaw.show_prod (h.ok n) (h'.ok n),warm_tens]

end

variable {p : Profile} {κ : Type} [Fintype κ]

omit [PictureAPI] in
/-- Drop slots with zero upgrades; no freshness required. -/
lemma picture_insert (g : ι → Image) (k : κ → Image) (y : T.Tag → ι → L → K)
    (z : T.Tag → κ → L → K) (e : ι → κ) (he : e.Injective)
    (hf : ∀ i, g i = k (e i)) (hy : ∀ t i, y t i = z t (e i))
    (h0 : ∀ j, j ∉ Set.range e → k j = 0) :
    C.picture L p g y = C.picture L p k z := by
  unfold picture
  congr 1
  funext n
  congr 2
  apply T.sensor_insert _ _ _ _ _ _ e he _ hy
  · intro j hj
    rw [h0 j hj, paint_zero]
  · intro i
    rw [hf]

variable [SensorAPI] {A B : Lab finiteKit}

lemma push_picture {g}
    (hy : T.Fresh q y) (hp : IsTap p)
    (hg : ∀ i, ∃ I, Narrow (Real.log q) I ∧ Mask (g i) I)
    (e : L.Gate B) :
    push e (C.picture L p g y) =
      C.picture B p g (fun t i => y t i ∘ e.symm) :=
  ((C.viewed hy hp hg).gate e).eq.symm

/-- Tensor two pictures with common baseline. No joint freshness assumption.
Indexing: let `r` reindex the slots of both images together; `w` is the whole image. -/
lemma tensor_picture {χ : Type} [Fintype χ] (e : L.Gate (A.prod B)) (r : ι ⊕ κ ≃ χ)
    {q' : ℕ} {w : χ → Image}
    {a : T.Tag → ι → A → K} {b : T.Tag → κ → B → K} {z : T.Tag → χ → L → K}
    (ha : T.Fresh q a) (hb : T.Fresh q' b)
    (hp : IsTap p)
    (hw : ∀ i, ∃ I, Narrow (Real.log q) I ∧ Mask (w (r (.inl i))) I)
    (hw' : ∀ j, ∃ I, Narrow (Real.log q') I ∧ Mask (w (r (.inr j))) I)
    (h₁ : ∀ t i l, z t (r (.inl i)) l = a t i (e l).1)
    (h₂ : ∀ t j l, z t (r (.inr j)) l = b t j (e l).2) :
    push e (C.picture L p w z) =
      C.picture A p (fun i => w (r (.inl i))) a ⊗ₑ
      C.picture B p (fun j => w (r (.inr j))) b := by
  let g := fun i => w (r (.inl i))
  let k := fun j => w (r (.inr j))
  have he := (((C.viewed (g := g) ha hp hw).prod
    (C.viewed (g := k) hb hp hw')).gate e.symm).eq
  apply (isometry_push e.symm).injective
  rw [← he]
  simp only [push_symm_push]
  refine (C.picture_insert _ _ _ _ r r.injective ?_ ?_ ?_).symm
  · rintro (i|j) <;> rfl
  · rintro t (i|j)
    · exact funext fun l => (h₁ t i l).symm
    · exact funext fun l => (h₂ t j l).symm
  · intro _ h
    exact (h (r.surjective _)).elim

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Input
