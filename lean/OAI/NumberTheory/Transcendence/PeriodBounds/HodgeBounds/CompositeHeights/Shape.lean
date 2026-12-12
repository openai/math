module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Env
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Still
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ScalarChange

/-!
# Shape and descent of gates

Knot shape facts via `Jet.gate_map` and Eval. Field descent via
motion + rigidity field descent for each Reed, plus finiteness.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open VolumeComparison Puiseux MarkedSystems PuiseuxBounds

variable {A G U : Type} [CommRing A] [Group G] [Fintype U] [DecidableEq U]
variable {D : PuncturedLineData A} {F : Torsor D.B G}
variable {m : Option (Sheet A)}

section Eval

/-- Reading the elementary step at a pair of Reed evaluations. -/
public lemma eval_step [Fintype G]
    {c c' : A} {b : A →+* qbar} {u u' : Polynomial qbar} {e : ℕ+}
    {p : Reed m D c b F u e} {q : Reed m D c' b F u' e}
    {σ : qbar →+* ℂ} {s z : ℂ} (hp : p.Safe σ s z) (hq : q.Safe σ s z)
    (kit : Jet.Kit D F) (ρ : G → Equiv.Perm U) (norm : Bool) (d l : ℕ) :
    AbsoluteM σ (fuse s z) (Jet.step D F kit HahnSeries.C ρ p.π q.π norm d l) ∧
    evalM σ (fuse s z) (Jet.step D F kit HahnSeries.C ρ p.π q.π norm d l) =
      Jet.step D F kit σ ρ hp.hear hq.hear norm d l := by
  let S := absoluteRing σ (fuse s z)
  let ev := evalRingHom σ (fuse s z)
  let ι := HahnSeries.C.codRestrict S (fun _ => absolute_C _)
  let p' := p.π.codRestrict S hp
  let q' := q.π.codRestrict S hq
  let g := Jet.step D F kit ι ρ p' q' norm d l
  have eg : g.map S.subtype = Jet.step D F kit HahnSeries.C ρ p.π q.π norm d l :=
    Jet.step_map ..
  rw [← eg]
  refine ⟨fun i j => (g i j).property, ?_⟩
  have evι : ev.comp ι = σ := RingHom.ext fun _ => eval_C _
  simpa only [evι] using! Jet.step_map D F kit ι ρ p' q' norm d l ev

end Eval

/-! ## Shape over subring -/

section Sub

variable {R : Type} [CommRing R]

public lemma Knot.mem {P : Leaves R} {n : ℕ} {g : Matrix U U R}
    (h : Knot P n g) (S : Subring R)
    (hS : ∀ {X : Type} [Fintype X] [DecidableEq X] (y : Matrix X X R), P y → ∀ i j, y i j ∈ S) :
    ∀ i j, g i j ∈ S := by
  induction h with
  | seed h => exact hS _ h
  | perm e => intro i j; simp [Equiv.pmat]; split <;> simp
  | single => intro i j; rw [Matrix.single]; simp; split <;> simp
  | zero => intro i j; exact S.zero_mem
  | neg _ ih => exact fun i j => S.neg_mem (ih i j)
  | add _ _ ih ig => exact fun i j => S.add_mem (ih i j) (ig i j)
  | mul _ _ ih ig =>
    intro i j
    rw [Matrix.mul_apply]
    exact S.sum_mem fun k _ => S.mul_mem (ih i k) (ig k j)
  | kron _ _ ih ig => exact fun i j => S.mul_mem (ih i.1 j.1) (ig i.2 j.2)
  | reindex _ _ ih => exact fun _ _ => ih _ _

open PowerSeries

public lemma cut_mem (S : Subring R) {σ : qbar →+* R} {x : F →+* R} {δ : R}
    (hx : ∀ f, x f ∈ S) (hδ : δ ∈ S)
    (l : List (qbar × F)) (hl : ∀ p ∈ l, σ p.1 ∈ S) :
    Jet.cut D F σ x δ l ∈ (map S.subtype).range := by
  unfold Jet.cut Jet.price
  apply (map S.subtype).range.list_sum_mem
  simp only [List.mem_map, forall_exists_index, and_imp]
  rintro _ p hp rfl
  refine (map S.subtype).range.mul_mem ⟨C ⟨_, hl p hp⟩, map_C _ _⟩ ?_
  exact ⟨_, DFunLike.congr_fun
    (Jet.slide_map D F (x.codRestrict S hx) ⟨δ, hδ⟩ S.subtype) _⟩

private lemma gate_mem {V : Type} [Fintype V] [DecidableEq V] (S : Subring R)
    (d l : ℕ) {δ : R} (hδ : δ ∈ S) {a : Matrix V U R⟦X⟧} {b : Matrix U V R⟦X⟧}
    (ha : ∀ i j, a i j ∈ (map S.subtype).range)
    (hb : ∀ i j, b i j ∈ (map S.subtype).range) (i j) :
    Lift.gate d l δ a b i j ∈ S := by
  choose a' ha' using ha
  choose b' hb' using hb
  have h := Jet.gate_map d l ⟨_, hδ⟩ (Matrix.of a') (Matrix.of b') S.subtype
  have ha : (Matrix.of a').map (map S.subtype) = a := Matrix.ext ha'
  have hb : (Matrix.of b').map (map S.subtype) = b := Matrix.ext hb'
  rw [ha, hb] at h
  change Lift.gate d l (S.subtype ⟨_, hδ⟩) a b i j ∈ S
  rw [← h]
  exact (Lift.gate d l ⟨_, hδ⟩ (Matrix.of a') (Matrix.of b') i j).property

variable [Fintype G]

open Classical in
/-- Set of scalar weights occurring in a kit. -/
@[expose] public def weights (k : Jet.Kit D F) : Finset qbar :=
  Finset.univ.biUnion fun i => Finset.univ.biUnion fun g =>
    (((k.F i g ++ k.F' i g).map Prod.fst).toFinset)

public lemma step_mem (S : Subring R)
    (k : Jet.Kit D F) (σ : qbar →+* R) (ρ : G → Equiv.Perm U)
    (p q : F →+* R) (norm d l)
    (hk : ∀ x ∈ weights k, σ x ∈ S)
    (hp : ∀ f, p f ∈ S) (hq : ∀ f, q f ∈ S) (i j) :
    Jet.step D F k σ ρ p q norm d l i j ∈ S := by
  have h (i g) (w) (hw : w ∈ k.F i g ∨ w ∈ k.F' i g) : σ w.1 ∈ S := by
    apply hk
    simp only [weights, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_map, List.mem_append]
    exact ⟨i, g, w, hw, rfl⟩
  have hδ := S.sub_mem (hq (Jet.coord D F)) (hp (Jet.coord D F))
  have hδ' : (if norm then _ else 1) ∈ S := ite_mem.mpr ⟨fun _ => hδ, fun _ => S.one_mem⟩
  unfold Jet.step
  refine gate_mem S _ _ (ite_mem.mpr ⟨fun _ => S.one_mem, fun _ => hδ⟩) ?_ ?_ _ _
  · intro u v
    exact (map S.subtype).range.sum_mem fun g _ => ite_mem.mpr
      ⟨fun _ => cut_mem S hp hδ' _ fun w hw => h _ g w (.inr hw),
       fun _ => (map S.subtype).range.zero_mem⟩
  · intro u v
    exact (map S.subtype).range.sum_mem fun g _ => ite_mem.mpr
      ⟨fun _ => cut_mem S hq hδ' _ fun w hw => h _ g w (.inl hw),
       fun _ => (map S.subtype).range.zero_mem⟩

end Sub

/-! ## Number field -/

namespace Rig

open Filter

variable {I : Type} {B : I → Build A} (a : Rig B)

omit [CommRing A] in
public lemma finite_inside (V : I → Finset A) (i) : Finite {x // inside V i x} := by
  apply Finite.of_surjective
    (fun p : Option ↥(V i) =>
      (⟨p.map Subtype.val, by
        cases p with
        | none => trivial
        | some x => exact x.property⟩ : {x // inside V i x}))
  rintro ⟨_|x, hx⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨x, hx⟩, rfl⟩

public lemma knot_mem (V : I → Finset A) (S : Subring (Puiseux Bool qbar))
    (hw : ∀ j, ∀ z ∈ weights (a.W j).kit, HahnSeries.C z ∈ S)
    (hr : ∀ j x (r : a.Tip m j x), inside V (a.i j) x → ∀ f, r.π f ∈ S)
    {D n} {g : Matrix U U (Puiseux Bool qbar)}
    (h : Knot (a.Steps m V D) n g) :
    ∀ i j, g i j ∈ S := by
  refine h.mem S ?_
  intro X iX dX y hy
  cases hy with
  | step j ρ norm width hx hy p q =>
    exact step_mem S _ _ _ _ _ _ _ _ (hw j) (hr j _ p hx) (hr j _ q hy)

variable [Algebra ℚ A] [Algebra.Smooth ℚ A]

public lemma knot_still (L : MotionLaws A m) (hm : m = none)
    {V : I → Finset A} {D n} {g : Matrix U U (Puiseux Bool qbar)}
    (h : Knot (a.Steps m V D) n g) (i j) :
    Silent true (g i j) := by
  apply mem_still.mp
  exact a.knot_mem V (still qbar).toSubring
    (fun _ z _ => C_mem_still z)
    (fun _ _ r _ f => mem_still.mpr (r.mute_plane (L.still hm _) f)) h i j

private lemma reed_field (L : MotionLaws A m) (j x) (r : a.Tip m j x) :
    ∀ᶠ S : Finset qbar in atTop,
      ∀ K : IntermediateField ℚ qbar, (∀ z ∈ S, z ∈ K) → ∀ f n, (r.π f).coeff n ∈ K := by
  classical
  obtain ⟨E, hE, hr⟩ := r.nf (L.nf _)
  obtain ⟨T, hT⟩ : E.toSubalgebra.toSubmodule.FG := Module.Finite.iff_fg.mp hE
  filter_upwards [eventually_ge_atTop T] with S hS K hK f n
  have : E.toSubalgebra.toSubmodule ≤ K.toSubalgebra.toSubmodule := by
    rw [← hT, Submodule.span_le]
    exact fun z hz => hK z (hS hz)
  exact this (hr f n)

/-- Simultaneous number-field descent. -/
public lemma descent (L : MotionLaws A m) (V : I → Finset A) :
    ∃ S : Finset qbar,
      ∀ {K : Type} [Field K] [NumberField K] (φ : K →+* qbar), (∀ z ∈ S, z ∈ Set.range φ) →
        (∀ j x (r : a.Tip m j x), inside V (a.i j) x → ∀ f n, (r.π f).coeff n ∈ Set.range φ) ∧
        (∀ {X : Type} [Fintype X] [DecidableEq X] {D n} {g : Matrix X X (Puiseux Bool qbar)},
          Knot (a.Steps m V D) n g → OnM φ g) := by
  classical
  have hi := finite_inside V
  have ht j x : Finite (a.Tip m j x) := Reed.finite_reed
  have hw := eventually_all.mpr fun j => eventually_ge_atTop (weights (a.W j).kit)
  have hr := eventually_all.mpr fun j =>
    eventually_all.mpr fun x : {x // inside V (a.i j) x} =>
      eventually_all.mpr (a.reed_field L j x)
  obtain ⟨S, w, p⟩ := (hw.and hr).exists
  refine ⟨S, ?_⟩
  intro K iK nK φ hφ
  have hp j x (r : a.Tip m j x) (hx : inside V (a.i j) x) f n :
      (r.π f).coeff n ∈ Set.range φ :=
    p j ⟨x, hx⟩ r φ.toRatAlgHom.fieldRange hφ f n
  refine ⟨hp, ?_⟩
  intro X _ _ D n g h
  rw [onM_iff]
  refine a.knot_mem V (up φ).range ?_ ?_ h
  · intro j z hz
    obtain ⟨z, rfl⟩ := hφ z (w j hz)
    exact ⟨_, up_C ..⟩
  · exact fun j x r hx f => (mem_range_up_iff ..).mpr (hp j x r hx f)

end Rig

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
