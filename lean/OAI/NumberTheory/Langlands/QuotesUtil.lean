module

public import OAI.NumberTheory.Langlands.DG.DMapH
public import OAI.NumberTheory.Langlands.BenchFare
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
public import OAI.NumberTheory.Langlands.DG.DMap.DMap
public import OAI.NumberTheory.Langlands.ScaleDef
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect
import OAI.NumberTheory.Langlands.Price.Scale

/-!
# Composition and extension of quotes
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open CategoryTheory DG
open _root_.Filter Topology


variable {ι κ μ : Type} {L : Lab ι} {M : Lab κ} {N : Lab μ} {z : ι → ℂ} {w : κ → ℂ} {v : μ → ℂ}
variable {r s : ℝ}

section

variable {C D E : TriCat} {P : L.Chart C} {Q : M.Chart D} {R : N.Chart E}

theorem _root_.OAI.NumberTheory.Langlands.Price.Display.fare {p : Price C} {q : Price D} {F : C ⥤ D}
    (h : p.Display q F) (X) : q.fare (F.obj X) = p.fare X := by
  exact Fare.ext (h.mass X) (h.charge X) (h.r · X)

namespace Chart.Quotes

theorem of_display {F : C ⥤ D} {d e : ℕ} (h : P.Bench d) (k : Q.Bench e)
    (hz : z ∈ L.tube) (hw : w ∈ M.tube)
    (f : (P.price z).Display (Q.price w) F) : P.Quotes Q F.obj z w 1 :=
  ⟨one_pos, fun X => by rw [h.fare_eq hz, k.fare_eq hw, f.fare, one_smul]⟩

variable {F : C → D} {G : D → E}

theorem cancel (g : Q.Quotes R G w v s)
    (f : P.Quotes R (G ∘ F) z v (r*s)) : P.Quotes Q F z w r := by
  refine ⟨pos_of_mul_pos_left f.pos g.pos.le, fun X => ?_⟩
  have e := f.fare X
  rw [Function.comp_apply, g.fare, mul_comm, mul_smul] at e
  rw [← inv_smul_smul₀ g.pos.ne' (Q.fare ..), e, inv_smul_smul₀ g.pos.ne']

theorem limit {d e : ℕ} (h : P.Bench d) (k : Q.Bench e)
    {I : Type*} {l : Filter I} [l.NeBot] {x : I → ι → ℂ} {y : I → κ → ℂ}
    (tx : Tendsto x l (𝓝[L.ctube] z)) (ty : Tendsto y l (𝓝[M.ctube] w))
    (f : ∀ᶠ i in l, P.Quotes Q F (x i) (y i) r) : P.Quotes Q F z w r := by
  refine ⟨f.exists.choose_spec.pos, fun X => ?_⟩
  have mz := L.closed_ctube.mem_of_tendsto (tx.mono_right nhdsWithin_le_nhds)
    (tx.eventually eventually_mem_nhdsWithin)
  have mw := M.closed_ctube.mem_of_tendsto (ty.mono_right nhdsWithin_le_nhds)
    (ty.eventually eventually_mem_nhdsWithin)
  exact tendsto_nhds_unique_of_eventuallyEq ((k.continuousOn_fare _ _ mw).tendsto.comp ty)
    (((h.continuousOn_fare _ _ mz).tendsto.comp tx).const_smul r)
    (f.mono fun _ a => a.fare X)

theorem extend {d e : ℕ} (h : P.Bench d) (k : Q.Bench e)
    {x : (μ → ℂ) → ι → ℂ} {y : (μ → ℂ) → κ → ℂ}
    (cx : Continuous x) (cy : Continuous y)
    (hx : Set.MapsTo x N.tube L.ctube) (hy : Set.MapsTo y N.tube M.ctube)
    (f : ∀ t ∈ N.tube, P.Quotes Q F (x t) (y t) r) (hv : v ∈ N.ctube) :
    P.Quotes Q F (x v) (y v) r := by
  have := neBot_tube hv
  exact limit h k ((cx.continuousAt).continuousWithinAt.tendsto_nhdsWithin hx)
    ((cy.continuousAt).continuousWithinAt.tendsto_nhdsWithin hy)
    (eventually_mem_nhdsWithin.mono f)

end Chart.Quotes
end

namespace Chart.Quotes

variable {C D E : DGCat.{0}} [Stable C] [Stable D] [Stable E]
  {P : L.Chart C.triCat} {Q : M.Chart D.triCat} {R : N.Chart E.triCat}

theorem mk_iff (F : Enh C D) : P.Quotes Q (DMap.mk F).obj z w r ↔ P.Quotes Q F.ob z w r :=
  ⟨fun f => f.iso fun _ => ⟨DMap.objMk ..⟩, fun f => f.iso fun _ => ⟨(DMap.objMk ..).symm⟩⟩

theorem arr (F : Strict C D) : P.Quotes Q F.arr.obj z w r ↔ P.Quotes Q F.obj z w r :=
  mk_iff F.enh

theorem identity (P : L.Chart C.triCat) (z) : P.Quotes P (DMap.obj (𝟙 C)) z z 1 :=
  (mk_iff C.eta).mpr (refl P z)

variable {F : C ⟶ D} {G : D ⟶ E}

theorem comp (f : P.Quotes Q F.obj z w r) (g : Q.Quotes R G.obj w v s) :
    P.Quotes R (F ≫ G).obj z v (r*s) :=
  (f.trans g).iso fun _ => ⟨(F.objComp G _).symm⟩

theorem cancel_comp (g : Q.Quotes R G.obj w v s) (f : P.Quotes R (F ≫ G).obj z v (r*s)) :
    P.Quotes Q F.obj z w r :=
  g.cancel (f.iso fun _ => ⟨F.objComp G _⟩)

end Chart.Quotes
end OAI.NumberTheory.Langlands.LatticeModifications.Lab

end

/-!
# Quotes and Shows
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open CategoryTheory DG


variable {C D : DGCat.{0}} [Stable C] [Stable D] {F : C ⟶ D} {r : ℝ}

theorem _root_.OAI.NumberTheory.Langlands.Price.fare_scale {A : TriCat} (p : Price A) (hr : 0 < r) (X) :
    (p.scale r 0).fare X = r • p.fare X := by
  refine Fare.ext (p.scale_mass hr 0 X) ?_ ?_
  · rw [Price.fare_Z, Fare.smul_Z, Price.fare_Z, p.scale_Z hr]
    simp
  · intro x
    rw [Price.fare_r, Fare.smul_r, Price.fare_r, p.scale_r hr]
    simp

theorem _root_.OAI.NumberTheory.Langlands.DG.DMap.Shows.fare {p : Price C.triCat} {q : Price D.triCat}
    (f : F.Shows p q r) (X) : q.fare (F.obj X) = r • p.fare X :=
  (f.display.fare X).trans (p.fare_scale f.pos X)

variable {ι κ : Type} {L : Lab ι} {M : Lab κ} {P : L.Chart C.triCat}
  {Q : M.Chart D.triCat} {z : ι → ℂ} {w : κ → ℂ} {d e : ℕ}

theorem Chart.Quotes.shows (f : P.Quotes Q F.obj z w r) (h : P.Bench d) (k : Q.Bench e)
    (hz : z ∈ L.tube) (hw : w ∈ M.tube) : F.Shows (P.price z) (Q.price w) r := by
  have s := f.strict h k hz hw F.exact
  exact ⟨f.pos, fun X => congrArg Fare.Z (f.open_fare h k hz hw X),
    fun _ _ t => by simpa using s.high t,
    fun _ _ t => by simpa using s.low t⟩

theorem _root_.OAI.NumberTheory.Langlands.DG.DMap.Shows.quotes (f : F.Shows (P.price z) (Q.price w) r)
    (h : P.Bench d) (k : Q.Bench e) (hz : z ∈ L.tube) (hw : w ∈ M.tube) :
    P.Quotes Q F.obj z w r :=
  ⟨f.pos, fun X => by rw [h.fare_eq hz, k.fare_eq hw]; exact f.fare X⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lab

end

/-!
# Transport of benchmarks by displays
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open CategoryTheory
open _root_.Filter Topology


namespace Chart

variable {ι : Type} {L M : Lab ι} {C D : TriCat} {P : L.Chart C} {Q : L.Chart D} {d : ℕ}

def over (P : L.Chart C) (M : Lab ι) : M.Chart C := ⟨P.price, P.χ⟩

def _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.over (A : Venue L) (M : Lab ι) : Venue M :=
  { C := A.C, P := A.P.over M }

theorem _root_.OAI.NumberTheory.Langlands.Price.Display.edist_lt {p p' : Price C} {q q' : Price D}
    {F : C ⥤ D} (h : p.Display q F) (h' : p'.Display q' F) {r}
    (d : edist q q' < r) : edist p p' < r := by
  obtain ⟨a,c,d⟩ := Price.edist_lt_iff.mp d
  exact Price.edist_lt_iff.mpr ⟨a, h.close h' c, d⟩

theorem _root_.OAI.NumberTheory.Langlands.Price.Display.tendsto_left {p : Price C} {q : Price D}
    {A : Type*} {p' : A → Price C} {q' : A → Price D} {l : Filter A}
    {F : C ⥤ D} (h : p.Display q F) (h' : ∀ᶠ i in l, (p' i).Display (q' i) F)
    (t : Tendsto q' l (𝓝 q)) : Tendsto p' l (𝓝 p) := by
  refine EMetric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [h', EMetric.tendsto_nhds.mp t ε e] with i g b using g.edist_lt h b

theorem Bench.pull (b : Q.Bench d) {F : C ⥤ D}
    (g : ∀ {z}, z ∈ L.tube → (P.price z).Display (Q.price z) F)
    (χ : ∀ X, P.χ X = Q.χ (F.obj X)) : P.Bench d where
  regular hz := (g hz).regular (b.regular hz)
  cont _ hz := (g hz).tendsto_left
    (eventually_mem_nhdsWithin.mono (fun _ h => g h)) (b.cont _ hz)
  degree X := χ X ▸ b.degree _
  charge hz X := by rw [← (g hz).charge, b.charge hz, χ]
  initial hz _ hy h X := by
    unfold line
    rw [χ, ← (g hz).charge, ← (g hz).mass]
    exact b.initial hz hy h _
  rise hz y hy X := by
    rw [← (g hz).fare, ← (g (add_mem_tube hz (show ic y ∈ L.ctube by simpa [mem_ctube]))).fare]
    exact b.rise hz hy _
  delta hz y hy t ht X := by
    rw [← (g hz).mass, ← (g (add_mem_tube hz (show ic y ∈ L.ctube by simpa [mem_ctube]))).mass]
    have w := g (add_mem_tube hz (show t • ic y ∈ L.ctube by
      simpa [mem_ctube] using hy.smul ht.1))
    rw [← w.mass]
    exact b.delta hz hy ht _

theorem _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab.ctube_subset (h : M.tube ⊆ L.tube) :
    M.ctube ⊆ L.ctube := by
  rw [← closure_tube, ← closure_tube]
  exact closure_mono h

theorem _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab.nn_subset (h : M.tube ⊆ L.tube) {y} (hy : M.NN y) :
    L.NN y := by
  simpa [mem_ctube] using ctube_subset h (show ic y ∈ M.ctube by simpa [mem_ctube])

theorem Bench.over (b : P.Bench d) (h : M.tube ⊆ L.tube) : (P.over M).Bench d where
  regular hz := b.regular (h hz)
  cont := b.cont.mono h
  degree := b.degree
  charge hz := b.charge (h hz)
  initial hz _ hy h' := b.initial (h hz) (nn_subset h hy) (nn_subset h h')
  rise hz _ hy := b.rise (h hz) (nn_subset h hy)
  delta hz _ hy _ ht := b.delta (h hz) (nn_subset h hy) ht

theorem Bench.fare_over (b : P.Bench d) (h : M.tube ⊆ L.tube) {z} (hz : z ∈ M.ctube) (X) :
    (P.over M).fare z X = P.fare z X := by
  have := neBot_tube hz
  exact tendsto_nhds_unique ((b.over h).tendsto_fare hz X)
    ((b.tendsto_fare (ctube_subset h hz) X).mono_left (nhdsWithin_mono _ h))

end Chart
end OAI.NumberTheory.Langlands.LatticeModifications.Lab

end
