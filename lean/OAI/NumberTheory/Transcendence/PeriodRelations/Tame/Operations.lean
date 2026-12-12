module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Frame
public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossS

/-!
# Operations on tame sections

More API: cross products, units, shifts, single cells. Also transporting
a section along variable paths in a stiff family.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Tame

open AlgebraicGeometry CategoryTheory Filter Set Topology
open Geo Betti
open scoped unitInterval

open Cell
open scoped MonoidalCategory

variable {B : Type} [SACoord B] {S : Scheme.{0}} {s : B → S.pt ℂ}
  {X Y : Cell (SFT S)} {γ : I → S.pt ℂ} {i j k : ℤ}

section Cross
variable {R : Type} [CommRing R]

lemma Linked.cross
    {x : X.HB (γ 0) R i} {x' : X.HB (γ 1) R i}
    {y : Y.HB (γ 0) R j} {y' : Y.HB (γ 1) R j}
    (hx : Linked X γ R i x x') (hy : Linked Y γ R j y y') (h : i+j=k) :
    Linked (X ⊗ Y) γ R k (crossB _ R h x y) (crossB _ R h x' y') := by
  obtain ⟨hc,z,rfl,rfl⟩ := hx
  obtain ⟨_,w,rfl,rfl⟩ := hy
  exact ⟨hc, crossS _ R h z w, natS_crossS .., natS_crossS ..⟩

lemma Sect.cross
    {x : ∀ b, X.HB (s b) R i} {y : ∀ b, Y.HB (s b) R j}
    (hx : Sect X s R i x) (hy : Sect Y s R j y) (h : i+j=k) :
    Sect (X ⊗ Y) s R k (fun b => crossB _ R h (x b) (y b)) := by
  filter_upwards [hx, hy] with p h₁ h₂
  exact h₁.cross h₂ h

end Cross

variable {R : Type} [Ring R]

lemma Linked.delta {x : X.HB (γ 0) R i} {x' : X.HB (γ 1) R i}
    (hx : Linked X γ R i x x') (f : X ⟶ Y) (h : i+1=j) :
    Linked (cone f) γ R j (δB _ R f h x) (δB _ R f h x') := by
  obtain ⟨hc,z,rfl,rfl⟩ := hx
  exact ⟨hc, δS _ R f h z, (δS_natS ..).symm, (δS_natS ..).symm⟩

lemma Sect.delta {x : ∀ b, X.HB (s b) R i}
    (hx : Sect X s R i x) (f : X ⟶ Y) (h : i+1=j) :
    Sect (cone f) s R j (fun b => δB _ R f h (x b)) :=
  Eventually.mono hx fun _ hp => hp.delta f h

lemma Linked.shift {x : (X.shift k).HB (γ 0) R i} {x' : (X.shift k).HB (γ 1) R i}
    (hx : Linked (X.shift k) γ R i x x') (h : k+j=i) :
    Linked X γ R j (X.shiftB _ R h x) (X.shiftB _ R h x') := by
  obtain ⟨hc,z,rfl,rfl⟩ := hx
  exact ⟨hc, X.shiftS _ R h z, (shiftS_natS ..).symm, (shiftS_natS ..).symm⟩

lemma Linked.unshift {x : X.HB (γ 0) R j} {x' : X.HB (γ 1) R j}
    (hx : Linked X γ R j x x') (h : k+j=i) :
    Linked (X.shift k) γ R i ((X.shiftB _ R h).symm x) ((X.shiftB _ R h).symm x') := by
  obtain ⟨hc,z,rfl,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := (X.shiftS _ R h).surjective z
  exact ⟨hc, w, (X.shiftB _ R h).eq_symm_apply.mpr (shiftS_natS ..),
    (X.shiftB _ R h).eq_symm_apply.mpr (shiftS_natS ..)⟩

lemma Sect.shift {x : ∀ b, (X.shift k).HB (s b) R i}
    (hx : Sect (X.shift k) s R i x) (h : k+j=i) :
    Sect X s R j (fun b => X.shiftB _ R h (x b)) :=
  Eventually.mono hx fun _ hp => hp.shift h

lemma Sect.unshift {x : ∀ b, X.HB (s b) R j}
    (hx : Sect X s R j x) (h : k+j=i) :
    Sect (X.shift k) s R i (fun b => (X.shiftB _ R h).symm (x b)) :=
  Eventually.mono hx fun _ hp => hp.unshift h

section Single

variable {D : Type} [TopologicalSpace D]

/-- The pulled-back family on the probe (as a total space). -/
abbrev Total (A : SFT S) (e : C(D, S.pt ℂ)) : Type :=
  (SFT.anProbe e).obj A

/-- Fiber inclusion in the pulled-back family. -/
def includeFiber (A : SFT S) (e : C(D, S.pt ℂ)) (d : D) :
    C(A.pt (e d), Total A e) :=
  ((Functor.whiskerLeft (SFT.anOver S) (SpaceOver.ev e d rfl)).app A).hom

lemma single_ev (A : SFT S) (e : C(D, S.pt ℂ)) (d : D)
    (z : (single A).probeB e R i) :
    singleB _ R i A ((single A).evB R i e d rfl z) =
      pullH R (includeFiber A e d) i (singleS _ R i A z) :=
  singleS_natS ..

lemma single_linked_iff (A : SFT S) (e : C(I, S.pt ℂ))
    (x : (single A).HB (e 0) R i) (y : (single A).HB (e 1) R i) :
    Linked (single A) e R i x y ↔
      ∃ z : cohom R (Total A e) i,
        pullH R (includeFiber A e 0) i z = singleB _ R i A x ∧
        pullH R (includeFiber A e 1) i z = singleB _ R i A y := by
  constructor
  · rintro ⟨_,z,rfl,rfl⟩
    exact ⟨_,(single_ev A e 0 z).symm,(single_ev A e 1 z).symm⟩
  · rintro ⟨z,h₀,h₁⟩
    obtain ⟨w,rfl⟩ := (singleS (SFT.anProbe e) R i A).surjective z
    exact ⟨e.continuous,w,
      (singleB _ R i A).injective ((single_ev A e 0 w).trans h₀),
      (singleB _ R i A).injective ((single_ev A e 1 w).trans h₁)⟩

lemma Linked.unit (h : Continuous γ) (r : R) :
    Linked (single (SFT.base S)) γ R 0 (unitB _ R r) (unitB _ R r) := by
  refine (single_linked_iff _ ⟨γ,h⟩ _ _).mpr ⟨constClass _ r, ?_, ?_⟩ <;>
    erw [singleB_unitB, pullH_constClass]

lemma Sect.unit [QBase S] (hs : SA ∅ s) (r : R) :
    Sect (single (SFT.base S)) s R 0 (fun _ => unitB _ R r) :=
  (eventually_continuous_comp hs).mono fun _ hp => Linked.unit hp r

end Single

section MovingPaths

variable {D : Type} [TopologicalSpace D] {e : C(D, S.pt ℂ)}

/-- Transport in a continuous family of paths over the interval respects
linkage along that interval, by the square probe. -/
lemma Linked.move (st : X.Stiff (SFT.anOver S) e)
    {a b : I → D} (p : ∀ t, Path (a t) (b t))
    (hc : Continuous (fun z : I × I => p z.1 z.2))
    {x : X.HB (e (a 0)) R i} {y : X.HB (e (a 1)) R i}
    (hx : Linked X (fun t => e (a t)) R i x y) :
    Linked X (fun t => e (b t)) R i
      (st.tr R i (.mk (p 0)) x) (st.tr R i (.mk (p 1)) y) := by
  let f : C(I × I, D) := ⟨_,hc⟩
  let g := e.comp f
  let edge (s : I) : C(I, I × I) := ⟨fun t => (t,s), by fun_prop⟩
  have left (t : I) : g (edge 0 t) = e (a t) := congrArg e (p t).source
  have right (t : I) : g (edge 1 t) = e (b t) := congrArg e (p t).target
  obtain ⟨z,rfl⟩ := (st.bijective R i f (0,0)
    (.prod (.interval _) (.interval _)) (left 0)).surjective x

  let L (t : I) := X.evB R i g _ (left t) z
  let U (t : I) := X.evB R i g _ (right t) z
  let A : C(I, D) := ⟨a, (f.comp (edge 0)).continuous.congr fun t => (p t).source⟩
  have eq : y = L 1 :=
    ((Linked.stiff_iff e st A (L 0) y).mp hx).symm.trans
      ((Linked.stiff_iff e st A (L 0) (L 1)).mp (Linked.probe g (edge 0) left z))
  have h (t : I) : st.tr R i (.mk (p t)) (L t) = U t :=
    st.tr_ev R i (p t) g ⟨fun s => (t,s), by fun_prop⟩ (fun _ => rfl) rfl rfl z
  exact eq.symm ▸ (h 0).symm ▸ (h 1).symm ▸ Linked.probe g (edge 1) right z

lemma Sect.move [Hardt] [SAObject ∅ B] [SACoord D] [SASpace ∅ D]
    (st : X.Stiff (SFT.anOver S) e)
    {u v : B → D} (p : ∀ b, Path (u b) (v b))
    (hp : SA ∅ (fun z : B × I => p z.1 z.2))
    {x : ∀ b, X.HB (e (u b)) R i} (hx : Sect X (fun b => e (u b)) R i x) :
    Sect X (fun b => e (v b)) R i (fun b => st.tr R i (.mk (p b)) (x b)) := by
  filter_upwards [hx, Hardt.joint (fun b => p b) hp (fun b => (p b).continuous)]
    with c h hc
  exact Linked.move st (fun t => p (c t)) hc h

/-- In a fixed semialgebraic family of paths in a stiff locus, the
transport matrix is a step function. -/
lemma BFrame.step_tr [Tameness] [QBase S] [SAObject ∅ B]
    [SACoord D] [SASpace ∅ D] {n : Type} [Fintype n] [DecidableEq n]
    (b : BFrame X i n) (st : X.Stiff (SFT.anOver S) e) (he : SA ∅ e)
    {u v : B → D} (p : ∀ b, Path (u b) (v b))
    (hp : SA ∅ (fun z : B × I => p z.1 z.2)) :
    Step (fun c => LinearMap.toMatrix (b.b (e (u c))) (b.b (e (v c)))
      (st.tr ℚ i (.mk (p c))).toLinearMap) := by
  have hu : SA ∅ u :=
    (hp.comp (f := fun c : B => (c,0)) (by sadef)).congr fun c => (p c).source
  have hv : SA ∅ v :=
    (hp.comp (f := fun c : B => (c,1)) (by sadef)).congr fun c => (p c).target
  refine Step.matrix fun k j => ?_
  simp only [LinearMap.toMatrix_apply]
  exact (b.step_repr (he.comp hv) ((b.sect_comp (he.comp hu) j).move st p hp)).map fun x => x k

end MovingPaths

section Rank

lemma Regular.pull (hx : Regular X γ) (hy : Regular Y γ) (f : X ⟶ Y)
    (R : Type) [Ring R] (i : ℤ) (x : Y.HB (γ 0) R i) :
    hx.tr R i (pullB _ R i f x) = pullB _ R i f (hy.tr R i x) :=
  hx.linked_iff.mp ((hy.linked x).pull f)

variable [Tameness] [QBase S] (f : X ⟶ Y) (R : Type) [Ring R] (i : ℤ)

lemma step_rank_pull :
    Step (fun s => Module.finrank R (pullB s R i f).range) := by
  filter_upwards [Tameness.regular X, Tameness.regular Y] with p h k
  have eq : (h.tr R i).toLinearMap.comp (pullB _ R i f) =
      (pullB _ R i f).comp (k.tr R i).toLinearMap :=
    LinearMap.ext (h.pull k f R i)
  have hr : ((pullB (p 0) R i f).range.map (h.tr R i).toLinearMap) =
      (pullB (p 1) R i f).range := by
    rw [← LinearMap.range_comp, eq, LinearEquiv.range_comp]
  rw [← hr]
  exact ((h.tr R i).submoduleMap _).finrank_eq

lemma step_injective_pull :
    Step (fun s => Function.Injective (pullB s R i f)) := by
  filter_upwards [Tameness.regular X, Tameness.regular Y] with p h k
  apply propext
  refine (k.tr R i).toEquiv.forall_congr fun x =>
    (k.tr R i).toEquiv.forall_congr fun y => imp_congr ?_ (k.tr R i).injective.eq_iff.symm
  dsimp
  rw [← h.pull k, ← h.pull k, (h.tr R i).injective.eq_iff]

lemma step_surjective_pull :
    Step (fun s => Function.Surjective (pullB s R i f)) := by
  filter_upwards [Tameness.regular X, Tameness.regular Y] with p h k
  apply propext
  refine (h.tr R i).toEquiv.forall_congr fun x =>
    (k.tr R i).toEquiv.exists_congr fun y => ?_
  dsimp
  rw [← h.pull k, (h.tr R i).injective.eq_iff]

lemma step_bijective_pull :
    Step (fun s => Function.Bijective (pullB s R i f)) :=
  (step_injective_pull f R i).map₂ (step_surjective_pull f R i) And

end Rank

end OAI.NumberTheory.Transcendence.PeriodRelations.Tame
