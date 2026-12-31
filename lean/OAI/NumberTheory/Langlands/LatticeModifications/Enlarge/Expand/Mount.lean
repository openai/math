module

public import Mathlib.Algebra.Group.Equiv.Defs
public import OAI.NumberTheory.Langlands.Stock.Pull
public import OAI.NumberTheory.Langlands.StorageTransport
public import OAI.NumberTheory.Langlands.WireSys.PullStrict
public import OAI.NumberTheory.Langlands.DensityExtension
public import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.GraphSquare

/-!
# Mounting a stock in another stock

Given normalizations and soundness of source,
an embedding on predicates can be realized
by an exact length-preserving functor. Moreover when working with
arrows between promoted wires, one can keep track of the target
coordinates (via `read`), even for whiskering.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand

open scoped Ac

/-! ## Change of coordinates for active arrows -/

section

variable {N C : Ac} {F G : AF N C} (i : AI F G) {X X' Y Y' : N}

/-- Change of coordinates between two naturally isomorphic interpretations of the wires. -/
def switch : Mor (F X) (F Y) ≃+ Mor (G X) (G Y) where
  toFun f := (i.app X).inv ≫ₐ f ≫ₐ (i.app Y).hom
  invFun g := (i.app X).hom ≫ₐ g ≫ₐ (i.app Y).inv
  left_inv _ := by
    simp only [Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid, IsoA.hom_inv_seq]
  right_inv _ := by
    simp only [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid, IsoA.inv_hom_seq]
  map_add' _ _ := by rw [Mor.add_seq, Mor.seq_add]

theorem switch_eq {f : Mor (F X) (F Y)} {g : Mor (G X) (G Y)}
    (h : f ≫ₐ (i.app Y).hom = (i.app X).hom ≫ₐ g) : switch i f = g := by
  change _ ≫ₐ f ≫ₐ _ = _
  rw [h, IsoA.inv_hom_seq]

theorem switch_seq {Z : N} (f : Mor (F X) (F Y)) (g : Mor (F Y) (F Z)) :
    switch i (f ≫ₐ g) = switch i f ≫ₐ switch i g := by
  change _ ≫ₐ (f ≫ₐ g) ≫ₐ _ = (_ ≫ₐ f ≫ₐ _) ≫ₐ _ ≫ₐ g ≫ₐ _
  simp only [Mor.seq_assoc, IsoA.hom_inv_seq]

theorem switch_map (f : Mor X Y) : switch i (F.map f) = G.map f :=
  switch_eq i (i.natural f)

variable [Tensor N] (A : Active G)

/-- Transport of active structure. -/
def adjust : Active F where
  wr f Y := (switch i).symm (A.wr (switch i f) Y)
  wr_seq _ _ _ := by
    apply (switch i).injective
    simp only [switch_seq, AddEquiv.apply_symm_apply, A.wr_seq]
  wr_add _ _ _ := by
    apply (switch i).injective
    rw [map_add, map_add]
    simp only [AddEquiv.apply_symm_apply, A.wr_add]
  wr_passive _ _ := by
    apply (switch i).injective
    rw [AddEquiv.apply_symm_apply, switch_map, switch_map, A.wr_passive]
  wr_natural _ _ := by
    apply (switch i).injective
    simp only [switch_seq, AddEquiv.apply_symm_apply, switch_map]
    exact A.wr_natural ..
  wr_unit _ := by
    apply (switch i).injective
    simp only [switch_seq, AddEquiv.apply_symm_apply, switch_map]
    exact A.wr_unit ..
  wr_assoc _ _ _ := by
    apply (switch i).injective
    simp only [switch_seq, AddEquiv.apply_symm_apply, switch_map]
    exact A.wr_assoc ..

theorem switch_wr (f : Mor (F X) (F X')) (Y : N) :
    switch i ((adjust i A).wr f Y) = A.wr (switch i f) Y :=
  (switch i).apply_symm_apply _

theorem switch_wl (X : N) (g : Mor (F Y) (F Y')) :
    switch i ((adjust i A).wl X g) = A.wl X (switch i g) := by
  simp only [Active.wl, switch_seq, switch_wr, switch_map]

theorem commute_adjust {f : Mor (F X) (F X')} {g : Mor (F Y) (F Y')} :
    (adjust i A).Commute f g ↔ A.Commute (switch i f) (switch i g) := by
  unfold Active.Commute
  rw [← (switch i).injective.eq_iff]
  simp only [switch_seq, switch_wr, switch_wl]

end

theorem switch_graph {C D E : Ac} [Abel D] [Abel E]
    {A : AF C D} {G : AF D E} {B : AF C E} (h : G.Exact) (i : AI (A.seq G) B)
    {X Y : C} (f : Mor (A X) (A Y)) :
    B.graphSb (switch i (G.map f)) =
      (i.app (bip X Y)).hom.push (G.sub (A.graphSb f)) := by
  have g : G.sub (A.graphSb f) = (A.seq G).graphSb (G.map f) := by
    rw [AF.graphSb_as_ker, h.sub_ker, AF.graphSb_as_ker, G.map_sub, G.map_seq]
    rfl
  rw [g]
  refine (i.hom.graphSb_eq _ _ (i.app X).hom_epic ?_).symm
  exact (i.app X).hom_inv_seq _

/-! ## Realizing an embedding -/

variable {N : Ac} [Tensor N] {S T : Store}

/-- A realization of the smaller stock in the larger. -/
structure Hoist (W : Stock N S) (V : Stock N T) where
  e : W.port.Emb V.port
  push : AF W.C V.C
  scales : push.Scales 1
  iso : AI (W.F.seq push) V.F
  cuts {X} (p : Sb (W.F X)) :
    (iso.app X).hom.push (push.sub p) = e.sb p

namespace Hoist

variable {W : Stock N S} {V : Stock N T} (M : Hoist W V) {X Y : N}

abbrev active : Active (W.F.seq M.push) := adjust M.iso V.A

/-- All arrows on the extended wires, in actual larger-stock coordinates. -/
abbrev read :
    Mor ((W.F.seq M.push) X) ((W.F.seq M.push) Y) ≃+ V.arr X Y :=
  switch M.iso

theorem arrow (f : W.arr X Y) : M.read (M.push.map f) = M.e.map f := by
  apply V.F.graphSb_inj.mp
  rw [read, switch_graph M.scales.exact M.iso, M.cuts, M.e.graph]

theorem push_wr (f : W.arr X Y) (Z : N) :
    M.push.map (W.A.wr f Z) = M.active.wr (M.push.map f) Z := by
  apply M.read.injective
  rw [M.arrow, M.e.map_wr]
  exact ((switch_wr M.iso V.A (M.push.map f) Z).trans
    (congrArg (fun g => V.A.wr g Z) (M.arrow f))).symm

/-- Change of wires, keeping the functor and comparison. -/
@[implicit_reducible] def pre {L D : Ac} [Tensor L] [Tensor D] {F : TFun N L}
    {V : Stock L T} (M : Hoist W (V.pull F)) (R : TFun D N) :
    Hoist (W.pull R) (V.pull (R.seq F)) where
  e := (WireSys.castEmb (V.sys.pull_seq R F).symm).comp (WireSys.Emb.pull M.e R)
  push := M.push
  scales := M.scales
  iso := M.iso.pre R.toAF
  cuts p := M.cuts p

theorem sound_pull {L : Ac} [Tensor L] {F : TFun N L}
    {V : Stock L T} [W.Sound] [V.Sound] (M : Hoist W (V.pull F)) :
    (V.pull F).Sound := by
  apply V.sound_pull
  intro r hr
  obtain ⟨X, h⟩ := Stock.Sound.avail (W := W) r hr
  exact ⟨X, (M.e.asSpec.rank_eq _).symm.trans h⟩

end Hoist

theorem hoist [HasDenseExtensions.{0}] {W : Stock N S} [W.Sound] {V : Stock N T}
    (unit : V.port.W = 1)
    (e : W.port.Emb V.port) :
    ∃ M : Hoist W V, M.e = e := by
  have dense : W.F.SubquotDense := by
    intro Y
    obtain ⟨X, ⟨j⟩⟩ := W.essSurj Y
    let i := IsoA.refl (W.F X)
    exact ⟨X, W.F X, i.hom, j.hom, i.hom_monic, j.hom_epic⟩
  obtain ⟨G, h, i, cuts⟩ := dense.exists_extension e.hom
  refine ⟨⟨e, G, ?_, i, cuts⟩, rfl⟩
  refine AF.scales_one_iff.mpr ⟨h, fun Y => ?_⟩
  obtain ⟨X, ⟨j⟩⟩ := W.essSurj Y
  calc
    _ = len V.C (V.F X) := Length.iso _ ((G.iso j).symm.trans (i.app X))
    _ = V.port.rank X := by rw [V.port.len_val, unit, one_mul]
    _ = W.rank X := (e.asSpec.rank_eq X).symm
    _ = len W.C Y := (W.len_eq X).symm.trans (Length.iso _ j)

/-- Realization also respecting moves and supports. -/
structure Mount (W : Stock N S) (V : Stock N T) (ρ : S.Hom T) extends Hoist W V where
  moves (m) {X} (p : Sb (W.F X)) :
    e.sb ((W.ctrl.run m).wireSb p) = (V.ctrl.run (ρ.move m)).wireSb (e.sb p)
  supports {X r} {p : Sb (W.F X)} :
    W.ctrl.Supports r p → V.ctrl.Supports (ρ.region r) (e.sb p)

namespace Mount

variable {W : Stock N S} {V : Stock N T} {ρ : S.Hom T} (M : Mount W V ρ) {X Y : N}

theorem supports_arrow {r} {f : W.arr X Y} (h : W.stored.Supports r f) :
    V.stored.Supports (ρ.region r) (M.read (M.push.map f)) := by
  rw [M.arrow]
  apply (V.ctrl.supports_graph_iff ..).mp
  rw [← M.e.graph]
  exact M.supports ((W.ctrl.supports_graph_iff ..).mpr h)

theorem moves_arrow (m) (f : W.arr X Y) :
    M.read (M.push.map (W.stored.move m f)) =
      V.stored.move (ρ.move m) (M.read (M.push.map f)) := by
  rw [M.arrow, M.arrow]
  apply V.F.graphSb_inj.mp
  rw [← M.e.graph, ← W.ctrl.move_graph, M.moves, M.e.graph, V.ctrl.move_graph]

/-- Change of wires, keeping the functor and comparison. -/
@[implicit_reducible] def pre {L D : Ac} [Tensor L] [Tensor D] {F : TFun N L}
    {V : Stock L T} (M : Mount W (V.pull F) ρ) (R : TFun D N) :
    Mount (W.pull R) (V.pull (R.seq F)) ρ where
  toHoist := M.toHoist.pre R
  moves m _ p := M.moves m p
  supports h := M.supports h

end Mount

theorem mount [HasDenseExtensions.{0}] {W : Stock N S} [W.Sound] {V : Stock N T}
    (unit : V.port.W = 1) {ρ : S.Hom T}
    (e : W.port.Emb V.port)
    (moves : ∀ (m) {X} (p : Sb (W.F X)),
      e.sb ((W.ctrl.run m).wireSb p) = (V.ctrl.run (ρ.move m)).wireSb (e.sb p))
    (supports : ∀ {X r} {p : Sb (W.F X)},
      W.ctrl.Supports r p → V.ctrl.Supports (ρ.region r) (e.sb p)) :
    ∃ M : Mount W V ρ, M.e = e := by
  obtain ⟨M, rfl⟩ := hoist unit e
  exact ⟨⟨M, moves, supports⟩, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand
