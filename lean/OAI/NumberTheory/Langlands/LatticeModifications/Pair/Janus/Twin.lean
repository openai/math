module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus.Rotor
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PlotAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.BatchDeal
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus.Rotor.Coupler
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectPipe

noncomputable section

/-!
# Twins with joint active seed

Janus bridge, keeping track of the two index lists *and* seed transport of pocket arrows.
The latter agreement is what lets us change both gauges across a port.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus

open CategoryTheory.Langlands

open scoped Ac
open ActionA

section

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall S} {y : Hall S} {z : Hall S} {M : Type}
  {D : Deal x y M} {D₀ : Deal z y M} {a : Arch x.toHouse z.toHouse}

-- As in Arch.Holds.batchR: keep the index.
open Arch in
lemma connectRight [TensorExact S]
    (ex : x.real.Exact) (ez : z.real.Exact) (ec : a.coeff.Exact)
    {i k} (h : Connect D D₀ a i k) :
    Connect D.batchR D₀.batchR a i k := by
  obtain ⟨c, m⟩ := h
  refine ⟨c, fun b ω B hB => ?_⟩
  cases b with
  | unit j => exact m j ω B hB
  | sum f =>
    change a.Match c (amp B (meet _)) (amp B (meet _))
    rw [amp_meet, amp_meet]
    refine match_meet ex ez ec fun j => ?_
    rw [← pull_amp, ← pull_amp]
    exact (m _ ω B hB).pull ex ez ec _

variable {b : Booth z} (ix : b.shape.Label → x.ix)
  (h : ∀ i, Connect D D₀ a (ix i) (b.idx i))

/-- As in Janus.land, the actual port, not just existence. -/
def dock : Port x b.here :=
  ⟨a.send, a.seed, ix, fun _ => a.coeff, fun i => (h i).choose⟩

lemma dock_good (g : a.Good) : (dock ix h).Good :=
  ⟨fun _ => g.scale, g.shift⟩

lemma dock_link (i j Ω B) (hB : len S B = 1) :
    (dock ix h).link D i j Ω B = echo D₀ b i j Ω B := by
  have e := (h i).choose_spec j Ω B hB
  let T := B ⊗ₒ y.wire j
  let k := z.atom (b.idx i)
  let c := (h i).choose
  have q : (a.run c T).hom = (a.chart c T).hom ≫ₐ (k.run T).hom := by
    change _ = (_ ≫ₐ (k.run T).inv) ≫ₐ _
    rw [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  rw [Arch.Match] at e
  change (a.run c T).hom.push (a.coeff.sub (x.real.sub (amp B (D.ker (ix i) j Ω)))) = _
  rw [e, q, Mor.seq_push, (a.chart _ _).hom_epic.push_pull]
  rfl

end

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  {F : AF S E} {A : Active F}
  {T : Store.{0}} {d : Stored T A} {r : T.Region}
  {y : ActionA E S} {z : (regular S).ModData y F}
  {X Y Z : TriCat.{0}} {I J : Type*}
  {u : Album F X I} {v : Album F Y J}
  {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
  {b : Budget} {price : Price Z}
  {f : AF X.ac Z.ac} {g : AF Y.ac Z.ac}
  {E' : Ac.{0}} [Abel E'] [Measured E'] {e : AF E E'}

public theorem twinBridge [TensorExact S]
    (m : u.SetUp z d r) (n : v.SetUp z d r)
    (a : u.Band p) (priceOld : Price X)
    {t : p.Point → J}
    {δ : ∀ x, IsoA (u.wire (a.tile x)) (v.wire (t x))}
    (shiftF : Shift f) (shiftG : Shift g) (scale : e.Scales 1)
    (lights : TwinLights u v a.tile t f g e b price (fun x => F.iso (δ x)))
    {y₀ : Hall S} {M : Type}
    {D : Deal m.hall y₀ M} {D' : Deal n.hall y₀ M}
    (rule : ∀ x j Ω, D'.ker (t x) j Ω =
      ((δ x).inv ▷ₐ y₀.wire j).pull (D.ker (a.tile x) j Ω))
    {w : Z → ℝ}
    (bounded : IsCharge w ∧ ∃ C, ∀ U, |w U| ≤ C * price.mass U) :
    ∃ (h : Landing S) (i : Port m.hall.batch h) (j : Port n.hall.batch h) (w' : h.cat → ℝ),
      Overlap D'.batch D.batch (m.booth a b priceOld) j i ∧
      h.Bounded w' ∧
      (∀ x, w' (i.obj x) = w (Z.unpack (f (X.pack x)))) ∧
      (∀ x, w' (j.obj x) = w (Z.unpack (g (Y.pack x)))) ∧
      (∀ {A B} (ϕ : Mor (Pocket.passive d r A) (Pocket.passive d r B)),
        (j.seed.app A).inv ≫ₐ j.send.map (n.stage.cast.map ϕ) ≫ₐ (j.seed.app B).hom =
          (i.seed.app A).inv ≫ₐ i.send.map (m.stage.cast.map ϕ) ≫ₐ (i.seed.app B).hom) ∧
      (∀ l, ∃ k, j.idx l = Batch.sum (t ∘ p.entry b k)) := by
  -- Janus.bridge via docks on exactly the two chosen panel lists.
  obtain ⟨ρ⟩ := rotor_exists m n shiftF shiftG lights
  let D₀ := ρ.deal D
  let booth := ρ.mosaic.booth b price
  let ix := (m.booth a b priceOld).idx
  let iy : booth.shape.Label → n.hall.batch.ix := fun k => Batch.sum (t ∘ p.entry b k)

  have left k : Connect D.batch D₀.batch ρ.left (ix k) (booth.idx k) :=
    ρ.left_batch D scale.exact (p.entry b k)
  have step (x : p.Point) : Connect D' D₀ ρ.right (t x) x := by
    refine ⟨ρ.clasp x, fun j Ω B _ => ?_⟩
    erw [rule x j Ω, ← Arch.pull_amp_left]
    exact ρ.clasp_match x scale.exact _ _
  have right k : Connect D'.batch D₀.batch ρ.right (iy k) (booth.idx k) :=
    connect_sum _ _ _ n.shared.scale.exact (m.shared.scale.exact.seq scale.exact) scale.exact
      (fun _ => connectRight n.shared.scale.exact (m.shared.scale.exact.seq scale.exact)
        scale.exact (step _))

  refine ⟨booth.here, dock ix left, dock iy right, w, ?_, bounded, fun _ => rfl,
    fun _ => rfl, ?_, fun l => ⟨l, rfl⟩⟩
  · exact ⟨ρ.projects, dock_good _ _ ⟨scale, shiftG⟩, dock_good _ _ ⟨scale, shiftF⟩,
      fun l => ⟨l, rfl⟩, fun _ _ _ _ h =>
        (dock_link _ right _ _ _ _ h).trans (dock_link _ left _ _ _ _ h).symm⟩
  · intro A B ϕ
    change (ρ.seat.app _).hom ≫ₐ (n.stage.cast.seq g).map ϕ ≫ₐ (ρ.seat.app _).inv =
      aid _ ≫ₐ (m.stage.cast.seq f).map ϕ ≫ₐ aid _
    rw [Mor.aid_seq, Mor.seq_aid, ← Mor.seq_assoc, ← ρ.seat.natural, Mor.seq_assoc,
      IsoA.hom_inv, Mor.seq_aid]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus
