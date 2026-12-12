module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SwitchCalculations
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.NormalizedTiles
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TotalVolume
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeComparison
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Holomorphic
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.UnitaryInvariance

/-!
# Shining generators

Adapts Conjecture.Template.Bin (including gem lemmas and Euclidean
calculations).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice TensorArrays Tensor Tensor.Flat
open GHZ (Tile Bin)
open Matrix hiding vec
open scoped Classical Kronecker

lemma AsWide.arch (f : ValuationType) : AsWide .arch f := fun _ h => h.pos

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p : Tile X} {q : Tile Y} {f : ValuationType}

lemma Shines.worth (h : Shines f p) : TileNormBounds f p := h (.id ℂ)

lemma voyage_rat (σ) (h : InMat ⊥ p.gen.mat) : voyage σ p = p := by
  have e : p.gen.mat.map σ = p.gen.mat := by
    ext i j
    exact (bot_le : ⊥ ≤ σ.eqLocusField (.id ℂ)) (h i j)
  cases p; cases ‹Gen X›; simp_all only [voyage]

lemma Gleam.shines (h : Gleam f p) : Shines f p := by
  intro σ
  rw [voyage_rat _ h.rat]
  exact h.toTileNormBounds

lemma TileNormBounds.wider {g} (h : TileNormBounds f p) (k : AsWide g f) : TileNormBounds g p :=
  ⟨h.eu,fun _ e => h.integral _ (e.trans k),fun _ e => h.vol _ (e.trans k)⟩

lemma sends_volume {q : Tile X} (o : Wheel) (h : SendsLow o.fire o.t p q) :
    o.vol p.gen ≤ o.vol q.gen := by
  rw [Wheel.vol_eq, Wheel.vol_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  obtain ⟨E,w,v⟩ := h
  induction o using Wheel.split with
  | arch b => simpa using! Gen.total_le_cost b w v.symm
  | frost _ b => simpa using! Gen.total_le_costₚ b w v.symm

lemma bid_lower (p q : Tile X) (b : Bin p.gen.portLayout q.gen.portLayout) (s : ℝ)
    (o : Wheel) [Nonempty X] :
    o.vol p.gen + p.pay ≤ bid p q b s o := by
  rw [← vol_paid]
  exact sends_volume (p := ⟨paid p _ _,0⟩) (q := ⟨ticker p q b _ _ _,0⟩) o
    ⟨_, low_transpose (low_probe b.injL b.localL), b.mul_inL ..⟩

lemma TileNormBounds.rows (hp : TileNormBounds f p) (e : Y ≃ X) : TileNormBounds f (p.rows e) where
  eu := by
    rw [Fintype.card_congr e, ← hp.eu, ← eu_comp_equiv (vec p.gen.mat) (e.prodCongr (.refl _))]
    rfl
  integral g k h _ _ := hp.integral g k h _ _
  vol b k := by
    change b.vol (p.gen.rows _ e.injective) + p.pay = 0
    rw [Wheel.vol_reindex, hp.vol b k]

lemma Shines.rows (hp : Shines f p) (e : Y ≃ X) : Shines f (p.rows e) :=
  fun σ => (hp σ).rows e

lemma Gleam.rows (hp : Gleam f p) (e : Y ≃ X) : Gleam f (p.rows e) :=
  ⟨hp.toTileNormBounds.rows e, hp.rat.submatrix _ _⟩

variable [Nonempty X] [Nonempty Y]

lemma TileNormBounds.prod (hp : TileNormBounds f p) (hq : TileNormBounds f q) : TileNormBounds f (p.prod q) where
  eu := by
    have h := (eu_comp_equiv (tmul (vec p.gen.mat) (vec q.gen.mat))
      (Equiv.prodProdProdComm ..)).trans (eu_tmul ..)
    rw [Fintype.card_prod, Nat.cast_mul, ← hp.eu, ← hq.eu, ← mul_pow, ← h]
    rfl
  integral g k h _ _ := by
    rw [show (p.prod q).gen.mat = p.gen.mat ⊗ₖ q.gen.mat from rfl,
      kroneckerMap_apply, map_mul]
    exact (mul_le_of_le_one_left (g.v.nonneg _) (hp.integral _ k h ..)).trans (hq.integral _ k h ..)
  vol b k := by
    change b.vol (p.gen.prod q.gen) + (p.pay + q.pay) = 0
    rw [Wheel.vol_prod, add_add_add_comm, hp.vol b k, hq.vol b k, add_zero]

lemma Gleam.prod (hp : Gleam f p) (hq : Gleam f q) : Gleam f (p.prod q) :=
  ⟨hp.toTileNormBounds.prod hq.toTileNormBounds, hp.rat.kron hq.rat⟩

omit [Fintype X] [Nonempty X] in
private lemma packed (m : PortLayout) {A B : Matrix X m.port ℂ} (h : A = B) {u v} {t : ℝ} :
    (⟨⟨m,A,u⟩,t⟩ : Tile X) = ⟨⟨m,B,v⟩,t⟩ := by subst h; rfl

omit [Nonempty X] [Nonempty Y] in
lemma voyage_prod (σ) (p : Tile X) (q : Tile Y) :
    voyage σ (p.prod q) = (voyage σ p).prod (voyage σ q) :=
  by
    refine packed _ ?_
    ext
    exact map_mul σ _ _

lemma Shines.prod (hp : Shines f p) (hq : Shines f q) : Shines f (p.prod q) :=
  fun σ => (voyage_prod σ p q).symm ▸ (hp σ).prod (hq σ)

lemma gleam_wire (f) (a : ℝ) : Gleam f (Tile.wire X a) where
  eu := (Tile.gem_wire _).eu
  integral g k l i j := by
    change g.v ((Gen.wire a X).mat i j) ≤ 1
    rw [Gen.wire_mat, one_apply]; split <;> simp
  vol b _ := by simp [Tile.wire, Wheel.vol_wire]
  rat := by
    change InMat ⊥ (Gen.wire a X).mat
    rw [Gen.wire_mat]; exact InMat.one

lemma gleam_copy {s : Finset ℝ} (ne : s.Nonempty)
    (supp : p.gen.portLayout.net.supp ⊆ s)
    (c : X → p.gen.portLayout.port)
    (sep : ∀ y ∈ s, ∀ i j, p.gen.portLayout.net.rel y (c i) (c j) → i = j)
    (e : ∀ i j, p.gen.mat i j = if c i = j then 1 else 0)
    (pay : p.pay = -(breadth ne * Real.log (Fintype.card X))) : Gleam f p where
  eu := by
    rw [eu_sq, Fintype.sum_prod_type]
    simp [vec,e,apply_ite (‖·‖),ite_pow]
  integral _ _ _ _ _ := by rw [e]; split <;> simp
  rat _ _ := by rw [e]; split <;> simp
  vol o _ := by
    let g (_ : X) := Gen.wire 0 Unit
    have ci : Function.Injective c := fun i j h =>
      sep _ ne.choose_spec i j (by rw [h])
    let t : Stamp (fun i => (g i).portLayout) := {
      portLayout := p.gen.portLayout
      ink i _ := c i
      loc _ _ _ _ _ := by rfl
      inj := by
        rintro ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩ h
        rw [show i = j from ci h] }
    let b := Equiv.sigmaUnique X (fun _ => Unit)
    have d : p.gen.rows b b.injective = t.stack g := by
      refine GHZ.gen_ext rfl (heq_of_eq (Matrix.ext ?_))
      rintro ⟨i,⟨⟩⟩ j
      change p.gen.mat i j = _
      rw [e]
      split
      · subst j
        rw [show c i = t.ink i () from rfl, t.stack_ink]
        simp [g, Gen.wire_mat]
      · rename_i h
        exact (t.stack_zero _ _ _ (fun ⟨_,e⟩ => h e)).symm
    have hs : t.AllAt s := ⟨ne,supp,fun _ hy _ _ _ _ => sep _ hy _ _⟩
    rw [← o.vol_reindex p.gen b,d,o.vol_stack g t hs,pay]
    simp [g, Wheel.vol_wire]

private lemma breadth_minmax {s : Finset ℝ} (ne : s.Nonempty) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (h : ∀ x ∈ s, a ≤ x ∧ x ≤ b) :
    breadth ne = (b-a)/2 := by
  rw [breadth,
    le_antisymm (h _ (s.max'_mem ne)).2 (s.le_max' _ hb),
    le_antisymm (s.min'_le _ ha) (h _ (s.min'_mem ne)).1]

lemma Taps.gleams (f : ValuationType) {a b : ℝ} (t : Taps a b) :
    Gleam f (t.tile X) := by
  refine gleam_copy t.palette_nonempty (t.supp_modem X) (fun x _ => x) ?_ ?_ ?_
  · intro y hy i j e
    obtain ⟨l,rfl⟩ := (t.mem_palette _).mp hy
    exact e l rfl
  · intro i j; rw [t.mat_tile]; split <;> rfl
  · rw [breadth_minmax _ t.a_mem_palette t.b_mem_palette (fun _ => t.bounds)]
    rfl

lemma gleam_curtain (f : ValuationType) {a b : ℝ} (hab : a ≤ b) :
    Gleam f (Tile.curtain X a b) := by
  refine gleam_copy (s := {a,b}) (by simp) ?_ (fun x => (x,x)) ?_ ?_ ?_
  · intro y hy
    rcases Layout.supp_prod _ _ hy with h|h
    · simp [show y = a from Layout.supp_atom _ _ h]
    · simp [show y = b from Layout.supp_atom _ _ h]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro y (h|h) i j e
    · exact e.1 h
    · exact e.2 h
  · intro i j
    rw [Tile.curtain_mat]
    split
    · next h => exact (ite_eq_left h.symm).symm
    · next h => exact (ite_eq_right (Ne.symm h)).symm
  · rw [breadth_minmax (a := a) (b := b) _ (by simp) (by simp) (by simpa)]
    rfl

omit [Nonempty X] in
open scoped Matrix.Norms.L2Operator in
lemma TileNormBounds.push [DecidableEq X] (h : TileNormBounds f p)
    (U : Matrix X X ℂ) (hu : U * Uᴴ = 1)
    (hn : ∀ [PadicSchanuel.LocalWeights.HasFullValueGroup] (k : DenseValueField), AsWide (.frost k) f → Spectrum.ValuedOrthonormalRows U) (hq) :
    TileNormBounds f (p.push U hq) where
  eu := by
    let D := p.gen.portLayout.port
    have b (V : Matrix X X ℂ) (hv : Vᴴ * V = 1) (A : Matrix X D ℂ) :
        ThermalPrice.eu (vec (V * A)) ≤ ThermalPrice.eu (vec A) := by
      have hop : Op V 1 := by
        rw [op_iff, ← sq_le_sq₀ (norm_nonneg V) zero_le_one, one_pow,
          pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self,hv]
        exact Matrix.l2_opNorm_one_le
      have e : vec (V * A) = (V ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ vec A := by
        ext ⟨x,d⟩
        rw [kronecker_one_mulVec]; rfl
      rw [e]
      simpa using hop.kronecker_one.2 (vec A)
    have r := mul_eq_one_comm.mp hu
    have hb := b Uᴴ (by rw [conjTranspose_conjTranspose,hu]) (U * p.gen.mat)
    rw [← Matrix.mul_assoc,r,Matrix.one_mul] at hb
    change ThermalPrice.eu (vec (U * p.gen.mat)) ^ 2 = _
    rw [le_antisymm (b U r _) hb,h.eu]
  integral g w z i j := by
    cases g with
    | arch => exact (z rfl).elim
    | frost k =>
      have old : PadicSchanuel.LocalWeights.EntrywiseNormBound p.gen.mat 1 := ⟨zero_le_one,h.integral _ w z⟩
      have n := (hn k w).op.mul old
      rw [one_mul] at n
      exact n.2 i j
  vol o w := by
    have e : o.vol (p.push U hq).gen = o.vol p.gen := by
      induction o using Wheel.split with
      | arch b => exact Gen.vol_of_unitary _ _ _ hu rfl b
      | frost k b => exact Gen.vol_of_unitaryₚ _ _ _ (hn k w) rfl b
    rw [e]
    exact h.vol _ w

namespace Table
variable {a : AddCommGroup X} (F : Table a)

omit [Nonempty X] in
lemma voyage_wing (σ : ℂ →+* ℂ) :
    ∃ G : Table a, F.wing.map σ = G.wing ∨ F.wing.map σ = -G.wing := by
  let G : Table a := of (fun x k => σ (F.χ k x)) (by simp)
    (by simp [AddChar.map_add_eq_mul])
    (fun _ _ h => F.χ.injective (DFunLike.ext _ _ fun i => σ.injective (h i)))
  refine ⟨G,?_⟩
  have e : σ (rt X)^2 = (rt X)^2 := by rw [← map_pow,pow_two,rt_sq,map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e | e
  · left
    ext; rw [Matrix.map_apply,wing_apply,map_div₀,e]; rfl
  · right
    ext; rw [Matrix.map_apply,wing_apply,map_div₀,e,div_neg]; rfl

omit [Nonempty X] in
lemma voyage_unitary [DecidableEq X] (σ : ℂ →+* ℂ) :
    F.wing.map σ * (F.wing.map σ)ᴴ = 1 := by
  obtain ⟨G,e|e⟩ := F.voyage_wing σ <;> simp [e]

omit [Nonempty X] in
lemma voyage_op [PadicSchanuel.LocalWeights.HasFullValueGroup] (k : DenseValueField) (h : (ValuationType.frost k).Allows (Fintype.card X))
    (σ : ℂ →+* ℂ) : PadicSchanuel.LocalWeights.EntrywiseNormBound (F.wing.map σ) 1 := by
  obtain ⟨G,e|e⟩ := F.voyage_wing σ
  · rw [e]; exact G.on_wing h
  · rw [e]
    exact ⟨zero_le_one,fun i j => by rw [Matrix.neg_apply,AbsoluteValue.map_neg]; exact (G.on_wing h).2 i j⟩

omit [Nonempty X] in
lemma voyage_fresh [PadicSchanuel.LocalWeights.HasFullValueGroup] (k : DenseValueField) (h : (ValuationType.frost k).Allows (Fintype.card X))
    (σ : ℂ →+* ℂ) : Spectrum.ValuedOrthonormalRows (F.wing.map σ) := by
  refine ⟨F.voyage_op k h σ,_, F.dual.voyage_op k h σ,?_⟩
  rw [← Matrix.map_mul,wing_dual,mul_conjTranspose,Matrix.map_one] <;> simp

end Table

omit [Nonempty X] [Nonempty Y] in
lemma voyage_push (σ) (p : Tile X) (U : Matrix Y X ℂ) (hu) :
    voyage σ (p.push U hu) =
      (voyage σ p).push (U.map σ) (surj_map hu σ) :=
  packed _ (Matrix.map_mul ..)

omit [Nonempty X] in
lemma Shines.turn (hp : Shines f p) {a : AddCommGroup X} (F : Table a)
    (hu) (h : f.Allows (Fintype.card X)) : Shines f (p.push F.wing hu) := by
  intro σ
  rw [voyage_push]
  exact (hp σ).push _ (F.voyage_unitary σ)
    (fun k w => F.voyage_fresh k (w _ h) σ) _

lemma gleam_triple (a : AddCommGroup X) (h : f.Allows (Fintype.card X))
    {u v : ℝ} (huv : u ≤ v) : Gleam f (triple a u v) where
  rat := field_triple _ _ _ _ _
  integral g w z x := by
    have d : g.v (Fintype.card X) = 1 := by cases g; exact (z rfl).elim; exact w _ h
    rintro ⟨_,_,_⟩
    rw [triple_mat]; split <;> simp [d]
  vol o w := by
    let F := Table.any a
    have q : Surj F.wing :=
      Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, F.mul_conjTranspose⟩
    obtain ⟨e,l,r⟩ := TileEquivalent.turn_curtain (t := o.t) F (w _ h) u v q
    rw [le_antisymm (sends_volume o r) (sends_volume o l), ← e]
    exact ((gleam_curtain f huv).shines.turn F q h).worth.vol o w
  eu := by
    rw [eu_sq, Fintype.sum_prod_type_right]
    change ∑ w : X × X × X, ∑ x,
      ‖if x = w.1 + (w.2.1 + w.2.2) then (Fintype.card X : ℂ)⁻¹ else 0‖ ^ 2 = _
    simp [apply_ite (‖·‖),ite_pow]
    field_simp

lemma gleam_pane (a : AddCommGroup X) (h : f.Allows (Fintype.card X)) (u v) :
    Gleam f (pane a u v) := by
  unfold pane
  split
  · exact gleam_curtain f ‹_›
  · exact gleam_triple _ h (le_of_not_ge ‹_›)

namespace Track
open Circuit ShiftedLattice
variable {ι : Type} {m : ValuedScale ι} {A B : Safe m} {x : Track A} {y : Track B}

lemma NormalizedTrack.prod (h : x.NormalizedTrack) (k : y.NormalizedTrack) : (x.prod y).NormalizedTrack :=
  fun i => (h i).prod (k i)

lemma NormalizedTrack.relabel (h : x.NormalizedTrack) (e : ∀ i, A i ≃ B i) : (x.relabel e).NormalizedTrack :=
  fun i => (h i).rows _

lemma NormalizedTrack.play (h : x.NormalizedTrack) (s : Screen m) : (s.play x).NormalizedTrack :=
  fun j => ⟨(h _).toTileNormBounds.wider (fun _ => s.allows),(h (s.atIndex j)).rat⟩

lemma NormalizedTrack.vol_lat [Hot] [PresentationLaws] (C : PriceSystem ι) {A : Safe C.mood} {x : Track A}
    (h : x.NormalizedTrack) : vol (x.lat C) = 0 := by
  rw [Track.vol_lat]
  simp [(h _).vol (C.wheel _) (.refl _)]

lemma NormalizedTrack.vol_showOn [Hot] [PresentationLaws] (h : x.NormalizedTrack) (s : Screen m) :
    vol (x.showOn s) = 0 :=
  (h.play s).vol_lat _

variable (A)
lemma lit_wire (b : ι → ℝ) (hb) : (wire A b hb).NormalizedTrack :=
  fun _ => gleam_wire ..

lemma lit_signed (a : ∀ i, AddCommGroup (A i))
    (h : ∀ i, m.fire.Allows (Fintype.card (A i))) (b t hb ht) :
    (signed A a b t hb ht).NormalizedTrack :=
  fun i => gleam_pane _ (h i) _ _

lemma lit_curtain {b t} (h : b ≤ t) (hb ht) : (curtain A b t hb ht).NormalizedTrack :=
  fun i => gleam_curtain _
    (mul_le_mul_of_nonneg_right (h i) (m.step_pos i).le)

lemma lit_shared {a b : ι → ℝ} (p : ∀ i, Taps (a i) (b i)) (ha hb hp) :
    (shared A p ha hb hp).NormalizedTrack :=
  fun _ => Taps.gleams ..

end Track
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
