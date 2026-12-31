module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab
public import OAI.NumberTheory.Langlands.DG.Cpx
public import OAI.NumberTheory.Langlands.DG.FullDom

/-!
# Presentation of a tester

Core definitions. Paper 4, `comparison-models`, Category of tests.
The associated stable test category localizes the dg category of complexes
of packets by imposing certain complexes as relations. We also carry the
rational parameters and multiplicities of packets, and fix a positive cone
to use for concentration and charts.

See other files for the localization and its properties.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG

/-- Presentation data for a tester. -/
structure Test (ι : Type) where
  Packet : Type
  [cat : SmallCategory Packet]
  [add : Preadditive Packet]
  [linear : Linear ℚ Packet]
  /-- Complexes to kill in the test category. -/
  rel : (cpx Packet).Obj → Prop
  /-- Parameters (widths, credits...). -/
  label : Packet → ι → ℚ
  /-- Multiplicity. -/
  rank : Packet → ℝ
  /-- Cone for concentration. -/
  cone : Lab ι

namespace Test

attribute [instance] cat add linear

variable {ι : Type} (S : Test ι)

/-- Dg category of complexes of packets. -/
abbrev Tw := cpx S.Packet

/-- Predicate contains a translate of the positive cone's preimage. -/
def Tail (p : S.Packet → Prop) : Prop :=
  ∃ x : ι → ℝ, ∀ a, S.cone.Pos (Lab.qr (S.label a) - x) → p a

/-- Restriction to a domain of packets. -/
@[instance_reducible] def restrict (p : S.Packet → Prop) : Test ι where
  Packet := FullDom p
  rel X := S.rel ((cpx.map (FullDom.inc p)).obj X)
  label a := S.label a.val
  rank a := S.rank a.val
  cone := S.cone

/-- A strict map on presentations. Does not need compatibility on labels/ranks. -/
structure Morphism {κ : Type} (T : Test κ) where
  f : S.Packet ⥤ T.Packet
  [add : f.Additive]
  preserves (X : S.Tw.Obj) : S.rel X → T.rel ((cpx.map f).obj X)

attribute [instance] Morphism.add

/-- Inclusion from a restricted tester. -/
@[instance_reducible] def inc (p : S.Packet → Prop) : (S.restrict p).Morphism S where
  f := FullDom.inc p
  add := inferInstanceAs (FullDom.inc p).Additive
  preserves _ h := h

@[instance_reducible] def Morphism.id : S.Morphism S where
  f := 𝟭 S.Packet
  preserves _ h := h

variable {κ κ' : Type} {S} {T : Test κ} {U : Test κ'}

@[instance_reducible] def Morphism.then (F : S.Morphism T) (G : T.Morphism U) :
    S.Morphism U where
  f := F.f ⋙ G.f
  preserves _ h := G.preserves _ (F.preserves _ h)

end Test

open Filter

theorem Lab.ray_eventually_above {ι : Type} (L : Lab ι) {v} (h : L.Pos v) (x : ι → ℝ) :
    ∀ᶠ t : ℝ in atTop, L.Pos (t • v - x) := by
  have lim : Tendsto (fun t : ℝ => v - t⁻¹ • x) atTop (nhds v) := by
    have a : Tendsto (fun t : ℝ => t⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    simpa using tendsto_const_nhds (x := v) |>.sub (a.smul_const x)
  filter_upwards [lim.eventually (L.isOpen.mem_nhds h), eventually_gt_atTop 0]
    with t (ht : L.Pos (v - t⁻¹ • x)) ht0
  simpa only [smul_sub, smul_inv_smul₀ ht0.ne'] using L.smul ht0 ht

namespace Test

variable {ι : Type} (S : Test ι)

theorem tail_pos (x : ι → ℝ) :
    S.Tail (fun a => S.cone.Pos (Lab.qr (S.label a) - x)) :=
  ⟨x, fun _ h => h⟩

theorem tail_true : S.Tail (fun _ => True) := ⟨0, fun _ _ => trivial⟩

variable {S} {p q : S.Packet → Prop}

theorem Tail.mono (hp : S.Tail p) (h : ∀ a, p a → q a) : S.Tail q :=
  hp.imp fun _ hx a ha => h a (hx a ha)

theorem Tail.and (hp : S.Tail p) (hq : S.Tail q) : S.Tail (fun a => p a ∧ q a) := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hq
  obtain ⟨v, hv⟩ := S.cone.exists_pos
  obtain ⟨t, tx, ty⟩ := ((S.cone.ray_eventually_above hv x).and
    (S.cone.ray_eventually_above hv y)).exists
  refine ⟨t • v, fun a ha => ⟨hx a ?_, hy a ?_⟩⟩
  · simpa only [sub_add_sub_cancel] using S.cone.add ha tx
  · simpa only [sub_add_sub_cancel] using S.cone.add ha ty

variable (S)

/-- Tail filter. -/
def high : Filter S.Packet where
  sets := {p | S.Tail p}
  univ_sets := S.tail_true
  sets_of_superset hp h := Tail.mono hp (fun _ e => h e)
  inter_sets := Tail.and

theorem eventually_high_iff : (∀ᶠ a in S.high, p a) ↔ S.Tail p := Iff.rfl

end Test

end OAI.NumberTheory.Langlands.LatticeModifications
