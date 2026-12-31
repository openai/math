module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Mobile
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ShadowFold
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.FoldBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns

/-! # Foldability from mergers -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open Cardinal

variable {k W : Type} [CommRing k] {P : Pool W} {M : Type} {m : M → Model k P}
  {B : Stage m} {ok : B.Fold → Prop}

theorem Merges.store (h : B.Merges ok) (I : Finset P.I) (s : Set B.Chart) (hs : s.Countable) :
    ∃ f : B.Fold, ok f ∧ (∀ x ∈ B.word I, f.map x = x) ∧
      ∃ J, ∀ x ∈ s, f.map x ∈ B.word J := by
  classical
  choose t ht using show ∀ x : B.Chart, ∃ t, x ∈ B.word t from fun x => x.cover
  let S := (⋃ x ∈ s, (t x : Set P.I)) \ (I : Set P.I)
  have hc : S.Countable :=
    (hs.biUnion (fun _ _ => Finset.countable_toSet _)).mono Set.sdiff_subset
  obtain ⟨f,i,hf,a,_⟩ := h.pack S I ((mk_le_aleph0_iff.mpr hc).trans aleph0_le_continuum)
    (Pool.finite_small I) Set.disjoint_sdiff_left
  refine ⟨f,hf,fun x hx => a.fixes.map hx (Set.Subset.refl _), insert i I, fun x hx => ?_⟩
  apply B.word_mono _ (f.map_mem (ht x))
  intro y hy
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  by_cases him : j ∈ I
  · rw [a.fixes.row j him]
    exact Finset.mem_insert_of_mem him
  · have : j ∈ S := ⟨Set.mem_iUnion₂.mpr ⟨x,hx,hj⟩,him⟩
    rw [a.row j this]
    exact Finset.mem_insert_self ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Forms Sites Shadow

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}

namespace Metering

/-- Metered fold, wire map independent of pose. -/
structure Smooth (m : Metering K) {c} (f : (K.g.stage c).Fold) : Prop where
  eq (p) : f.atModel p = f.atModel 1
  compat : m.Compat m (f.atModel 1) .id

/-- Movement availability. For mergers we require `n ≠ 0` to avoid
empty-context conventions. -/
structure Moves (m : Metering K) : Prop where
  move (p) : m.Compat m (K.g.model.move p) .id
  merges (c : Context K.G.Z) : c.n ≠ 0 → (K.g.stage c).Merges m.Smooth

variable {m : Metering K}

theorem merges_of {c} {ok : (K.g.stage c).Fold → Prop}
    (h : (K.g.stage c).Merges ok) (ho : ∀ f, ok f → m.Smooth f) :
    (K.g.stage c).Merges m.Smooth where
  pack I J a b d := by
    obtain ⟨f,i,hf,hj⟩ := h.pack I J a b d
    exact ⟨f,i,ho f hf,hj⟩
  return_ A I J a b d := by
    obtain ⟨f,i,hf,hj⟩ := h.return_ A I J a b d
    exact ⟨f,i,ho f hf,hj⟩

namespace Smooth

variable (b) {f : (K.g.stage b.c).Fold} (h : m.Smooth f)

/-- Shift from a smooth fold. -/
def shift : Shift K K b b where
  toRoute := K.route (𝟙 _)
  f := CommAlgCat.ofHom f.map
  word _ := ⟨_, fun _ ha => f.map_mem ha⟩
  wire := f.atModel 1
  eval p a := by
    rw [K.route_id_act]
    exact (f.read_map a (p ∘ b.idx)).trans (by rw [h.eq]; rfl)

theorem metered : (h.shift b).Metered m m :=
  h.compat

end Smooth

lemma Smooth.uniform {c} {f : (K.g.stage c).Fold} (h : m.Smooth f) (v : K.Valid)
    {x : ℕ → K.g.Chart c} {e} (hu : K.g.Uniform K.s c x e) :
    K.g.Uniform K.s c (fun j => f.map (x j)) e := by
  intro y
  obtain ⟨C,hC,hc⟩ := hu y
  refine ⟨C,hC,fun p hp j => ?_⟩
  dsimp only [Game.read]
  rw [f.read_map, h.eq, h.compat.height (v.op.strict (x j) p).rat]
  exact hc p hp j

namespace Moves
variable (h : m.Moves)
include h

theorem record {n'} (c : Bunch K.G.Z n')
    (u : (K.ord n').c ⟶ (K.ord n).c) (v : c.c ⟶ b.c) (hv) (r : K.g.Plan v) :
    (K.record b c u v hv r).Metered m m :=
  h.move _

theorem row (r : (K.g.stage b.c).Rows) : (K.row b r).Metered m m :=
  h.move _

theorem mobile [NeZero n] {D : Display k} (X : D.Test) (F : Panel K b X.base.unop)
    (d : Deco X.base.unop)
    (hd : ∀ g : X ⟶ X, d.Hom d (baseMap g).unop)
    (fold : ∀ f : (K.g.stage b.c).Fold, ∃ g : X ⟶ X, ∀ x,
      (baseMap g).unop (F.cut x) = F.cut (f.map x))
    (v : K.Valid) : Mobile X F m d := by
  apply F.frequently_folds
  intro I s hs
  have hn : b.c.n ≠ 0 := by have := (b.rep 0).isLt; omega
  obtain ⟨f,hf,hI,hf'⟩ := (h.merges b.c hn).store I s hs
  obtain ⟨g,hg⟩ := fold f
  let q : F.Fold d :=
    { f := CommAlgCat.ofHom f.map
      pull := _
      hom := hd g
      map_cut := hg
      uniform := fun hx => hf.uniform v hx }
  exact ⟨q,hI,hf',g,hf.shift b,rfl,rfl,rfl,hf.metered b⟩

end Moves

end Metering

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
