module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Loader
public import OAI.NumberTheory.Langlands.LatticeModifications.Scan

/-!
# Raw reader via eventual checks on parameters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory Supply PIT Filter
open scoped Ac

open DG

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
  {D : DGCat.{0}} {T A : Type} [Category.{0} T] [Category.{0} A] [Preadditive A]
  {K : Graph}

/-- Compatibility of test readings with raw arrows on the live locus. -/
structure Trail (H : Hedge M) (v : Viewer M)
    (R : Roll (H.grove.graph.box K) T A) (i : K.Obj) where
  atArrow {a b : Raw H v} (f : a ⟶ b) (t : T) :
    R.obj (index a,i) t ⟶ R.obj (index b,i) t
  catches {a b : Raw H v} t e :
    atArrow (catchEdge a b e) t = R.stroke (.horizontal e i) t
  ident (a : Raw H v) t : R.live (index a,i) t → atArrow (𝟙 a) t = 𝟙 _
  add {a b : Raw H v} (f g : a ⟶ b) t :
    R.live (index a,i) t → R.live (index b,i) t →
    atArrow (f+g) t = atArrow f t + atArrow g t
  comp {a b c : Raw H v} (f : a ⟶ b) (g : b ⟶ c) t :
    R.live (index a,i) t → R.live (index b,i) t → R.live (index c,i) t →
    atArrow (f ≫ g) t = atArrow f t ≫ atArrow g t

theorem Trail.enhance
    {R : Roll (H.grove.graph.box K) T A} {i : K.Obj}
    {x : (H.grove.graph.box K).Rep D.Obj}
    [Stable D] [MoritaLaw]
    (h : Hinged H v) (n : ∀ a b, D.NoNeg ((x.row i).obj a) ((x.row i).obj b))
    {l : Filter T} {s : Scan x R} (hs : s.Detects l) (d : Trail H v R i) :
    ∃ j : Enh (cpx (Raw H v)) D, ReadsRaw (x.row i) j := by
  let obj (a : Raw H v) := x.obj (index a,i)
  let edge (a b : Raw H v) (e : H.Arrow a.grain b.grain) : obj a ⟶ obj b :=
    x.map (.horizontal e i)
  have exists_map (a b : Raw H v) (f : a ⟶ b) :
      ∃ u : obj a ⟶ obj b, ∀ᶠ t in l, s.sees t u (d.atArrow f t) := by
    rcases h.split f with rfl | ⟨e,rfl⟩
    · refine ⟨0,?_⟩
      filter_upwards [hs.live (index a,i),hs.live (index b,i)] with t pa pb
      have k := d.add 0 0 t pa pb
      rw [add_zero] at k
      have z : d.atArrow (0 : a ⟶ b) t = 0 := add_eq_left.mp k.symm
      rw [z]
      exact hs.zero pa pb
    · refine ⟨edge a b e,?_⟩
      filter_upwards [hs.live (index a,i),hs.live (index b,i)] with t pa pb
      rw [d.catches]
      exact hs.stroke (.horizontal e i) pa pb
  choose m hm using exists_map
  have id (a) : m _ _ (𝟙 a) = 𝟙 _ := by
    apply hs.eq
    filter_upwards [hm _ _ (𝟙 a), hs.live (index a,i)] with t ht pa
    rw [d.ident a t pa] at ht
    exact ⟨_,ht,hs.refl pa⟩
  have seq {a b c} (f : a ⟶ b) (g : b ⟶ c) :
      m _ _ (f ≫ g) = m _ _ f ≫ m _ _ g := by
    apply hs.eq
    filter_upwards [hm _ _ (f ≫ g), hm _ _ f, hm _ _ g,
      hs.live (index a,i), hs.live (index b,i), hs.live (index c,i)]
      with t ht hf hg pa pb pc
    rw [d.comp f g t pa pb pc] at ht
    exact ⟨_,ht,hs.seq hf hg⟩
  let F : Raw H v ⥤ D.Obj := ⟨obj,m _ _, id,seq⟩
  have : F.Additive := by
    constructor
    rintro a b f g
    change m _ _ (f+g) = m _ _ f + m _ _ g
    apply hs.eq
    filter_upwards [hm _ _ (f+g), hm _ _ f, hm _ _ g,
      hs.live (index a,i), hs.live (index b,i)] with t ht hf hg pa pb
    rw [d.add f g t pa pb] at ht
    exact ⟨_,ht,hs.add hf hg⟩
  obtain ⟨j,q⟩ := cpx.enhance F (fun a b => n (index a) (index b))
  use j
  unfold ReadsRaw
  rw [q]
  have e (a b : Raw H v) (f : H.Arrow a.grain b.grain) :
      m _ _ (catchEdge a b f) = edge a b f := by
    apply hs.eq
    filter_upwards [hm _ _ (catchEdge a b f), hs.live (index a,i), hs.live (index b,i)]
      with t ht pa pb
    rw [d.catches] at ht
    exact ⟨_,ht,hs.stroke (.horizontal f i) pa pb⟩
  refine ⟨Graph.Rep.isoMk (fun _ => Iso.refl _) (fun {a b} g => ?_)⟩
  let k := caught H v
  exact (Category.comp_id ((k.post F).map g)).trans
    ((e (k.obj a) (k.obj b) g).trans (Category.id_comp ((x.row i).map g)).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
