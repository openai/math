module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
public import OAI.NumberTheory.Langlands.DG.Discrete
public import OAI.NumberTheory.Langlands.DG.Whisk

/-! # Relative comparison on a sealed pair of enhancements -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seal
open DG CategoryTheory

variable {B : SealBase} (s : Seal B) (m : Mode)
  {D E : DGCat.{0}} (p : Enh D E) (F G : Enh s.S D)

/-- Criteria for comparing maps F→G relative to p. -/
structure Relative : Prop where
  echoF : s.Echo m F
  echoG : s.Echo m G
  echoPF : s.Echo m (p.comp F)
  echoPG : s.Echo m (p.comp G)
  orth : s.Orth (p.comp G) (p.comp G)
  cut (i : B.I) {c X Y} :
    (s.price i).High c X → (s.price i).Low c Y →
    E.NoNeg (p.ob (F.ob X)) (p.ob (G.ob Y)) ∧
      Function.Injective (fun f : F.ob X ⟶ G.ob Y => p.h.map f)
  seed : (B.K ⤇ E).NoNeg ((p.comp F).comp s.gen) ((p.comp G).comp s.gen)

/-- The square comparing arrows into F/G over p vs over generators
is a pullback on H⁰; see also `preMap_postMap` for commutativity. -/
def Pulls : Prop :=
  ∀ (u : F.comp s.gen ⟶ G.comp s.gen) (v : p.comp F ⟶ p.comp G),
    Aligned (postMap p u) (preMap s.gen v) →
    ∃! f : F ⟶ G, preMap s.gen f = u ∧ postMap p f = v

class RelativeLaw : Prop where
  pulls {B : SealBase} {s : Seal B} {m : Mode}
    {D E : DGCat.{0}} [Stable D] [Stable E]
    {p : Enh D E} {F G : Enh s.S D} :
    s.Spec m → s.Relative m p F G → s.Pulls p F G

variable {s m p F G}

theorem Relative.pulls [RelativeLaw] [Stable D] [Stable E]
    (a : s.Relative m p F G) (b : s.Spec m) : s.Pulls p F G :=
  RelativeLaw.pulls b a

theorem Pulls.ext (h : s.Pulls p F G)
    {f g : F ⟶ G} (hu : preMap s.gen f = preMap s.gen g)
    (hv : postMap p f = postMap p g) : f = g :=
  (h _ _ (preMap_postMap p s.gen g).symm).unique ⟨hu,hv⟩ ⟨rfl,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Seal
