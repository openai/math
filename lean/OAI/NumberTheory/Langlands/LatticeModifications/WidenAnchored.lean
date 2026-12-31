module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Square
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# The widening square in a generated venue
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory DG Widen Graph

variable {ι : Type} {L : Lab ι} {G : Graph} {m : Seal.Mode}

namespace Bedplate

variable {S T U : Bedplate L G} {D : DGCat.{0}} [Stable D]
    {p : (ι → ℂ) → Price D.triCat} {r s : ℝ} {θ : S.C ⟶ T.C}

abbrev Complete (S : Bedplate L G) (m : Seal.Mode) :=
  ∀ ⦃z⦄, z ∈ L.tube → m.Complete (S.price z)

/-- The uniqueness half of seal generation. -/
structure Anchored (S : Bedplate L G) (m : Seal.Mode) : Prop where
  complete : S.Complete m
  uniq {D : DGCat.{0}} [Stable D] {p : (ι → ℂ) → Price D.triCat}
    {f g : S.C ⟶ D} {r s : ℝ} :
    (∀ ⦃z⦄, z ∈ L.tube → m.Complete (p z)) →
    (∀ ⦃z⦄, z ∈ L.tube → f.Shows (S.price z) (p z) r) →
    (∀ ⦃z⦄, z ∈ L.tube → g.Shows (S.price z) (p z) s) →
    Nonempty (S.gen.post f.h ≅ S.gen.post g.h) → f = g

namespace Anchored

variable (a : S.Anchored m)
include a

lemma unique {θ' : S.C ⟶ T.C} (b : T.Complete m)
    (h : S.Widening T r θ) (h' : S.Widening T s θ') : θ = θ' :=
  a.uniq b h.shows h'.shows (h.iso h')

lemma widen_eq (b : T.Complete m) (h : S.Widening T r θ) : S.widen T = θ := by
  obtain ⟨_, h'⟩ := h.widens_some
  exact a.unique b h' h

lemma widens (b : T.Complete m) (h : S.Widening T r θ) : S.Widens T r := by
  rwa [Widens, a.widen_eq b h]

lemma square (cp : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (p z)) {f : T.C ⟶ D} {g : S.C ⟶ D}
    (h : S.Widening T r θ)
    (hf : ∀ ⦃z⦄, z ∈ L.tube → f.Shows (T.price z) (p z) s)
    (hg : ∀ ⦃z⦄, z ∈ L.tube → g.Shows (S.price z) (p z) (r * s))
    (k : Banded (T.gen.post f.h) (S.gen.post g.h)) :
    θ ≫ f = g :=
  a.uniq cp (fun _ hz => (h.shows hz).trans (hf hz)) hg (h.square hf hg k)

lemma agree (b : T.Complete m) (h : S.Widening T r θ) {g : S.C ⟶ T.C}
    (hg : ∀ ⦃z⦄, z ∈ L.tube → g.Shows (S.price z) (T.price z) r)
    (k : Banded T.gen (S.gen.post g.h)) :
    θ = g := by
  rw [← Category.comp_id θ]
  apply a.square b h (fun _ _ => .refl _)
  · rwa [mul_one]
  · exact (Banded.iso (T.gen.postIso (DMap.hId _))).trans k

lemma widen_self (h : S.Widens S 1) : S.widen S = 𝟙 _ :=
  a.agree a.complete h (fun _ _ => .refl _) (.iso (S.gen.postIso (DMap.hId _)).symm)

lemma widen_trans (c : U.Complete m)
    (h : S.Widens T r) (k : T.Widens U s) (l : S.Widens U (r * s)) :
    S.widen T ≫ T.widen U = S.widen U :=
  (a.agree c l (fun _ hz => (h.shows hz).trans (k.shows hz))
    (k.banded.trans ((h.banded.post (T.widen U)).trans
      (.iso (S.gen.postIso (DMap.hComp _ _)).symm)))).symm

end Anchored

end Bedplate

namespace Scene

variable [SealLaw] {A : Scene L}

lemma Ready.anchored (h : A.Ready) (m) : (A.bedplate m).Anchored m where
  complete _ hz := h.complete m hz
  uniq hp hf hg i := h.unique hp ⟨i, hf⟩ ⟨⟨.refl _⟩, hg⟩

lemma Dense.anchored {e : G.Map A.seed} (d : A.Dense m e) (h : A.Ready) :
    ((A.bedplate m).pre e).Anchored m where
  complete _ hz := h.complete m hz
  uniq hp hf hg i := d.unique h hp ⟨hf, i⟩ ⟨hg, ⟨.refl _⟩⟩

end Scene

end OAI.NumberTheory.Langlands.LatticeModifications
