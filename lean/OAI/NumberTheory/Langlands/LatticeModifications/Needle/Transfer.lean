module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Inflate
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Telephone
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Shear.Slant
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Splitting the amplified comparisons
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K : Ac.{0}} [Tensor K] {m : Mill K Badge}
variable {ρ : K → ℝ} {t : Request m}

variable {B : Bench} {H : Heart} {e : B.Eye H} {G : TFun K B.N} {g : Chart m G}
variable {r r' : Platen m} {E : K}

abbrev Platen.mill (r : Platen m) (g : Chart m G) := (r.serve g).mill

def Platen.select (r : Platen m) (g : Chart m G) : Key (r.mill g) := r.key.cast (r.serve g)

private lemma more {X Y : B.N} {f : Mor X Y} (p : Plated e (f ▷ₐ G E)) (D : K) :
    Plated e (f ▷ₐ G (E ⊗ₒ D)) :=
  (p.whisk (G D)).move
    ((tAssoc ..).trans ((IsoA.refl _).tensor (G.mul ..)))
    ((tAssoc ..).trans ((IsoA.refl _).tensor (G.mul ..))) (by strings)

private lemma inv {X : B.N} {x y : Pin X} {i : IsoA x.carrier y.carrier}
    (h : Pin.Moves x y i.hom) : Pin.Moves y x i.inv := by
  have l : Throw.Lax i.hom (Throw.ofPin x) (Throw.ofPin y) := ⟨h.emit,h.e⟩
  exact ⟨l.inv.1,l.inv.2⟩

lemma Padded.transfers {c : Cell Badge} (h : Padded c.G E r r')
    (p : Plated e ((r.select g).test c ▷ₐ G E)) : Plated e ((r'.select g).test c) := by
  obtain ⟨D,i,k⟩ := h
  let l := (G.iso i).trans (G.mul ..).symm
  let w : Swap (r.mill g) := ⟨(r'.mill g).r⟩
  have hl : G.Matches (aid _) (G.pairWire (aid _) (aid _)) i.hom l.hom := by
    simp [TFun.Matches,TFun.pairWire,l]
  have s : Shear.Tight (w := w) (r.select g) (r'.select g) l.symm := by
    intro j hj
    apply inv
    exact (reports r'.key (r'.serve g) _ j).moves
      ((reports r.key (r.serve g) _ j).pad (aid _)) (.aid _) hl (k j hj)
  obtain ⟨u,v,eq⟩ := s.rect (c := c) _
  exact (more p D).move u v eq

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
