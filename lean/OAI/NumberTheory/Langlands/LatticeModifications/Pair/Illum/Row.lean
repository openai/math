module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Skip
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Hardy

/-!
# Joint endurance on ready faces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Tide Stereo

private lemma hardySlots {F G : Face} {S : Finset ℕ} (e : G.onSlots S = F)
    {a b} {g : Tape (f.press m) a b}
    (h : Hardy (m.station U F) (f.lamp m) g) :
    Hardy ((m.station U G).onSlots S) (f.lamp m) g := by
  subst F
  obtain ⟨A,sp,H⟩ := h
  refine ⟨A,sp,?_⟩
  rintro _ _ ⟨a,b,c,d,e,l,k⟩ hy E r
  obtain ⟨p,q⟩ := H ⟨a,b,c,d,e,l,k⟩ hy E r
  exact ⟨p,q⟩

private lemma oar {G : Face} {S : Finset ℕ} {T : Finset ℕ}
    (ne : (G.onSlots T).slots.Nonempty)
    (k : Peeler (m.station U G) (f.lamp m) T S) :
    Oar (m.station U G) (f.lamp m) S T where
  sep := k.sep.symm
  cover := by rw [Finset.union_comm]; exact k.cover
  ne := Finset.image_nonempty.mp ne
  solo := k.solo
  good _ := f.tight.armor.lamp_good ()
  bound {y c} h := by
    obtain ⟨_,z⟩ := k.cal
    obtain ⟨v,b⟩ := z.hasRoom h
    exact ⟨v,b.mono fun i hi => (Slate.glow_len c i).symm.trans_le hi⟩

lemma stamina {p : (f.years I).Buttons} {d : ℕ → ℕ} {t : Twin} (re : Ready U p d t m) :
    Stamina f U m t where
  wr x z y h :=
    (hardySlots re.good.fx h).wr
      (oar (by rw [re.good.fy,re.good.right]; simp) re.rightPeeler)
      (re.staysL x) (re.staysL z) (re.swarmR y)
  wl x y z h :=
    (hardySlots re.good.fy h).wl
      (oar (by rw [re.good.fx,re.good.left]; simp) re.leftPeeler)
      (re.staysR y) (re.staysR z) (re.swarmL x)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
