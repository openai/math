module

public import OAI.NumberTheory.Langlands.LatticeModifications.ViewFresh.Frequency
public import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Recipe
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
import OAI.NumberTheory.Langlands.LatticeModifications.ViewFresh.Resonance
import OAI.NumberTheory.Langlands.LatticeModifications.ViewFresh.Interference
import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Polished
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Viewer-level freshness

Internalizing a storage-using competitor as a passive competitor,
then comparing at passive action level. This verifies the
dominance property of dust rotors also with a broad convention for
competitors at a fixed window depth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ViewFresh

open scoped Ac

variable {B : Bench} {H : Heart} {e : B.Eye H} {X Y Z R : B.N} {r b : B.S.Region}

open PIT
variable {p : Lamp B} {v : Spigot Y}

private theorem rk_congr {A C A' C' : H.C}
    (i : IsoA A A') (j : IsoA C C') {f : Mor A C} {g : Mor A' C'}
    (h : f ≫ₐ j.hom = i.hom ≫ₐ g) :
    (len _).rk f = (len _).rk g := by
  rw [← (len _).rk_seq_monic _ j.hom_monic, h, (len _).rk_epic_seq i.hom_epic]

/-- Competitor internalization in a full lamp. -/
theorem battery (hp : p.Full) (w : Arr p.eye R (Y ⊗ₒ R))
    (hb : B.S.Bank b) (hw : p.eye.store.Supports b w) :
    ∃ (u : Spigot Y) (i : IsoA (p.eye.eval R) (p.eye.eval u.carrier)),
      B.rank u.carrier = B.rank R ∧ p.eye.store.Supports b i.hom ∧
      w ≫ₐ p.eye.active.wl Y i.hom = i.hom ≫ₐ p.eye.eval.map u.val := by
  obtain ⟨g, hg, rfl⟩ := lift_bank hp.rich w hb hw
  obtain ⟨u, i, hr, hi, h⟩ := TokensMS.battery hp g hb hg
  refine ⟨u, p.eye.view.iso i, hr, p.eye.supports_map hi, ?_⟩
  have t := congrArg p.eye.map h.symm
  rw [p.eye.map_seq, p.eye.map_seq, p.eye.map_wl] at t
  exact t

abbrev Tap (e : B.Eye H) (Y R : B.N) := Arr e R (Y ⊗ₒ R)

def replay (e : B.Eye H) (u : Spigot Y) : Tap e Y u.carrier :=
  e.eval.map u.val

/-- Intertwining multipliers (e.g., the case of equivalent batteries). -/
def Square (w : Tap e Y R) (w' : Tap e Y Z) (f : Arr e R Z) : Prop :=
  w ≫ₐ e.active.wl Y f = f ≫ₐ w'

/-- `w` on support `b`, reproducible away from any fixed other
tiny supports by some passive spigot satisfying P. -/
structure Passify (b : B.S.Region) (P : Spigot Y → Prop) (w : Tap e Y R) : Prop where
  supp : e.store.Supports b w
  off {t} : B.S.Tiny t → Disjoint b t →
    ∃ (u : Spigot Y) (i : IsoA (e.eval R) (e.eval u.carrier)),
      P u ∧ e.store.Supports tᶜ i.hom ∧ Square w (replay e u) i.hom

variable {P : Spigot Y → Prop}

theorem passify (hp : p.Full) {w : Tap p.eye Y R}
    (hs : p.eye.store.Supports b w) (hv : ∀ u, B.rank u.carrier = B.rank R → P u) :
    Passify b P w where
  supp := hs
  off {t} ht hd := by
    have bank : B.S.Bank tᶜ := by simpa using B.S.bank_top.sdiff ht
    obtain ⟨u, i, hu, hi, hb⟩ := battery hp w bank (hs.mono hd.le_compl_right)
    exact ⟨u, i, hv u hu, hi, hb⟩

/-- If v beats all passive competitors in a class P, it also beats
any viewer competitor reproducible by some member of that class
(in the above sense). -/
theorem Passify.best (d : e.Power) {w : Tap e Y R} (hw : Passify b P w)
    (hv : ∀ u, P u → ∀ {x z G}, SpinFresh.Test d.T.semi Y x z G →
      (len _).rk (G u) ≤ (len _).rk (G v))
    {x z F} (h : Test e Y r x z F) (hd : Disjoint b r) :
    (len _).rk (F R w) ≤ (len _).rk (F v.carrier (e.eval.map v.val)) := by
  obtain ⟨t, ht, htr, h⟩ := h.shrink
  obtain ⟨u, i, hu, hi, hb⟩ := hw.off ht (hd.mono_right htr)
  have c : (len _).rk (F R w) = (len _).rk (F u.carrier (e.eval.map u.val)) :=
    rk_congr (e.active.wlIso x.obj i) (e.active.wlIso z.obj i)
      (h.intertwine w _ i.hom hb hi disjoint_compl_right)
  obtain ⟨G, hG, h'⟩ := h.lower d
  have rnk (u : Spigot Y) :
      (len _).rk (G u) = (len _).rk (F u.carrier (e.eval.map u.val)) :=
    rk_congr (d.move _ _) (d.move _ _) (h' u)
  rw [c, ← rnk, ← rnk]
  exact hv u hu hG

theorem spins_of_spins (hp : p.Full) (d : p.eye.Power)
    (hv : SpinFresh.Spins d.T.semi B.rank (len _) v) :
    Spins p.eye v := by
  refine ⟨hv.rank, ?_⟩
  intro r x z F h R w hw s hs hd
  have l : Passify s (fun u => B.rank u.carrier = 1) w :=
    passify hp hs fun _ hu => hu.trans hw
  exact l.best d (fun u hu _ _ _ t => hv.top t u hu) h hd.symm

/-- The chosen multiplier spins, even against all independent viewer
competitors on all viewer tests. -/
theorem spins (hp : p.Full) (h : Fire.Open B.rank v) : Spins p.eye v := by
  obtain ⟨d⟩ := hp.runs
  exact spins_of_spins hp d (TokensMS.spins hp d h)

open Supply

/-- Application: binary dust. -/
theorem fresh_spins (hp : p.Full) {w : Dust.Mill B.N Badge} {F}
    (hw : TokensMS.Fresh w F B.rank)
    {G j} (h : G ⊆ F.powerset) (hj : j ∈ G) :
    Spins p.eye ⟨_, w.r.turn G j⟩ :=
  spins hp (hw _ h _ hj)

end OAI.NumberTheory.Langlands.LatticeModifications.ViewFresh
