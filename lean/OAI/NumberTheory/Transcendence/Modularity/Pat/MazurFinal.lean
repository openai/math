module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.MazurCompare
public import OAI.NumberTheory.Transcendence.Modularity.Pat.MazurReduction
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Mazur
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Detection
public import OAI.NumberTheory.Transcendence.Modularity.LLC.LgPar
import OAI.NumberTheory.Transcendence.Modularity.Pat.Counts
import OAI.NumberTheory.Transcendence.Modularity.Aut.TwistZero
import OAI.NumberTheory.Transcendence.Modularity.Pat.PulseNormalize

/-!
# Proof of Mazur principle for residual panel occurrences
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

namespace Pat.MZ

open Nat (Primes)
open Arith Arith.Local Filter LLC

variable {p q : Primes} {ρ : Res p}

open Weight IsLocalRing

variable {t : Test (OBar p) GLAd}

variable [Packets] [FrobeniusDensity] [Weighted]

lemma upper {D : Systems} {P : GalPat p}
    (hD : Attached₂ p D) (hsup : P.Supports D)
    (hρ : ρ.Good) (ht : Nice q t)
    {f : NF 0} (hf : (two f).Residual ρ)
    (hm : 0 < ((t.iwRestrict q).map (oToC p)).mult (two f).gl) :
    ∃ m : DLvl q 1, Nonempty (Upper ρ P.residueActions m (t.map (residue _))) := by
  obtain ⟨r, hr⟩ := hf.exists_attached hρ
  obtain ⟨s, hc⟩ := hD.change_attached hr hρ
  obtain ⟨m, hk⟩ := ht.exists_level
  rw [two, Entry.mk_zero_gl] at hm
  obtain ⟨x, hn, hx⟩ := valid_exists P s (hk.trans (Test.ker_le_map_ker ..)) hm hsup hc
  obtain ⟨c, y, e, ⟨i, j⟩, hn'⟩ := Scalar.normalize p (K_co m).isOpen hn
  specialize hx c
  rw [← e] at hx
  refine ⟨m, ⟨⟨_, columns_reduction hx, fun a b => eigen_reduction hx hf (a, b),
    galois_reduction (t := t.iwRestrict q) hx hr.reduce, ?_⟩⟩⟩
  exact fun e => hn' (Subtype.ext (congrFun (congrFun e i) j))

def Occurs (ρ : Res p) (t : Test (OBar p) GLAd) : Prop :=
  ∃ f : NF 0, (two f).Residual ρ ∧ 0 < (t.map (oToC p)).mult (two f).gl

theorem lower [GLq.Hecke] [DelPar] [ParBoundary] [Detection]
    (hρ : ρ.Good) (hne : q ≠ p)
    (hr : (ρ.loc q).Unram) (hn : ¬ ScalarF ρ q)
    (ht : Nice q t) (hk : t.H ≤ GLAd.Kp (p.val ^ 2))
    (ho : Occurs ρ (t.iwRestrict q)) :
    Occurs ρ t := by
  obtain ⟨f, hf, hm⟩ := ho
  obtain ⟨D, P, hD, hsup, hM⟩ := DelPar.exists_pair p
  obtain ⟨m, ⟨U⟩⟩ := upper hD hsup hρ ht hf hm
  obtain ⟨M⟩ := P.exists_geom hM hne
  by_contra no
  refine hn (obstruction M U (fun n => symbols_finite (K_co n).isOpen _)
    (fun _ => Scalar.restrict_surjective) P.residue_pull hρ hne hr (ht.map _) ?_)
  intro x hs hc he
  by_contra hx
  exact no (Detection.detect hk hρ x hx hs hc (eventually_all.mpr he))

end Pat.MZ

open Pat Arith Arith.Local
open Nat (Primes)

theorem Mazur.assemblyStep
    [Packets] [GLq.Theory] [DelPar] [FrobeniusDensity]
    [Realization] [Detection] [ParBoundary] [Weighted] :
    Mazur := by
  constructor
  intro p q ρ P hρ hP hb hne hi hr hn ho
  have hl := hP.set hne Probe.sph_good
  obtain ⟨t, hk, hs, ml, mu⟩ := Realization.realize hne hl (hb.set Probe.sph_basic) (Panel.set_self ..)
  have ht : MZ.Nice q t := ⟨hk.trans (GLAd.Kp_le _), hs⟩
  have hou : MZ.Occurs ρ (t.iwRestrict q) := by
    obtain ⟨f, hf, hh⟩ := ho
    rw [Panel.set_set, ← hi, P.set_same] at mu
    exact ⟨f, hf, by rw [← mu]; exact hh.mult_pos⟩
  obtain ⟨f, hf, hm⟩ := MZ.lower hρ hne hr hn ht hk hou
  exact ⟨f, hf, hl.tame.mult_pos.mp (by rw [ml]; exact hm)⟩


end OAI.NumberTheory.Transcendence.Modularity
