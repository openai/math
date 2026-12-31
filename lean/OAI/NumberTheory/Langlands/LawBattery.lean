module

public import OAI.NumberTheory.Langlands.CouplingAttainment
public import OAI.NumberTheory.Langlands.TensorBattery
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.TransverseStable
import OAI.NumberTheory.Langlands.Length.LengthBasic
/-! Consequences of battery hypotheses in P4 neutral:attainment. -/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open Filter

variable {A : Ac} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  {X Y : A}

theorem batteryFilter.len_neBot (A : Ac) [Tensor A] [Abel A] [Measured A] [TensorMeasured A] :
    (batteryFilter (len A)).NeBot :=
  batteryFilter.neBot (len_tUnit A) len_tObj

theorem BatterySequences.countable (h : BatterySequences A) :
    CountableInterFilter (batteryFilter (len A)) := by
  apply batteryFilter.countable (len_tUnit A) len_tObj
  intro W b
  obtain ⟨E,k,v⟩ := h W b
  have s (n) : FitsIn (E n) (E 0) := by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      obtain ⟨e⟩ := v n
      exact FitsIn.trans ⟨_,⟨(tBraid ..).trans e.symm⟩⟩ ih
  refine ⟨_,k 0, fun n => FitsIn.trans ?_ (s n)⟩
  obtain ⟨e⟩ := v n
  exact ⟨_,⟨e.symm⟩⟩

namespace BatteryRich

open CategoryTheory.Langlands

variable (h : BatteryRich A)
include h

omit [TensorMeasured A] in
theorem eventually_iso (e : len A X = len A Y) :
    ∀ᶠ W in batteryFilter (len A), Nonempty (IsoA (X ⊗ₒ W) (Y ⊗ₒ W)) := by
  obtain ⟨V,b,⟨s⟩⟩ := h.match_iso X Y e
  filter_upwards [batteryFilter.fits b]
  rintro W ⟨Z,⟨d⟩⟩
  let a T := (tAssoc T V Z).trans ((tLeft T).iso d)
  exact ⟨(a X).symm.trans (((tRight Z).iso s).trans (a Y))⟩

omit [TensorMeasured A] in
theorem eventually_split {f : Mor X Y} (e : f.Monic) :
    ∀ᶠ W in batteryFilter (len A), ∃ g, f ▷ₐ W ≫ₐ g = aid _ := by
  obtain ⟨V,b,g,eq⟩ := h.split f e
  have r : HasRow (f ▷ₐ V) (X ⊗ₒ V) := ⟨g,by rw [eq]; exact .aid _⟩
  exact (batteryFilter.fits b).mono fun _ t => (r.fits t).split

omit h in
/-- Generalized inverse using retractions on kernel and range. -/
private theorem connect {C : Ac} [Abel C] {K X I Y Q : C}
    {i : Mor K X} {p : Mor X I} {j : Mor I Y} {q : Mor Y Q}
    (a : ShortExactA i p) (b : ShortExactA j q)
    {r : Mor X K} {s : Mor Y I} (u : i ≫ₐ r = aid _) (v : j ≫ₐ s = aid _)
    (f : Mor Q K) :
    ∃ g, (p ≫ₐ j) ≫ₐ g ≫ₐ (p ≫ₐ j) = p ≫ₐ j ∧ (f.IsIso → g.IsIso) := by
  have d : (bip.lift r p).IsIso := by
    simpa using a.lift_isIso (r := r) (by rw [u]; exact .aid _) (.aid _)
  refine ⟨bip.lift s (q ≫ₐ f) ≫ₐ (bip.swap ..).hom ≫ₐ d.iso.inv, ?_,
    fun hf => (b.lift_isIso (r := s) (by rw [v]; exact .aid _) hf).seq
      ((bip.swap ..).hom_isIso.seq d.iso.inv_isIso)⟩
  have e : d.iso.inv ≫ₐ p = bip.snd :=
    (d.iso.hom_isIso.cancel_left).mp (by rw [d.iso.hom_inv_seq]; exact (bip.lift_snd ..).symm)
  simp only [Mor.seq_assoc]
  rw [← Mor.seq_assoc _ p,e]
  rw [← Mor.seq_assoc _ bip.snd, show (bip.swap I K).hom ≫ₐ bip.snd = bip.fst from bip.lift_snd ..,
    ← Mor.seq_assoc _ bip.fst, bip.lift_fst, ← Mor.seq_assoc j, v, Mor.aid_seq]

omit [TensorMeasured A] in
private theorem eventually_arrow (X Y : A) :
    ∀ᶠ W in batteryFilter (len A), ∃ g : Mor (X ⊗ₒ W) (Y ⊗ₒ W),
      len A X = len A Y → g.IsIso := by
  by_cases d : len A X = len A Y
  · filter_upwards [h.eventually_iso d]
    rintro _ ⟨e⟩
    exact ⟨e.hom,fun _ => e.hom_isIso⟩
  · exact Eventually.of_forall fun _ => ⟨0,fun r => (d r).elim⟩

theorem eventually_inv (f : Mor X Y) :
    ∀ᶠ W in batteryFilter (len A), ∃ g : Mor (Y ⊗ₒ W) (X ⊗ₒ W),
      f ▷ₐ W ≫ₐ g ≫ₐ f ▷ₐ W = f ▷ₐ W ∧ (len A X = len A Y → Mor.IsIso g) := by
  have a := f.short_factor
  have b := f.range.short
  filter_upwards [h.eventually_split a.monic,h.eventually_split b.monic,
    h.eventually_arrow f.range.quot f.ker.obj]
  rintro W ⟨r,u⟩ ⟨s,v⟩ ⟨k,hk⟩
  obtain ⟨g,hg,d⟩ := connect (tRight_exact W a) (tRight_exact W b) u v k
  refine ⟨g,?_,fun eq => d (hk ?_)⟩
  · rw [← f.factor_incl,wr_seq]
    exact hg
  · rw [(len A).add a,(len A).add b,add_comm] at eq
    exact (add_left_cancel eq).symm

end BatteryRich
end OAI.NumberTheory.Langlands
