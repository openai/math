module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wet
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Boiler
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Fibre
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Spray
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Focal

/-!
# Wet axis mirrored escorts by one-cost chips
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter Tide Emission
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I} {m : S.Records} {p : x.Buttons} {s : ℕ → ℕ}
variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
variable {n : T.Records} {q : y.Buttons}
variable {τ : XP.Narrow x} {υ : XP.Narrow y}
variable {F H : Face} {a : ℚ}

/-- Wet axis source. -/
structure Rain (U : UFrame I) (p : x.Buttons) (s : ℕ → ℕ) (m : S.Records)
    (τ : XP.Narrow x) (F : Face) (a : ℚ) : Prop where
  funds : ∃ d, τ.Funds U F a m p s d
  harbor : Harbor (m.station U F) (τ.office F a m) (XP.head F a)

abbrev thunder (U : UFrame I) (τ : XP.Narrow x) (F : Face) (a : ℚ) (m : S.Records) :=
  wet (m.station U F) (τ.office F a m) a

abbrev drops (τ : XP.Narrow x) (F : Face) (m : S.Records) (g : ℚ) : Policy (x.machine m) :=
  fun i A v => A.Fits F ∧ A.Plain ∧ τ.punch m i g A v ∧ (x i).bench.rank v.carrier = 1

private abbrev nimbus (s : ℕ → ℕ) (F : Face) (w : Qty) : Skiff :=
  ⟨⟨F.light s + 1,w,some 3⟩,F,false⟩

variable {w : Qty} {g : ℚ}

private lemma supply (r : Rain U p s m τ F a) (h : XP.Live F a w g) :
    (nimbus s F w).Supplies U m.kit (drops τ F m g) := by
  obtain ⟨d,hf⟩ := r.funds
  refine ⟨hf.age.nonempty, h.white.supports,h.white.nonneg,
    hf.age.decks.wellStocked.inflating, ?_⟩
  filter_upwards [hf.lit.pledge.mints] with i mi b A chip
  obtain ⟨v,p,rk⟩ := mi g A chip.legal chip.fits chip.plain
  exact ⟨⟨v,chip.fits,chip.plain,p,rk⟩, fun _ t => t.2.2.2⟩

private lemma receives (r : Rain U p s m τ F a) (h : XP.Live F a w g) :
    (nimbus s F w).Receives U m.kit (drops τ F m g) ((thunder U τ F a m).Works w g) := by
  intro b P mb ok
  have e := supply r h
  refine Materials.wet (b:=3)
    (e.materials (m.station U F) rfl mb ok) (e.lane (m.station U F) rfl mb)
    r.harbor r.funds.choose_spec.lit.pledge.pitch h (fun _ => rfl) ?_
  filter_upwards [ok.ok] with i ok j
  exact (ok j).2.2.1

private lemma seeds (r : Rain U p s m τ F a) (h : XP.Live F a w g) :
    (nimbus s F w).Seeds (m.station U H) (drops τ F m g) ((thunder U τ F a m).Works w g) :=
  (supply r h).seeds ⟨_, r.funds.choose_spec.age.decks.daybreak⟩
    (by change 3 < 5; decide) (receives r h)

theorem Rain.simple (r : Rain U p s m τ F a) :
    Abundance U (thunder U τ F a m) (fun _ _ _ φ => Early (m.station U F) φ) := by
  intro w g h d hd A hA
  obtain ⟨_,_,_,_,_,t,e,f⟩ := seeds (H:=F) r h hd hA
  exact ⟨_,_,t.2,f,e⟩

lemma rain [HarborCore] [OpenWater] (h : ∃ d, τ.Funds U F a m p s d) :
    Rain U p s m τ F a := by
  refine ⟨h, ?_⟩
  obtain ⟨_,f⟩ := h
  have head := f.fluent.heading
  exact HarborCore.harbor (f.aboard.sail.ward _ _ head f.lit.pledge.rates f.lit.stretch) head

variable [Serre.Available.{0}]

theorem rain_escorts {G : Face} {B : Bight (x.harbor U H m) (y.harbor V G n)}
    (rx : Rain U p s m τ F a) (ry : Rain V q s n υ F a) (sub : F ⊆ H)
    (mir : ∀ g, Mirror B (drops τ F m g) (drops υ F n g)) :
    B.Escorts (thunder U τ F a m) (thunder V υ F a n) := by
  refine escorts_of_pairs _ _ (fun _ _ => id) ?_
  intro w g h
  exact ⟨_, (mir g).paired (nimbus s F w) (fun _ v => expand v.2.1 sub)
    (seeds rx h) (receives ry h)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
