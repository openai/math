module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Crest
public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Curtain
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Yield

/-!
# Crest proof

The same ignition as before. Book a theater at the fee; buying
for any solid mill at this theater's prices does not require that
mill to be the furnace's own.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open CategoryTheory.Langlands

open Boiler
open Filter Supply Vacuum Dust Kiln Custodian
open Mirror (Gear)
open Pillar (Orchard)
open scoped Ac

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {sh : ℕ → S.QuakeShape} {r : Station I l sh}
variable [Serre.Available.{0}] {v : Viewport U}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
variable {O : BoxOffice C r v}
variable {M : Manometer} {T : Guides} {d : ℕ} {H : Shelf} {vol : Volume}
  {rate : I → RateCard}
variable {m : ∀ i, Mill (g i).N Badge}

section

variable {j : ℕ} {L : Face} {c : Cell Badge} {a : ℝ} {t : Tuning}

omit [Serre.Available] in
lemma Solid.prepaid {A : Gear} {b : Book A.N Badge} {m : Mill A.N Badge}
    (s : Solid A b H m)
    (fee : Fee H j L c a t) (ready : StringsReady A m t c.G) :
    Prepaid A m H.inventory c t :=
  ⟨s.onGear, s.valid, s.light, fun y h => Finset.mem_powerset.mpr (fee.each y h).sub, ready⟩

end

variable [EpisodeKit] [Pillar.Kit.{1}] [SemiRotorKit.{0,0}] [Mirror.BoardKit]

lemma oven (f : Furnace M T d H vol rate O m) (tunes : Tuned T) (dim : 0 < d)
    (gift : Hum.GiftAPI) (rink : Hum.RinkAPI) :
    Oven U H (Scale.dial M d T) rate g (fun i => (m i).b) vol where
  curve_law fee := let ⟨t⟩ := f.theater tunes dim fee; t.curve_law
  emit x y lag disj := prelude_emit (f.steam tunes dim gift rink)
    (f.year.mono fun _ h => h.light) x y lag disj
  ice {j L c a t} fee ε pos := by
    obtain ⟨b⟩ := f.theater tunes dim fee
    obtain ⟨δ,low⟩ := lowMist c.G c t (cold (curve vol j L) c.G a t) pos
    filter_upwards [b.ice rink low.pos] with i rent m s ready
    exact Rime.chilled (by rw [s.book]; exact rent)
      (s.prepaid fee ready) low ((rate i).unit_pos _).le (g i).c.pos.le le_rfl
  coal {j L c a t} fee y hy ε pos := by
    obtain ⟨b⟩ := f.theater tunes dim fee
    obtain ⟨δ,low⟩ := lowMist (c.G.erase y) c t
      (hot (curve vol j L) (c.G.erase y) a t (t.width y)) pos
    filter_upwards [b.coal rink low.pos hy] with i rent m s ready
    exact Lava.heated (y := ⟨y,hy⟩) (by rw [s.book]; exact rent)
      (s.prepaid fee ready) low ((rate i).unit_pos _).le
  frost {R e μ j L c a t X} hr he hm fee hx ex ar up margin ε pos := by
    obtain ⟨b⟩ := f.theater tunes dim fee
    obtain ⟨δ,low⟩ := lowMist c.G c t (cold (curve vol j L) c.G a t) pos
    filter_upwards [b.frost gift rink ⟨tunes,dim,hr,he,hm⟩ hx ex ar up margin low.pos]
      with i rent m s ready
    obtain ⟨n,h,p,eq,w⟩ := rent
    refine ⟨n,h,p,eq, Glaze.glazed (by rw [s.book]; exact w)
      (s.prepaid fee ready) low ((rate i).unit_pos _).le p.le ?_⟩
    have ne : n ≠ 0 := fun z => (g i).c.pos.ne' (by rw [z] at eq; simpa using eq)
    rw [eq]
    exact le_mul_of_one_le_left p.le (by exact_mod_cast Nat.pos_of_ne_zero ne)

omit [Serre.Available] in
theorem crest_from_api (gift : Hum.GiftAPI) (rink : Hum.RinkAPI) :
    CrestKit where
  ignite _ _ _ tunes dim := by
    refine ⟨_, flame_active tunes dim gift rink, ?_⟩
    intros
    rename_i le f
    exact oven (f.mono le) tunes dim gift rink

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
