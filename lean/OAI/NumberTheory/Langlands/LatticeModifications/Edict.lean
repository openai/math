module

public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Queue
public import OAI.NumberTheory.Langlands.LatticeModifications.Sovereign.Imperial
import OAI.NumberTheory.Langlands.LatticeModifications.Aria
import OAI.NumberTheory.Langlands.LatticeModifications.Sight
import OAI.NumberTheory.Langlands.LatticeModifications.Summit.Aerie
import OAI.NumberTheory.Langlands.LatticeModifications.Summit.Gala
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Joint

/-!
# Sovereignty proof
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall
open scoped Flume

namespace Summit


variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l : S.Scope p₀} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}
  [Flume] {σ : Summit t Ω}

lemma waters [HaveLocale] [Vent]
    (v : t.Valid) (dim : ∀ i, 0 < S.clock.dim i)
    (av : σ.A.D.Average σ.ν₀)
    (q : σ.A.Queue)
    (ledger : σ.L = σ.F.vault) :
    σ.Waters := by
  have vet := q.vet σ.solid
  have lift := q.runway.lift σ.solid
  refine ⟨?_, q.pos, q.runway.epoch av, q.forge, vet, ledger,
    q.runway.pennant σ.solid, lift, ?_⟩
  · refine σ.sound_of_mass v dim av
      (fun i => Airspace.height_of_lift v.air v.rent σ.solid i (lift i))
      (fun b => by rw [ledger]; exact vet.paid b) ?_
    intro ν b i w j hj
    unfold crop
    rw [ledger]
    exact vet.gross b i _ _ t.air.panel_dim_symm w hj
  · exact fun u => ⟨u.solid, u.exactOnly, l.imprint_portrait σ.hΩ u.portrait⟩

lemma Waters.earns [Vent] [Roofs] [VentLaw] [Bunker.EstateAPI l.ground]
    (w : σ.Waters) (reads : σ.Reads) (k : σ.A.Kiosk) :
    σ.Earns := by
  have v := w.sound.valid
  refine ⟨w.sound, w.sound.revered (reads.sighted v), reads, ?_, ?_⟩
  · intro i
    unfold crop
    rw [w.ledger]
    exact w.vetted.follows i
  · intro ν b i n hn
    unfold crop
    rw [w.ledger]
    exact k.sells w.vetted b i (v.season hn)

lemma issue [HaveLocale] [Vent] [Roofs] [VentLaw] [Bunker.EstateAPI l.ground]
    {hΩ : Ω.Nonempty} {ν}
    (v : t.Valid) (dim : ∀ i, 0 < S.clock.dim i)
    (av : (l.imprint hΩ).Average ν)
    (q : (t.joint hΩ).Queue) :
    ∃ σ : Summit t Ω, σ.Waters ∧ σ.Earns := by
  obtain ⟨F,g⟩ := q.runway.fort t.fan
  obtain ⟨view,leg,site,reads⟩ := aerie v g ν F.vault
  let σ : Summit t Ω := ⟨hΩ, F, g, ν, F.vault, view, leg, site⟩
  have w : σ.Waters := waters v dim av q rfl
  exact ⟨σ,w,w.earns reads q.kiosk⟩

end Summit

public theorem Sovereign.exists_imperial [HaveLocale] [Vent] [Roofs] [VentLaw] [Flume]
    (estate : ∀ G, Bunker.EstateAPI G)
    (sound : Counter.Battalion.SoundDzeroAPI.{1})
    (power : ∀ {R : Roster} (S : Shape R), S.Power) :
    ∃ b : Sovereign, b.Imperial := by
  choose n h using fun R S => (@power R S).bound
  let b : Sovereign := {
    min := n _
    accept := fun {_ _ _ _ _ _ _ t _} σ =>
      n _ t.air.shape ≤ t.D.floor ∧ σ.Waters ∧ σ.Earns }
  refine ⟨b, imperial ⟨?_, fun a => a.2.1.sound, fun a => a.1⟩
    ?_ (fun a => a.2.2) (fun a => a.2.1)⟩
  · intro K _ _ S p l s t Ω hΩ ν av v hi d
    let := estate l.ground
    obtain ⟨σ,w⟩ := Summit.issue v d av (h _ _ t.rankOne
      (fun j => by rw [t.air.panel_dim]; exact d _) _ hi)
    exact ⟨σ,hi,w⟩
  · exact fun a => a.2.1.sound.decorum sound a.2.1.armed a.2.1.epoch a.2.1.pennant

end OAI.NumberTheory.Langlands.LatticeModifications
