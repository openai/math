module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Repad
public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Announce
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill.Gold

/-!
# Plucking a mill

Seasonal certification at singleton grains of an issue; extending
over charts and grain groups. Construct via Needle: on old grains
the binary arity is 1+1, on new grains can use arbitrary arities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open Dust Needle Packet
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {ρ : K → ℝ}
variable {m : Mill K Badge}
variable {r : Badges → ℕ+} {k : Key m} {F : Badges}

/-- Certified at all singletons. -/
def Plucked (r : Badges → ℕ+) (ρ : K → ℝ) (k : Key m) (F : Badges) : Prop :=
  ∀ j ∈ F.powerset, Certified (r j) ρ (k.pin {j} j)

theorem Plucked.ready (h : Plucked r ρ k F) {j} (s : j ∈ F.powerset) :
    Ready (r j) ρ (m.duo {j} j) :=
  (h _ s).ready

theorem Plucked.extend (h : Plucked r ρ k F) (b : Spigot.IsRank ρ)
    (v : m.Valid F) (l : m.Light ρ F) (a : k.Good F)
    {H j} (s : H ⊆ F.powerset) (t : j ∈ H) :
    Certified (r j) ρ (k.pin H j) := by
  have c : CatWords {j} (H.erase j) H :=
    ⟨by simp, by rw [Finset.singleton_union, Finset.insert_erase t]⟩
  exact (h _ (s t)).reaches b
    ⟨_, (v.rotor.strong.mul_iso c s).iso, l _ (c.right.trans s), a.move c s (by simp)⟩

section

variable {N : Ac.{0}} [Tensor N] {G : TFun K N}
variable {H : Finset Badges} {j : Badges} {d : ℕ+}

theorem Packet.Has.cast {p : Packet d (m.b.v j)} (h : p.Has (k.pin H j))
    (g : Chart m G) :
    ((p.map G.toSTFun).post (g.π j)).Has ((k.cast g).pin H j) := by
  obtain ⟨c, s, e⟩ := h
  exact ⟨_, s.zoom G.toSTFun (g.π j),
    (p.e_mapChannels c G.toSTFun 0).trans (congrArg G.map e)⟩

theorem Plucked.cast (h : Plucked r ρ k F)
    {ρ' : N → ℝ} (rG : ∀ X, ρ' (G X) = ρ X)
    {g : Chart m G} (q : g.Quotient F) : Plucked r ρ' (k.cast g) F := by
  intro i t
  obtain ⟨p, s, a⟩ := h i t
  exact ⟨_, (s.map G.toSTFun rG).post (g.π i) _
    (q.split (Finset.mem_powerset.mp t)), a.cast g⟩

end

section

variable {B : Bench} {H : Heart} {e : B.Eye H} {G : TFun K B.N} {g : Chart m G}

private theorem by_arrowEq {X : K} {v w : Spigot X} (h : ArrowEq v.val w.val) : v = w := by
  cases v
  cases w
  obtain rfl := h.src
  obtain rfl := h.eq
  rfl

theorem replaceWith [Law] (shop : Shop e G ρ)
    (b : Spigot.IsRank ρ) (w : Spigot.Supply ρ)
    (L : ℕ+ → K) (ribbon : ∀ d : ℕ+, (d : ℕ) * ρ (L d) = 1)
    (mv : m.Valid F) (ml : m.Light ρ F) (mh : m.Heated F)
    (gv : g.Valid F) (gs : g.weave.Sharp e.toll F)
    {old} (sub : old ⊆ F.powerset) (one : ∀ j ∈ old, r j = 1) :
    ∃ send, ∃ a : Repair g,
      Replaced e ρ ⟨F, old, send⟩ a ∧
      ∀ j ∈ F.powerset, ∃ p : Packet (r j) _,
        p.ribbon = (if j ∈ old then tUnit K else L (r j)) ∧
        p.Season ρ ∧ p.Has (a.key.pin {j} j) := by
  choose v hot using fun j => w (pipe (r j) (m.b.v j))
  let p := fun j => wide (r j) (m.b.v j) (v j) (L (r j))
  have s : ∀ j, (p j).Season ρ := fun j =>
    ⟨wide_fresh (hot j).hot _, (hot j).rank, ribbon _⟩
  let t : Request m := ⟨F, old, fun j => (p j).pin⟩
  have good : t.Good ρ :=
    ⟨sub, fun {j} _ _ => (s j).certified.sharp, fun {j} _ _ => (s j).certified.light b⟩
  obtain ⟨a, f⟩ := Law.replace shop good mv ml gv gs
  have u : ρ (tUnit K) = 1 :=
    (b.iso mv.rotor.strong.unit_iso.iso).trans (ml _ (Finset.empty_subset _))
  refine ⟨_, a, f, fun j sj => ?_⟩
  by_cases o : j ∈ old
  · rw [one j o]
    simp only [ite_eq_left o]
    have sub₁ := Finset.singleton_subset_iff.mpr sj
    have j1 : j ∈ ({j} : Finset Badges) := by simp
    let z := emitter (a.key.pin {j} j)
    refine ⟨Packet.unit z, rfl, season_unit u ⟨?_, f.light _ sub₁⟩,
      _, shows_unit _, (single_e _ _).trans (f.noTest sub₁ j1 o).symm⟩
    have c : z = m.duo {j} j :=
      by_arrowEq (f.keeps.turn (Finset.singleton_subset_iff.mpr o) j j1)
    rw [c]
    exact mh _ sub₁ _ j1
  · simp only [ite_eq_right o]
    exact (s j).reaches ((p j).has_pin) b (f.new sj o)

/-- Any arities on the new grains. Use `Plucked.cast _ shop.rank f.quotient`
on a resulting `Plucked` proof to pluck the receiver mill. -/
theorem replace [Law] (shop : Shop e G ρ)
    (b : Spigot.IsRank ρ) (w : Spigot.Supply ρ)
    (ribbon : ∀ d : ℕ+, ∃ D, (d : ℕ) * ρ D = 1)
    (mv : m.Valid F) (ml : m.Light ρ F) (mh : m.Heated F)
    (gv : g.Valid F) (gs : g.weave.Sharp e.toll F)
    {old} (sub : old ⊆ F.powerset) (one : ∀ j ∈ old, r j = 1) :
    ∃ send, ∃ a : Repair g,
      Replaced e ρ ⟨F, old, send⟩ a ∧
      Plucked r ρ a.key F := by
  choose L h using ribbon
  obtain ⟨send,a,f,p⟩ := replaceWith shop b w L h mv ml mh gv gs sub one
  refine ⟨send,a,f,fun j u => ?_⟩
  obtain ⟨q,_,s,has⟩ := p j u
  exact ⟨q,s,has⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
