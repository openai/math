module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Sock
public import OAI.NumberTheory.Langlands.LatticeModifications.Plinth.Grille
public import OAI.NumberTheory.Langlands.LatticeModifications.Judges

/-!
# A ticket at a ray root
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

structure Pass {k : ℕ} (N : Plinth r.v k) (i : I) where
  loupe : ((r.v i).quake k).Loupe N.reading
  start : S.clock.Osc → ℝ
  clear : (y k).Clear N.reading p (r.v0.tariff k) start
  lab : AutoSpace S.n F

namespace Pass

variable {k : ℕ} {N : Plinth r.v k} {i : I} (m : Pass N i)

abbrev pair := m.loupe.center

def band (w) := m.loupe.shell (m.start + w)

lemma here (w) : m.pair ∈ m.band w := m.loupe.center_mem _

lemma anti : Antitone m.band :=
  fun _ _ h => m.loupe.antitone_shell (add_le_add le_rfl h)

structure Tier (n : ℕ) : Prop where
  label : m.lab ∈ S.levels n
  tame (x) : x ∈ m.band 0 → x.Tether n

def rooted (β : I → ℝ) z :=
  m.band 0 ⊆ N.tower β z i

def real := m.lab ∈ N.addresses i

variable {A : Badges} (e : Plays A k)

abbrev sock (x : ((r.v i).quake k).Pair) (d : Badge → Offset S.n F) : r.poses A i := e.sock x m.lab d

abbrev seat : r.poses A i := m.sock e m.pair 1

variable {m} {x : ((r.v i).quake k).Pair}

lemma rides {w} (hx : x ∈ m.band w) (d) :
    (m.sock e x d).pair ⟨k,e.index⟩ ∈ m.band w :=
  (m.loupe.same_mem rfl _).mp hx

lemma tier {n} (h : m.Tier n) (hx : x ∈ m.band 0) (d) :
    (m.sock e x d).Tier n := by
  intro j
  rw [e.slot j]
  exact ⟨h.label, h.tame x hx⟩

lemma seatTier {n} (h : m.Tier n) : (m.seat e).Tier n :=
  tier e h (m.here _) _

lemma job {β z} (root : m.rooted β z) (live : m.real)
    (hx : x ∈ m.band 0) {d : Badge → Offset S.n F}
    (hd : ∀ a ∈ A, d a ∈ (S.chartAt (r.x a).style).cube (r.sideLen i a)) :
    ⟨i, m.sock e x d⟩ ∈ N.jobs r A β z := by
  obtain ⟨r, hr, a⟩ := live
  obtain ⟨r', hr', b⟩ := root (rides e hx d)
  cases Option.mem_unique hr hr'
  exact ⟨hd, e.index, r, hr, b, a⟩

end Pass

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
