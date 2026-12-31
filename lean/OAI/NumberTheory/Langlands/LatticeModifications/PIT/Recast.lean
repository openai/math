module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Optic

/-!
# Retaking ports

Repeat years along a reindexing, changing high/low cuts as long as
they agree through fog. Gives pixel isomorphisms, natural on edges.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac
open Filter

variable [Serre.Available.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J} {p : I → Film}

namespace Ports

structure Sends (U : UFrame I) (a b : Ports p)
    (f : ∀ i, Mor (a i).X (b i).X) : Prop where
  hi : ((haze U p).fuse.map f).push (a.hi U) ≤ b.hi U
  lo : ((haze U p).fuse.map f).push (a.lo U) ≤ b.lo U

abbrev pull (a : Ports p) (r : J → I) : Ports (fun j => p (r j)) :=
  fun j => a (r j)

/-- Potentially different cuts on the same base. -/
structure Recut (a : Ports p) where
  cut : Bool → ∀ i, Sb (a i).X

namespace Recut

variable {a : Ports p}

abbrev ports (c : Recut a) : Ports p :=
  fun i => ⟨(a i).X, c.cut false i, c.cut true i⟩

structure Agrees (c : Recut a) (U : UFrame I) : Prop where
  hi : c.ports.hi U = a.hi U
  lo : c.ports.lo U = a.lo U

end Recut
end Ports

theorem Relay.PortsMatch.sends
    {q : J → Film} {R : Relay U p V q}
    {a b : Ports p} {a' b' : Ports q} {π₁ π₂}
    (h : R.PortsMatch a a' π₁) (k : R.PortsMatch b b' π₂)
    {f : ∀ i, Mor (a i).X (b i).X} {f' : ∀ j, Mor (a' j).X (b' j).X}
    (e : π₁ ≫ₐ R.af.map ((haze U p).fuse.map f) = (haze V q).fuse.map f' ≫ₐ π₂)
    (s : a.Sends U b f) : a'.Sends V b' f' :=
  ⟨Relay.sends h.hi k.hi e s.hi, Relay.sends h.lo k.lo e s.lo⟩

namespace Filmback

variable (r : V.Reindex U)

@[instance_reducible]
def campaign (p : I → Film) : AnnualRelay U p V (fun j => p (r j)) 1 where
  index := r
  year j := AF.id _
  exact _ := .id _
  short := Eventually.of_forall fun _ _ h => h
  nonneg := zero_le_one
  scale _ _ h := by rw [one_mul]; exact h.comp r.tendsto

abbrev run (p : I → Film) := (campaign r p).relay

def echo (p : I → Film) : AF (amber U p).C (amber V (fun j => p (r j))).C :=
  (run r p).step (amberPath p) (amberPath _)

theorem echo_scales : (echo r p).Scales 1 :=
  Relay.step_scales _ _ _ (campaign r p).scales

variable {X Y : ∀ i, (p i).C}

theorem run_map (f : ∀ i, Mor (X i) (Y i)) :
    (run r p).af.map ((haze U p).fuse.map f) =
      (haze V (fun j => p (r j))).fuse.map (fun j => f (r j)) :=
  AnnualRelay.map ..

theorem run_cut (S : ∀ i, Sb (X i)) :
    (run r p).af.sub ((haze U p).fuse.cut S) =
      (haze V (fun j => p (r j))).fuse.cut (fun j => S (r j)) := by
  refine (AnnualRelay.cut _ _).trans (congrArg _ ?_)
  funext j
  exact AF.id_sub _

open Ports

variable {a b : Ports p} (ha : a.Good U) (hb : b.Good U)
  {c : Recut (a.pull r)} {d : Recut (b.pull r)}
  (hc : c.Agrees V) (hd : d.Agrees V)

include hc in
theorem portsMatch : (run r p).PortsMatch a c.ports (aid _) where
  epic := (Mor.IsIso.aid _).epic
  hi := by
    rw [Mor.aid_pull, hc.hi]
    exact run_cut r _
  lo := by
    rw [Mor.aid_pull, hc.lo]
    exact run_cut r _

include ha hc in
theorem echo_good : c.ports.Good V :=
  (portsMatch r hc).good ha

include hc hd in
theorem echo_sends {f} (s : a.Sends U b f) :
    c.ports.Sends V d.ports (fun j => f (r j)) :=
  (portsMatch r hc).sends (portsMatch r hd)
    (by rw [Mor.aid_seq, Mor.seq_aid]; exact run_map r _) s

def echoIso : IsoA (echo r p (pixel U a)) (pixel V c.ports) :=
  ((portsMatch r hc).iso ha).symm

theorem echo_flash {f} (s : a.Sends U b f) :
    (echo r p).map (flash U a b f) ≫ₐ (echoIso r hb hd).hom =
      (echoIso r ha hc).hom ≫ₐ flash V c.ports d.ports (fun j => f (r j)) := by
  rw [eq_comm, IsoA.hom_seq_eq_iff, eq_comm, ← Mor.seq_assoc, IsoA.seq_hom_eq_iff]
  exact (portsMatch r hc).flash_natural (portsMatch r hd) ha hb _ _
    (by rw [Mor.aid_seq, Mor.seq_aid]; exact run_map r _) s.hi s.lo

end Filmback

section Bind

variable {L : I → Type} {T : ∀ i, UFrame (L i)}
variable {q : Sigma L → Film}

theorem haze.bind_cut_le {X : ∀ z, (q z).C} {S S' : ∀ z, Sb (X z)}
    (h : ∀ᶠ i in U.f,
      (haze (T i) (fun j => q ⟨i,j⟩)).fuse.cut (fun j => S ⟨i,j⟩) ≤
      (haze (T i) (fun j => q ⟨i,j⟩)).fuse.cut (fun j => S' ⟨i,j⟩)) :
    (haze (U.bind T) q).fuse.cut S ≤ (haze (U.bind T) q).fuse.cut S' := by
  rw [haze.cut_le]
  intro s hs
  exact h.mono fun i hi => (haze.cut_le ..).mp hi hs

theorem haze.bind_cut_eq {X : ∀ z, (q z).C} {S S' : ∀ z, Sb (X z)}
    (h : ∀ᶠ i in U.f,
      (haze (T i) (fun j => q ⟨i,j⟩)).fuse.cut (fun j => S ⟨i,j⟩) =
      (haze (T i) (fun j => q ⟨i,j⟩)).fuse.cut (fun j => S' ⟨i,j⟩)) :
    (haze (U.bind T) q).fuse.cut S = (haze (U.bind T) q).fuse.cut S' :=
  le_antisymm (haze.bind_cut_le (h.mono fun _ => Eq.le))
    (haze.bind_cut_le (h.mono fun _ => Eq.ge))

namespace Ports

abbrev row (a : Ports q) (i) : Ports (fun j => q ⟨i,j⟩) := a.pull (Sigma.mk i)

variable {a : Ports q}

abbrev Recut.row (c : Recut a) (i) : Recut (a.row i) :=
  ⟨fun k j => c.cut k ⟨i,j⟩⟩

theorem Recut.agrees_of_row {c : Recut a}
    (h : ∀ᶠ i in U.f, (c.row i).Agrees (T i)) : c.Agrees (U.bind T) :=
  ⟨haze.bind_cut_eq (h.mono fun _ hi => hi.hi), haze.bind_cut_eq (h.mono fun _ hi => hi.lo)⟩

end Ports

end Bind

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
