module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Soar
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hangar.Breeze

/-!
# Kite-leg test

Joint epimorphy with the depth powers, on the whole base wire
after each spotlight reel, suffices to carry isomorphisms
through all customer sleeves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Program

open scoped Ac
variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {b : I → Bench} {H D D' : I → Heart}
variable {e : ∀ i, (b i).Eye (H i)}
variable {G : Type} [AddCommGroup G] {R : ∀ i, Graded (b i).N G}
variable {m : Air U H} {n : Air U D} {n' : Air U D'} {p : Paper R}

theorem Contrast.iso {P : Program e m p n} {v : Reel e m p n'} {full}
    (h : P.Contrast v full) {r s : Strip e m} {f}
    (hf : r.Visible p s f)
    (hr : elen m.plan.cat r.obj ≠ ⊤) (hs : elen m.plan.cat s.obj ≠ ⊤)
    (he : ∀ x, ((P.play x).map r s f).IsIso) :
    (v.map r s f).IsIso := by
  apply Mor.Monic.isIso
  · have a := h.exact (r.visible_zero p r) hf hr (Mor.zero_seq ..) (fun x => by
      rw [Reel.map_zero, ExactA.iff_range, Mor.range_zero, (he x).monic.ker])
    rw [a.monic_iff, Reel.map_zero]
  · have a := h.exact hf (s.visible_zero p s) hs (Mor.seq_zero ..) (fun x => by
      rw [Reel.map_zero, ExactA.iff_range, Mor.ker_zero, (he x).epic.range])
    rw [a.epic_iff, Reel.map_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Program

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hangar
open Coat Punch
open scoped Ac

variable {I D ι : Type} {M : Machine I}
variable [AddCommGroup D] [Serre.Available.{0}]
variable (o : Office M D) (e : Edict M D ι)
variable {J : I → Heart} {n : Air e.st.U J} {P : Paper M.R}
variable (d : P.Storage)


abbrev Hull (x : Sheet M.N D) := ((Desk o e d).sleeve x).base

abbrev Spotlight (n : Air e.st.U J) (P : Paper M.R) :=
  Coat.Program (fun i => (o.lamp i).eye) (ridge e.st.U o.ink) P n

abbrev ZoomMap (v : Reading o e n P) (x y : Sheet M.N D) (f : MX M x.box y.box) :=
  v.map (Hull o e d x) (Hull o e d y) (o.ridgeMap e.st x y f)

abbrev ZoomLevel (v : Reading o e n P) (x : Sheet M.N D) (k : ℕ) :=
  v.map (Hull o e d x) (Hull o e d x) (ridge.level e.st.U o.ink (o.obj x.box) k)

def Flash (v : Reading o e n P) (x y : Sheet M.N D) (f : MX M x.box y.box) :=
  ∀ k, (Hull o e d y).Visible P (Hull o e d y)
    (ridge.level e.st.U o.ink (o.obj y.box) k) ∧
    (ZoomMap o e d v x y f).range ⊔ (ZoomLevel o e d v y k).range = ⊤

namespace Permit
variable {o e d} (s : Permit o e P)
include s

variable {x y : Sheet M.N D} {f : MX M x.box y.box}

theorem quote (a : Ticketed o e x y f) (h : Hoist o e.st x y f) (k) :
    (ridge e.st.U o.ink).card.Tie
      (o.ridgeCut e.st x k).quot (o.ridgeCut e.st y k).quot := by
  refine ridge.quoted (o.map f) h.lifts (o.footed ..) (o.footed ..) ?_
  rw [(s.tight a.source).cut, (s.tight a.target).cut]
  exact h.room k

theorem flash_iso {v : Reading o e n P}
    (a : Ticketed o e x y f) (h : Hoist o e.st x y f) (z : Flash o e d v x y f) :
    (v.map ((Desk o e d).strip x) ((Desk o e d).strip y) ((Desk o e d).map x y f)).IsIso := by
  refine v.iso (s.sense d a).sends ?_ ?_ ?_
  · have j := s.quote a h true
    rw [← o.ridge_lo,← o.ridge_lo] at j
    exact j
  · have j := s.quote a h false
    rw [← o.ridge_hi,← o.ridge_hi] at j
    exact j
  · obtain ⟨u,t⟩ := z (o.pitch e.st y)
    refine v.reaches u ?_ t
    change (ridge.level ..).range ≤ (o.ridgeSq e.st y).lo
    rw [o.ridge_lo]
    unfold ridge.level ridge.fly
    rw [← ULPlan.sub_range]
    exact ULPlan.sub_mono _ _ (fun i => buckle_foot ..)

theorem glare {w : Spotlight o e n P}
    {J' : I → Heart} {n' : Air e.st.U J'} {v : Reading o e n' P} {full}
    (c : w.Contrast v full)
    (a : Ticketed o e x y f) (h : Hoist o e.st x y f)
    (z : ∀ i, Flash o e d (w.play i) x y f) :
    (((Desk o e d).turns v).map x y f).IsIso := by
  let k := (c.iso ((Desk o e d).visible x y f)
    ((Desk o e d).tame x) ((Desk o e d).tame y)
    (fun i => s.flash_iso a h (z i))).iso
  exact ⟨k.inv,k.hom_inv,k.inv_hom⟩

end Permit
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hangar
