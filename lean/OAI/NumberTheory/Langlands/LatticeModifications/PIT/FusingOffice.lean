module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ports
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber

/-!
# Office leases in air

On sheets with Rules (e.g., valuables under Laws), substitute valid
receipts freely for default forms. The lease is exactly preservation
of both cuts in air (respectively killing the ratio as well).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac Topology

variable {I D : Type} [Serre.Available.{0}]

namespace Ports

variable {p : I → Film} {U : UFrame I} {a : Ports p}

theorem good_of_cost
    (h : Tendsto (fun i => (p i).ν ((a i).lo.defect (a i).hi)) U.f (𝓝 0))
    (k : Tendsto (fun i => (p i).ν ((((p i).depth _).push (a i).hi).defect (a i).lo)) U.f (𝓝 0))
    (b : ∃ c, ∀ᶠ i in U.f, (p i).ν ((a i).hi.defect (a i).lo) ≤ c) : Good U a where
  incl := (haze.cut_le ..).mpr h
  deep := by
    unfold hi lo base
    rw [Fog.depth_obj, ← Fuse.cut_push]
    exact (haze.cut_le ..).mpr k
  finite := by
    rw [Fog.Finite, ← ν_gapObj]
    exact (haze.finite_iff U p _).mpr b

theorem Good.tendsto (h : Good U a) :
    Tendsto (fun i => (p i).ν ((a i).hi.defect (a i).lo)) U.f
      (𝓝 (len (amber U p).C (pixel U a))) := by
  have e := h.len_pixel.trans (ν_gapObj ..).symm
  have hf : (haze U p).Finite (a.gapObj U) := by
    rw [Fog.Finite, ← e]
    exact ENNReal.ofReal_ne_top
  have d := (haze U p).tendsto_cost_real _ hf
  rw [haze.cost_eq] at d
  rw [← ENNReal.toReal_ofReal ((len _).nonneg _), e]
  exact d

end Ports

namespace Office

variable {M : Machine I} (o : Office M D) (s : Station I)

abbrev airRoom (p : Sheet M.N D) (k : Bool) : Sb (o.airObj s p.box) :=
  (o.rate p k).airClaim s (forms M p.box)

namespace Rules

variable {o s} {p q : Sheet M.N D} (hp : o.Rules s p) (hq : o.Rules s q)

include hp

theorem good : (o.ports p).Good s.U :=
  Ports.good_of_cost hp.mono hp.deep hp.bounded

theorem tendsto_price :
    Tendsto (o.price p) s.U.f (𝓝 (len _ ((o.reader s.U).obj p))) :=
  hp.good.tendsto

theorem airClaim_eq (k : Bool) {r : Receipts M p.box} (hr : Receipts.Valid s.U r) :
    (o.rate p k).airClaim s r = o.airRoom s p k := by
  have h := (Tape.sends_iff_air ..).mp (hp.self k)
  rw [Viewer.tape_airMap, Viewer.airMap_id, Bool.or_false] at h
  simp only [Mor.aid_push] at h
  exact le_antisymm (h _ _ hr hp.auth) (h _ _ hp.auth hr)

theorem airRoom_le : o.airRoom s p true ≤ o.airRoom s p false :=
  hp.good.incl

include hq

theorem sends_iff (f : Tape M p.box q.box) (k k' : Bool) :
    f.Sends s (o.rate p k) (o.rate q k') ↔
      (f.airMap s o.lamp).push (o.airRoom s p k) ≤ o.airRoom s q k' := by
  rw [Tape.sends_iff_air]
  exact ⟨fun h => h _ _ hp.auth hq.auth,
    fun h _ _ h₁ h₂ => by rw [hp.airClaim_eq _ h₁, hq.airClaim_eq _ h₂]; exact h⟩

theorem fills_iff (f : Tape M p.box q.box) (k k' : Bool) :
    f.Fills s (o.rate p k) (o.rate q k') ↔
      o.airRoom s q k' ≤ (f.airMap s o.lamp).push (o.airRoom s p k) := by
  rw [Tape.fills_iff_air]
  exact ⟨fun h => h _ _ hp.auth hq.auth,
    fun h _ _ h₁ h₂ => by rw [hp.airClaim_eq _ h₁, hq.airClaim_eq _ h₂]; exact h⟩

theorem lets_iff (f : Tape M p.box q.box) (z : Bool) :
    o.lets s z p q f ↔
      ∀ k, (f.airMap s o.lamp).push (o.airRoom s p k) ≤ o.airRoom s q (k||z) :=
  forall_congr' fun _ => hp.sends_iff hq f _ _

theorem pass_iff (f : MX M p.box q.box) (z : Bool) :
    (o.lease s).pass z p q f ↔
      ∀ k, (o.airMap s f).push (o.airRoom s p k) ≤ o.airRoom s q (k||z) :=
  hp.lets_iff hq _ _

theorem pass_false_iff (f : MX M p.box q.box) :
    (o.lease s).pass false p q f ↔
      ∀ k, (o.airMap s f).push (o.airRoom s p k) ≤ o.airRoom s q k := by
  simpa only [Bool.or_false] using hp.pass_iff hq f false

theorem pass_true_iff (f : MX M p.box q.box) :
    (o.lease s).pass true p q f ↔
      (o.airMap s f).push (o.airRoom s p false) ≤ o.airRoom s q true := by
  rw [hp.pass_iff hq]
  refine ⟨fun h => h false, fun h k => ?_⟩
  cases k
  · exact h
  · exact ((o.airMap s f).push_mono hp.airRoom_le).trans h

variable {f g : MX M p.box q.box}

theorem pass_zero : (o.lease s).pass false p q 0 := by
  rw [hp.pass_false_iff hq, Viewer.airMap_zero]
  simp

theorem pass_add (a : (o.lease s).pass false p q f) (b : (o.lease s).pass false p q g) :
    (o.lease s).pass false p q (f+g) := by
  rw [hp.pass_false_iff hq] at a b ⊢
  rw [Viewer.airMap_add]
  intro k
  rw [Mor.push_le_iff]
  intro x hx
  rw [Mor.mem_pull, Mor.add_apply]
  exact Sb.add_mem _ (Mor.push_le_iff.mp (a k) hx) (Mor.push_le_iff.mp (b k) hx)

theorem pass_seq {r} (hr : o.Rules s r) {g}
    (a : (o.lease s).pass false p q f) (b : (o.lease s).pass false q r g) :
    (o.lease s).pass false p r (f.seq g) := by
  rw [hp.pass_false_iff hr, Viewer.airMap_seq]
  rw [hp.pass_false_iff hq] at a
  rw [hq.pass_false_iff hr] at b
  intro k
  rw [Mor.seq_push]
  exact ((o.airMap s g).push_mono (a k)).trans (b k)

theorem pass_false (a : (o.lease s).pass true p q f) : (o.lease s).pass false p q f := by
  rw [hp.pass_false_iff hq]
  rw [hp.pass_iff hq] at a
  rintro (_|_)
  · exact (a _).trans hq.airRoom_le
  · exact a _

theorem pass_same {z} (a : (o.lease s).pass z p q f) (h : f.Same s.U g) :
    (o.lease s).pass z p q g := by
  rw [hp.pass_iff hq] at a ⊢
  rwa [← Viewer.airMap_same _ _ h]

theorem square (a : (o.lease s).pass false p q f) :
    hp.good.sq.Square hq.good.sq (o.airMap s f)
      ((light s.U o.ink).map ((o.reader s.U).map p q f)) := by
  rw [hp.pass_false_iff hq] at a
  exact hp.good.square hq.good _ (a false) (a true)

end Rules

end Office
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
