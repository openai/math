module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Pulse
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# A second receipt and another pulse
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ports

open Teller _root_.Filter
open scoped Ac Topology ENNReal

variable [Serre.Available.{0}] {I : Type}
    {U : UFrame I} {p : I → Film} {a : Ports p}

abbrev lower (a : Ports p) (e : ∀ i, Sb (a i).X) : Ports p :=
  fun i => { a i with hi := (a i).lo, lo := e i }

lemma second {d : ℝ}
    (h : Good U a)
    (e : ∀ i, Sb (a i).X)
    (r : Tendsto (fun i => (p i).ν ((a i).hi.defect (a i).lo)) U.f (𝓝 d))
    (s : Tendsto (fun i => (p i).ν ((a i).lo.defect (e i))) U.f (𝓝 d))
    (l : ((haze U p).depth _).push (a.hi U) = a.lo U)
    (k : ((haze U p).depth _).push (a.lo U) = (a.lower e).lo U) :
    Teller.Heartbeat h.sq ((haze U p).depth _) := by
  let b := a.lower e
  let t := (haze U p).depth (a.base U)
  have g : Good U b := by
    constructor
    · exact k.symm.trans_le ((t.push_mono h.incl).trans l.le)
    · exact k.le
    · rw [Fog.Finite, ← ν_gapObj]
      obtain ⟨z,hz⟩ := exists_gt d
      exact (haze.finite_iff ..).mpr ⟨z, s.eventually (ge_mem_nhds hz)⟩
  have len : len _ (pixel U a) = len _ (pixel U b) :=
    (tendsto_nhds_unique h.tendsto r).trans (tendsto_nhds_unique s g.tendsto)
  have source : t.push h.sq.hi = g.sq.hi := by
    rw [g.sq_hi,h.sq_hi]; exact l
  have m : h.sq.Carries g.sq t := by
    constructor
    · rw [g.sq_lo,h.sq_lo]; exact k.le
    · exact source.le
  obtain ⟨f,hf⟩ := (light_sat ..).full m.map
  have sm := m.square
  rw [← hf] at sm
  have fm : f.Monic := by
    apply (len_faithful _).monic_of_rk
    rw [len]
    exact (len_faithful _).epic_iff.mp ((light_sat ..).faithful.of_map_epic (sm.epic source))
  constructor
  · rw [h.sq_hi,h.sq_lo];exact l
  · intro x y r z
    apply (light_sat ..).exact.map_monic fm
    apply g.sq.uniq (sm r)
    rw [z,Mor.map_zero]
    exact g.sq.has_zero

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ports

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Teller Supply _root_.Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M} {a : Batch M.N} {x : Qty}

structure Repeats (s : Station I) (x : Qty) (P Q : Plate p) (d : ℝ) : Prop where
  high : OrdLE s x (P.push p.τ) Q
  low : OrdLE s x Q (P.push p.τ)
  price : ∀ A m, OrdMark s x A m → Tendsto (plateQuote s P Q A m) s.U.f (𝓝 d)

private lemma stamp (w : Swarm s x a) :
    ∃ g : Stamping a, Stamping.Valid s g ∧
      ∃ c, Tendsto (Stamping.mass s g) s.U.f (𝓝 c) := by
  obtain ⟨t,e⟩ := w.markers
  have dep {P : ∀ i, ((a i).idx → Marker) → Prop}
      (h : ∀ᶠ i in s.U.f, ∃ m, P i m) : ∃ m : Stamping a, ∀ᶠ i in s.U.f, P i (m i) :=
    ⟨fun i => Classical.epsilon (P i),h.mono fun _ hi => Classical.epsilon_spec hi⟩
  obtain ⟨g,h⟩ := dep e
  have m : ∀ᶠ i in s.U.f, Stamping.mass s g i ∈ Set.Icc 0 t := by
    filter_upwards [h] with i hi
    exact ⟨Finset.sum_nonneg fun _ _ =>
      mul_nonneg ((M.bench i).rank_nonneg _) ((s.s i).unit_pos _).le, hi.2⟩
  obtain ⟨c,-,hc⟩ := isCompact_Icc.ultrafilter_le_nhds
    (s.U.ultra.map (Stamping.mass s g)) (le_principal_iff.mpr m)
  exact ⟨g,h.mono (fun _ hi => hi.1),c,hc⟩

variable [Serre.Available.{0}]

private lemma descend {P Q : Plate p} {d} (h : Repeats s x P Q d)
    {r : Receipts M a} (R : Reckoning s p x r) (k : Compat s p.τ) :
    ((air s p).depth _).push (P.airClaim s r) = Q.airClaim s r := by
  have hi := (subtle_iff_air ..).mp (R.order h.high)
  have lo := (subtle_iff_air ..).mp (R.order h.low)
  rw [Plate.airClaim, Fog.depth_obj, ←Fuse.cut_push, Plate.airClaim, ←le_antisymm hi lo]
  have b := R.push P k
  exact le_antisymm ((subtle_iff_air ..).mp b.2) ((subtle_iff_air ..).mp b.1)

lemma Office.Rules.pulse {D : Type} {o : Office M D} {q : Sheet M.N D}
    (h : o.Rules s q) (v : Swarm s q.tag.width q.box)
    (r : Reckons s o.lamp) (k : Compat s o.lamp.τ)
    {N : Plate o.lamp} {d}
    (i : Repeats s q.tag.width (o.rate q false) (o.rate q true) d)
    (j : Repeats s q.tag.width (o.rate q true) N d) :
    Teller.Heartbeat h.good.sq ((air s o.lamp).depth _) := by
  obtain ⟨_,m,_,t⟩ := stamp v
  have R := r v h.auth
  exact Ports.second h.good (N.claim (Office.forms _ _))
    (R.rate i.price m t) (R.rate j.price m t) (descend i R k) (descend j R k)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
