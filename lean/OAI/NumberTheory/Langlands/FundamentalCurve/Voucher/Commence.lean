module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Ticket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Postal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationMore

/-! # Issuing a ticket from a prepared passenger -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

namespace Depot
open Filter Topology
variable {I : Type} {U : UFrame I}
variable {k : Kit l m}
variable {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}
variable {t' : Tape Q L} {l' : t'.Label G} {m' : PrimeMotion Q G} {F : Map R T}
variable (r : Ballot a F l m l' m')

private structure Booth {A : I → m.H.Bundle} (q : ∀ i, Cert k (A i))
    (flag : Pennant Q L G) (a : Passage U (fun _ => R) T) (c : ℝ → I → ℝ) where
  paper (w) : Bridge a (fun i => (q i).paper (c w i)) (flag.T w)
  pay (w) {f} (hf : l.SlotOK 0 f) :
    Bridge a (fun i => (J (c w i) f).bundle (A i)) (flag.slot w f)
  ev (w) {f} (hf : l.SlotOK 0 f) :
    (paper w).mor (pay w hf) (fun i => (q i).ev _ _) = flag.eval w f
  rad {p u w f} (hp : p ∈ t.uses) (le : u ≤ w) (hf : l.SlotOK 0 f) :
    (pay u hf).mor (pay w hf) (fun i => (q i).rad p _ _ _) = flag.rad p u w f
  res (w) {f g} (hf : l.SlotOK 0 f) (hg : l.SlotOK 0 g) (le : g ≤ f) :
    (pay w hf).mor (pay w hg) (fun i => (q i).res _ _ _) = flag.res w f g

variable (d : Depot a k) {C : T.Bundle} {z : ℝ}

variable [GoodModelAPI]
variable [LimitSpecAPI]
variable [SampleAPI] [EvalMPAPI] [EvalRank]
variable [SetupPricesAPI] [RatesAPI]

private lemma of_scene {B : Batch I k} (s : Scene B a Q)
    (center : ∀ i, B.b i = -z + d.c i)
    (err : ∀ w, Tendsto (fun i => (B.q i).err (w + d.c i)) U.f (𝓝 0))
    (b : Bridge a (Post.bundles d.ground B.X) C) :
    ∃ x : d.Ticket r b, x.flag.shift = z := by
  have rank (w) : (s.tape.T w).rank = max w 0 :=
    tendsto_nhds_unique (s.paper w).tendsto_rank (s.toLive.roll_rank w)
  have booth : Nonempty (Booth B.q (s.pennant z) a (fun w i => w + d.c i)) := by
    have e : (fun w i => w + d.c i) = (fun w i => B.b i + (w + z)) := by
      funext w i; rw [center]; ring
    rw [e]
    refine ⟨⟨fun w => s.paper (w + z), fun w _ => s.postal r (w + z), ?_,
      fun hp le hf => s.postal_rad r hp (by gcongr) hf,
      fun w _ _ hf hg le => s.postal_res r _ hf hg le⟩⟩
    intro w f hf
    rcases le_total 0 (w + z) with hw|hw
    · exact s.postal_ev r hw hf
    have h := T.rank_eq_zero.mp ((rank (w + z)).trans (max_eq_right hw))
    exact (s.tape.T (w + z)).map_injective ((s.pennant z).slot w f)
      ((h.eq_from _).trans (h.eq_from _).symm)
  obtain ⟨e⟩ := booth
  exact ⟨⟨_,s.pennant_valid r z,fun w => rank _,B.q,err,e.paper,e.pay,e.ev,e.rad,e.res⟩,rfl⟩

lemma issue [SceneAPI] {A : I → m.H.Bundle} (b : Bridge a (Post.bundles d.ground A) C)
    (peak : Peaks U.f (Post.bundles d.ground A) (fun _ => z))
    (q : ∀ i, Cert k (A i))
    (err : ∀ w, Tendsto (fun i => (q i).err (w + d.c i)) U.f (𝓝 0)) :
    ∃ x : d.Ticket r b, x.flag.shift = z := by
  let B : Batch I k := ⟨A,q,fun i => -z + d.c i⟩
  have h (i) : Post.bundles d.ground A i = (B.ground i).shift d.v (d.c i / d.v.weight) :=
    m.D.twist_bundle ..
  have live : B.Live U := by
    refine ⟨tendsto_atTop_add_const_left _ _ d.tall,err _,⟨?_,?_⟩⟩
    · refine peak.rank.congr fun i => ?_
      rw [h, Bundle.rank_eq_rk, Bundle.rank_eq_rk]
      exact d.v.rk_shift ..
    · refine peak.dAbs.congr fun i => ?_
      rw [h, Bundle.dAbs_shift, mul_div_cancel₀ _ d.v.weight_pos.ne']
      congr 1; dsimp [B]; ring
  let := r.ambient
  obtain ⟨s⟩ := SceneAPI.exists_scene live
    (fun p => r.diag.some.place (r.place p)) (r.uses.symm ▸ r.right.tape.places)
  exact of_scene r d s (fun _ => rfl) err b

end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
