module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Coach
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ballot
public import OAI.NumberTheory.Langlands.FundamentalCurve.PennantRates
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-! # Packaging coach, passage and pennant -/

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

variable {d : Depot a k}
variable {A : I → m.H.Bundle} {C : T.Bundle}

structure Ticket (d : Depot a k) (_ : Ballot a F l m l' m')
    (_ : Bridge a (Post.bundles d.ground A) C) where
  flag : Pennant Q L G
  valid : flag.Valid l' m'
  rank (w) : (flag.T w).rank = max (w + flag.shift) 0
  q : ∀ i, Cert k (A i)
  err (w) : Tendsto (fun i => (q i).err (w + d.c i)) U.f (𝓝 0)
  paper (w) : Bridge a (fun i => (q i).paper (w + d.c i)) (flag.T w)
  pay (w) {f} (hf : l.SlotOK 0 f) :
    Bridge a (Post.bundles (d.mail w f) A) (flag.slot w f)
  ev (w) {f} (hf : l.SlotOK 0 f) :
    (paper w).mor (pay w hf) (fun i => (q i).ev _ _) = flag.eval w f
  rad {p u w f} (hp : p ∈ t.uses) (le : u ≤ w) (hf : l.SlotOK 0 f) :
    (pay u hf).mor (pay w hf) (fun i => (q i).rad p _ _ _) = flag.rad p u w f
  res (w) {f g} (hf : l.SlotOK 0 f) (hg : l.SlotOK 0 g) (le : g ≤ f) :
    (pay w hf).mor (pay w hg) (fun i => (q i).res _ _ _) = flag.res w f g

namespace Ticket

variable {r : Ballot a F l m l' m'}
variable {b : Bridge a (Post.bundles d.ground A) C}
variable (x : d.Ticket r b)
variable {u w : ℝ} {f g : Profile G} {p : Nat.Primes}

def coach : d.Coach :=
  ⟨A,C,b,x.flag.slot,x.pay,x.q,x.err⟩

def onTape (w) : On x.coach w :=
  ⟨x.flag.T w,x.paper w⟩

lemma eval (w) (hf : l.SlotOK 0 f) : (x.onTape w).ev hf = x.flag.eval w f :=
  x.ev w hf

lemma res_eq (w) (hf : l.SlotOK 0 f) (hg : l.SlotOK 0 g) (le : g ≤ f) :
    x.coach.res w hf hg = x.flag.res w f g :=
  x.res w hf hg le

lemma rad_eq (hp : p ∈ t.uses) (le : u ≤ w) (hf : l.SlotOK 0 f) :
    x.coach.rad p u w hf = x.flag.rad p u w f :=
  x.rad hp le hf

private lemma box (h : 0 < L) (z : ℝ) : ∃ B : Box L, z < B.mass := by
  obtain ⟨y,hy⟩ := exists_gt (max z 0)
  refine ⟨⟨⟨0,L,h,by simp⟩,y/L,div_pos (max_lt_iff.mp hy).2 h⟩,?_⟩
  simpa [Box.mass, FBand.len, ne_of_gt h] using (max_lt_iff.mp hy).1

lemma faithful [SetupPricesAPI] (D : Box L) (le : w + x.flag.shift ≤ D.mass) :
    (x.flag.eval w D.profile).Monic := by
  apply ((x.flag.T w).monic_map_iff (x.flag.slot w D.profile) _).mp
  apply (len_faithful _).monic_of_rk
  refine le_antisymm ((len _).rk_le_src _) ?_
  change (x.flag.T w).rank ≤ _
  rw [x.rank, max_le_iff]
  refine ⟨?_,(len _).nonneg _⟩
  by_contra! lt
  obtain ⟨z,lo,hi⟩ := exists_between lt
  have pos : 0 < z := lt_of_le_of_lt ((len _).nonneg _) lo
  let E : Box L := ⟨D.band,z / D.band.len,div_pos pos D.band.len_pos⟩
  have fit : E ≤ D := ⟨le_rfl,(div_le_iff₀ D.band.len_pos).mpr (hi.le.trans le)⟩
  have mass : (E.profile (G := G)).mass = z := by
    simp [Box.mass_profile,E,Box.mass,D.band.len_pos.ne']
  have h := (x.valid.fair r.fair).prices.slots.valid
  have epi := h.eval_epic (h.ok_box E _) (mass.symm ▸ hi)
  have eq : (x.flag.slot w E.profile).rank = z := by
    rw [Pennant.slot, h.rank (h.ok_box ..), Tape.Label.slots_mult, x.valid.mult,
      one_mul, mass]
  apply lo.not_ge
  rw [← eq]
  have smaller := (len _).rk_epic ((x.flag.T w).epic_map (x.flag.slot w E.profile) epi)
  have ev := h.eval_res ⟨h.ok_box E _,h.ok_box D _,Box.profile_mono fit⟩ (pos.le.trans hi.le)
  refine smaller.ge.trans ?_
  rw [← ev, Bundle.map_seq (B := x.flag.slot w D.profile)]
  exact (len _).rk_seq_le_left ..

lemma lit [SetupPricesAPI] (w) : (x.onTape w).Lit := by
  obtain ⟨D,hD⟩ := box r.left.tape.pos (w + x.flag.shift)
  refine ⟨D.profile,k.box _ _,?_⟩
  rw [x.eval]
  exact x.faithful D hD.le

end Ticket
end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
