module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Audition

/-! # The passed raw data satisfy all the tape laws -/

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

open Filter Topology
variable {I : Type} {U : UFrame I} {k : Kit l m} {B : Batch I k}
variable {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}

namespace Session

variable (s : Session B a Q)
variable {p q : Nat.Primes} {u v w : ℝ} {A C D : Box L}
variable [GoodModelAPI]

private lemma res_self (A w) : s.tape.res A A w = aid _ :=
  (s.res ..).uniq (Canopy.drops_id _) (Eventually.of_forall fun i =>
    (B.q i).res_self (k.box ..))

private lemma res_res (w) (hc : C ≤ A) (hd : D ≤ C) :
    s.tape.res A C w ≫ₐ s.tape.res C D w = s.tape.res A D w :=
  ((s.res ..).seq (s.res ..)).uniq (s.res ..) (Eventually.of_forall fun i =>
    (B.q i).res_res (k.box ..) (k.box ..) (k.box ..)
      (Box.profile_mono hc) (Box.profile_mono hd))

lemma ev_res (w) (hc : C ≤ A) :
    s.tape.ev A w ≫ₐ s.tape.res A C w = s.tape.ev C w :=
  ((s.ev ..).seq (s.res ..)).uniq (s.ev ..) ((s.wide w).mono fun i hi =>
    (B.q i).ev_res (k.box ..) (k.box ..) (Box.profile_mono hc) hi)

lemma radT_self (hp : p ∈ t.uses) (u) : s.tape.radT p u u = aid _ :=
  (s.radT ..).uniq (Canopy.drops_id _) ((s.wide u).mono fun i =>
    (B.q i).radT_self hp)

lemma radT_trans (hp : p ∈ t.uses) (hu : u ≤ v) (hv : v ≤ w) :
    s.tape.radT p u v ≫ₐ s.tape.radT p v w = s.tape.radT p u w :=
  ((s.radT ..).seq (s.radT ..)).uniq (s.radT ..) ((s.wide u).mono fun i hi =>
    (B.q i).radT_trans hp hi (by linarith) (by linarith))

lemma radT_comm (hp : p ∈ t.uses) (hq : q ∈ t.uses) {v'}
    (hv : u ≤ v) (hv' : u ≤ v') (e : v-u = w-v') :
    s.tape.radT p u v ≫ₐ s.tape.radT q v w = s.tape.radT q u v' ≫ₐ s.tape.radT p v' w :=
  ((s.radT ..).seq (s.radT ..)).uniq ((s.radT ..).seq (s.radT ..)) ((s.wide u).mono fun i hi =>
    (B.q i).radT_comm hp hq hi (by linarith) (by linarith) (by linarith))

lemma radT_ev (A) (hp : p ∈ t.uses) (hu : u ≤ w) :
    s.tape.radT p u w ≫ₐ s.tape.ev A w = s.tape.ev A u ≫ₐ s.tape.radS p A u w :=
  ((s.radT ..).seq (s.ev ..)).uniq ((s.ev ..).seq (s.radS ..)) ((s.wide u).mono fun i hi =>
    ((B.q i).ev_rad (k.box ..) hp hi (by linarith)).symm)

variable {x y : ℝ} {j : ℤ}

lemma ev_cross (w) (hp : p ∈ t.uses) (h : Cross p j A C x y) :
    (Q.reduce p x y).map (s.tape.ev A w) ≫ₐ s.tape.cross p A C w x y =
      (Q.reduce p x y).map (s.tape.ev C w) := by
  have e := (s.ev A w).cross (s.window p) x y (s.ev C w) (fun _ => aid _)
    (fun i => (B.q i).cross p A C _ x y) ((s.wide w).mono fun i hi =>
      ((B.q i).cross_ev hp h hi).trans (Mor.aid_seq _).symm)
  rw [Canopy.cross_aid,Mor.aid_seq] at e
  exact e

theorem valid [HaveTapeDepth] : s.tape.Valid where
  mult_pos := zero_lt_one
  neutral _ := s.tape_neutral _
  rank hw := (s.tape_size hw).trans (one_mul _).symm
  places := s.places
  pos := k.tape.pos
  short := k.tape.short
  sparse := k.tape.sparse
  rankS A w := (s.wall_size A w).trans (one_mul _).symm
  res_self := s.res_self
  res_res := s.res_res
  ev_res hc _ := s.ev_res _ hc
  radT_self hp _ := s.radT_self hp _
  radT_trans hp _ := s.radT_trans hp
  radT_comm hp hq _ := s.radT_comm hp hq
  radS_self A u hp :=
    (s.radS ..).uniq (Canopy.drops_id _) (Eventually.of_forall fun i =>
      (B.q i).rad_self (k.box ..) hp)
  radS_trans A _ _ _ hp hu hv :=
    ((s.radS ..).seq (s.radS ..)).uniq (s.radS ..) (Eventually.of_forall fun i =>
      (B.q i).rad_trans (k.box ..) hp (by linarith) (by linarith))
  radS_comm A _ _ _ _ hp hq hv hv' e :=
    ((s.radS ..).seq (s.radS ..)).uniq ((s.radS ..).seq (s.radS ..))
      (Eventually.of_forall fun i =>
        (B.q i).rad_comm (k.box ..) hp hq (by linarith) (by linarith) (by linarith))
  radS_res hp hc hu :=
    ((s.radS ..).seq (s.res ..)).uniq ((s.res ..).seq (s.radS ..))
      (Eventually.of_forall fun i =>
        (B.q i).rad_res (k.box ..) (k.box ..) (Box.profile_mono hc) hp (by linarith))
  radT_ev A _ _ hp _ := s.radT_ev A hp
  twoPrime := s.two
  sharp A _ _ hp := s.sharp A hp
  lower A _ _ hp := s.lower A hp
  price := by
    obtain ⟨c,h⟩ := k.tape.price
    rw [k.mult] at h
    exact ⟨c,fun A w => (s.discount A w).trans (h A w)⟩
  period hh _ _ _ hp part len e _ := by
    subst_vars
    exact s.chime hp ⟨_,_,_,part,len,_,hh⟩ _ _
  ev_cross hp h _ := s.ev_cross _ hp h
  radS_cross {p q j A C u w x y} hp hq h hu :=
    (s.radS q A u w).cross (s.window p) x y (s.radS q C u w)
      (fun i => (B.q i).cross p A C _ x y) (fun i => (B.q i).cross p A C _ x y)
      (Eventually.of_forall fun i => (B.q i).cross_rad hp h hq (by linarith))

end Session
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
