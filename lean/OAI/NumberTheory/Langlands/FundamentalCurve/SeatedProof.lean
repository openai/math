module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Inn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Cortege
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.KitProof
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Usher
public import OAI.NumberTheory.Langlands.FundamentalCurve.Raise.RaisePad
public import OAI.NumberTheory.Langlands.FundamentalCurve.BallotAPI.RenewalBallotAPI
public import OAI.NumberTheory.Langlands.ED.Mix.FairAPI.FairAPI

/-! # Seating and renewal -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Voucher ED

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable [DeviationAPI] [EvalMPAPI]
variable [SetupPricesAPI] [RatesAPI]
variable [Mix.FairAPI] [ProvisionAPI]

section

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
variable {I : Type} {U : UFrame I} [U.CI]
variable {T : Arith} {Q : PrimePlaces T} [T.Ambient] {a : Passage U (fun _ => R) T}
variable {t' : Tape Q L} {l' : t'.Label G} {m' : PrimeMotion Q G} {F : Map R T}
variable {s : Scalar R} {s' : Scalar T} (r : ScalarBallot a F l m s l' m' s')
include r

variable {d : Type} [Fintype d] {D : Raise I m false d} [LiftRules a]

private lemma renew
    {J : Padding I m false} (j : J.Valid a D.v)
    {P : Parade Q L G d} (p : P.Valid l' m' s')
    (e : Seated a m false l l' (D.c + J.c) (D.lined J).X P)
    (shift : P.shift = D.r) :
    D.Renews a l' m' s' P := by
  refine ⟨p,shift,?_⟩
  intro x v u h w g hg hp
  obtain ⟨_, _, _, _, y, ref, hb, rfl⟩ := h.lands
  have ha : s'.Horizontal (P.slot w g) :=
    ⟨p.slot w hg, hp.trans_eq (((p.obj 0).fair_slot r.fair (w := w) (hg.all_width _)).1.symm)⟩
  have fair : Fair l m := ⟨r.left,r.source⟩
  refine Mix.FairAPI.pairing fair.provision r.right_valid x y (D.lined J).X D.v (D.c + J.c)
    w (r.fair_rates.slotOK.symm ▸ hg) ha ⟨e.landing w hg⟩ hb ref h.continuous ?_
  intro z t hz _
  obtain ⟨_,lands,ok,_,eq⟩ := (h.lined r.right_valid j).pair hz
  exact ⟨_,ok,lands,eq⟩

variable [RelAPI]
variable {k : Kit l m}

private lemma launch (d : D.Valid a s')
    {v : R.Place} {c : I → ℝ} (hv : D.v = v) (hc : D.c = c)
    (n : Inn a k v c)
    (h : ∀ W, n.Ready r.toBallot (fun i => D.X i W)) :
    ∃ C : n.depot.Cortege r (D.lined n.pad).X, D.Renews a l' m' s' C.parade := by
  subst v c
  obtain ⟨A,⟨b⟩,ha,firm⟩ := (d.lined r.right_valid n.valid).lands
  choose x eq using fun W => (h W).issue (b.bridge W) (firm W)
  let C : n.depot.Cortege r (D.lined n.pad).X :=
    ⟨A,b,x,fun W => (firm W).deg.trans (eq W).symm,(eq 0).trans d.zero⟩
  exact ⟨C,renew r n.valid (C.valid ha) C.seated (funext eq)⟩

end

variable [RelAPI]
variable [KernelAPI] [Jet.SpecializationAPI] [Jet.ExtendedDegreeAPI]
variable [BookingAPI]

public theorem BallotAPI.complete : BallotAPI where
  many r _ _ D d v c hv hc := by
    let := r.source
    let := r.ambient
    obtain ⟨n,h⟩ := BookingAPI.book (kit ⟨r.left,r.source⟩) r.toBallot v c
      (fun (p : _ × _) i => (D p.1).X i p.2)
    choose C renews using fun k => launch r (d k) (hv k) (hc k) n (fun W => h (k,W))
    exact ⟨n.pad, _, fun k => (C k).seated, n.valid, renews,
      fun k b W V => ((C k).x W).carries ((C b).x V)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
