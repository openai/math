module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Bridge
public import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReady
public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev
public import OAI.NumberTheory.Langlands.DiscriminantBound
import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Berth
import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.DualSupply
import OAI.NumberTheory.Langlands.LFieldFrobenius
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Crossing into a coupled campaign
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open FinPlace _root_.Filter Panel Real

variable {F K : Type} [Field F] [NumberField F]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {i : ClosureHom ℚ F} {R : Rows (AbsGal F) K}
  {H : OpenSubgroup (AbsGal F)} {k : ℕ} {a : AbsGal F}
  {P : FinPlace F → Prop} {p : Pace} {n : ℕ}

namespace Berth

variable {t : Lights i R H k} (r : Berth t p n)

private theorem pulse {w g h} (hw : w ∈ r.b.P.active) (mg : g ∈ r.portico)
    (mh : h ∈ r.portico) (e : r.b.P.frob w g = h) :
    Signal R k n (r.rep g) (r.rep h) (t.ground w.val) ∧
      log (t.ground w.val).q = r.b.P.logP w := by
  rw [r.b.frob] at e
  have tag : badge i (t.L n) (r.rep h * (r.rep g)⁻¹) = w.val.arFrob ℚ := by
    rw [map_mul,map_inv,r.represented mh,r.represented mg,←e,mul_inv_cancel_right]
  obtain ⟨deg,x,hx⟩ := frobenius_label (t.over n) w.val
    (r.b.clear w hw w.val (restrict_rat _)) ⟨_,tag⟩ (t.ground w.val) rfl
  rw [r.b.logP,deg]
  obtain ⟨a,b,-⟩ := t.fine n (tag.trans hx.symm)
  exact ⟨⟨by rw [Lights.p_ground,deg],x,a,b⟩,rfl⟩

private theorem close {g x} (mh : g ∈ r.pier (badge i _ x)) :
    Close R k (p.s+1) (r.rep g) x := by
  have e := r.down (r.rep g)
  rw [r.represented (r.sub x mh)] at e
  obtain ⟨a,b,-⟩ := t.fine _ (e.symm.trans (r.pier_mem.mp mh))
  exact ⟨a,b⟩

include r in
private theorem cross (warm : Plume R H a P p) : Showers R k P p n := by
  have tpos : 0 < p.T := by linarith [r.b.fair.t,r.b.fair.T]
  refine ⟨r.b.fair,r.gap, fun Ω _ _ => ?_⟩
  obtain ⟨B,rate,E⟩ := (r.makes _ _ r.portico_many r.portico_reg
    (r.pier_many 1)).2 Ω _ (inv_pos.mpr tpos)
  obtain ⟨E⟩ := E
  refine ⟨{
    B := B
    rate := rate
    size := E.size
    c := E.c
    good := E.good
    fee := E.fee
    tax := E.tax
    low l := r.rep (E.low l)
    high h := r.rep (E.high h)
    early := ?_
    negative := ?_
    positive := ?_
  }⟩
  · intro g
    obtain ⟨l,d,h⟩ := E.early _ (r.pier_many (badge i _ g))
    refine ⟨{ I := l.I, L := l.out, tag := fun i => r.rep (l.tag i) },
      ⟨d,fun j => ?_⟩, fun i => r.close (l.tag i).2⟩
    obtain ⟨κ,f,N,m,n,d,ref,ref',hh⟩ := h j
    refine ⟨κ,f,N,m,n,d,ref,ref',fun i pos => ?_⟩
    obtain ⟨w,hw,lo,hi,e⟩ := hh i pos
    obtain ⟨sig,lp⟩ := r.pulse hw (r.sub _ (l.tag _).2) (E.high _).2 e
    exact ⟨_,sig,lp.symm ▸ lo,lp.symm ▸ hi⟩
  · obtain ⟨s,h,m⟩ := r.negative warm.1
    obtain ⟨M,o,lot⟩ := E.option s (fun w hw => ⟨(h w hw).1,(h w hw).2.2⟩) m
    refine ⟨M,o,fun i pos => ?_⟩
    obtain ⟨w,hw,e⟩ := lot i pos
    obtain ⟨⟨hw,lo,hi⟩,no,-⟩ := h w hw
    obtain ⟨sig,lp⟩ := r.pulse hw (r.sub_one (E.low _).2) (E.high _).2 e
    exact ⟨_,sig,lp.symm ▸ lo,lp.symm ▸ hi,no⟩
  · obtain ⟨f,h,u⟩ := r.positive warm.2
    refine ⟨f,h,fun j => ?_⟩
    obtain ⟨s,⟨h,m⟩,lab⟩ := u j
    obtain ⟨M,o,lot⟩ := E.option s (fun w hw => ⟨(h w hw).1,(h w hw).2.2⟩) m
    refine ⟨M,o,fun i pos => ?_⟩
    obtain ⟨w,hw,e⟩ := lot i pos
    obtain ⟨⟨act,lo,hi⟩,no,-⟩ := h w hw
    obtain ⟨sig,lp⟩ := r.pulse act (r.sub_one (E.low _).2) (E.high _).2 e
    refine ⟨⟨_,sig,lp.symm ▸ lo,lp.symm ▸ hi,no⟩,r.close ?_⟩
    rw [r.b.frob] at e
    rw [r.pier_mem,←e,map_mul,r.pier_mem.mp (E.low _).2,mul_one]
    exact lab w hw

end Berth

public theorem crossings [WaveReady] [PNT.Chebotarev] [PNT.DiscBound]
    (k : ℕ) (st : StableOn R H) (no : H.toSubgroup.Normal) (hf : R.rep.FinitelyRamified)
    (hs : ∀ᶠ v in degreeOne F, ¬ Hit H a v.aFrob → P v)
    (bad : ¬ Dyed H a P) :
    ∃ p, Rush p ∧ ∀ {C : ℝ}, 0 < C →
      ∀ᶠ j in U.f, Showers R k P (p j) ⌈C*(p j).T⌉₊ := by
  obtain ⟨t⟩ := lights k (ClosureHom.of (algebraMap ℚ F)) hf H
  obtain ⟨p,h,w⟩ := t.transfer no hs bad
  refine ⟨p,h,fun {C} hc => ?_⟩
  obtain ⟨B,g⟩ := t.growth
  have gp : ∀ᶠ j in U.f, (p j).s + 1 ≤ ⌈C*(p j).T⌉₊ := by
    growth [h.T,h.t,h.s,h.tT,h.st,hc]
  have little : ∀ᶠ j in U.f, exp (B*((p j).s + 2 : ℝ)) ≤ (p j).R := by
    growth unfold [Pace.R] [h.t,h.s,h.st]
  have pos : (0 : ℝ) < (t.L 0).d := by exact_mod_cast (t.L 0).d_pos
  filter_upwards [w,t.launch h hc,gp,little,t.clean h.big,h.room pos B,h.sharp st] with
    j warm launch gap little clean room sharp
  obtain ⟨b,makes⟩ := launch
  have ub := g ((p j).s+1)
  rw [Nat.cast_add_one,add_assoc,one_add_one_eq_two] at ub
  exact Berth.cross (t:=t)
    ⟨gap,b,makes,ub.trans little,clean,room.mono ub,sharp⟩ warm

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
