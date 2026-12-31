module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pricing
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Nests
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Density
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab

/-!
# Extension of the shuttle law to all profiles on arcs

By rank density via the P1 regular-profile class. Gives also
that for any profile, sufficiently large-period retained auxiliary
radices are shuttles.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Valid

open ArithmeticIntersections Filter Profile _root_.MeasureTheory
open scoped NNReal

variable {R : Arith} {K : Sky} {S : Seat R K}
variable {p q : Nat.Primes} {F : Profile K.G} {v w : ℝ}

private lemma trim {D : Set (Profile K.G)} (hD : Dense D) (hp : 0 < F.mass) :
    F ∈ closure (D ∩ {G | G.mass < F.mass}) := by
  let H (t : ℝ≥0) := t • F
  nth_rw 2 [show F = H 1 by simp [H]]
  have h : Continuous H := continuous_id'.smul continuous_const
  have k : (1 : ℝ≥0) ∈ closure (Set.Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one,le_rfl⟩
  refine closure_minimal ?_ isClosed_closure
    (mem_closure_image h.continuousAt k)
  rintro _ ⟨t,ht,rfl⟩
  have m : (H t).mass < F.mass := by
    unfold H; rw [mass_smul]
    exact mul_lt_of_lt_one_left hp (by exact_mod_cast ht.2)
  exact (IsOpen.closure_inter
    (isOpen_lt continuous_mass continuous_const)) ⟨hD _,m⟩

variable [R.Ambient] [HaveTapeRank] [HaveTapeTransfer] [Arith.ChargeTensorAPI]
variable (s : S.Valid) (g : S.ReadLaw)
include s g

/-- Precise form allowing transfer to any coprime station. -/
public lemma stable (C : R.Bundle) (hq : q ∈ S.m.retained) (ha : Arc K q F)
    (hv : F.mass ≤ v) (h : v ≤ w) (hp : S.Station p)
    (cp : (S.P.place q).Coprime (S.P.place p)) :
    S.Shuttle C q v w p F := by
  have hu := s.phase.subset hq
  have hn := F.mass_nonneg.trans hv
  refine ⟨g.toGeneric, hp, hu, hv, h, fun a b => ?_⟩
  apply eq_of_le_of_rk_ge (hp.rad_aper g.toGeneric hu hn h a b)
  rw [hp.rk_sized g.toGeneric hv]
  rcases F.mass_nonneg.eq_or_lt with zero|pos
  · rw [← zero, zero_mul, mul_zero]
    exact rk_ap_bot.symm.trans_le (rk_mono bot_le)
  obtain ⟨x,y,c,len,hc,f⟩ := ha.slab
  let B : Profile K.G := slab x y c
  have bound (G : Profile K.G) (r : S.l.Regular G) (m : G.mass < F.mass) :
      Arith.width a b * ((F ⊓ G).mass * C.rank) ≤
        rk (S.radWin C q v w p a b (S.aper C w p a b F)) := by
    let H := G ⊓ B
    have l : S.l.Regular H :=
      r.inf s.phase.label s.phase.tape (s.phase.label.regular_slab s.phase.tape x y c)
    obtain ⟨_,price⟩ := s.quote_regular l
    have ah : Arc K q H := by
      refine ⟨_, _, len, .of_forall fun z hz => ?_⟩
      have hpos : 0 < H z := lt_of_le_of_ne (H.nonneg_apply z) (Ne.symm hz)
      obtain ⟨⟨i,j⟩,_⟩ := (le_slab hc).mp inf_le_right _ hpos
      exact ⟨i.le,j⟩
    have u := (s.priced price C).transfer s g hq ah
      ((mass_le_mass inf_le_left).trans_lt (m.trans_le hv)) h hp cp
    have e : (F ⊓ G).toFun ≤ᵐ[K.κ] H :=
      f.mono fun _ k => le_min (min_le_right ..) ((min_le_left ..).trans k)
    rw [← hp.rk_sized g.toGeneric (u.mono e).broad, ← (u.mono e).carry]
    exact rk_mono ((S.ferry_radWin ..).mono (hp.sp_mono _ _ _ _
      (g.slot_mono C (hn.trans h) (.of_forall fun _ => inf_le_left))))
  have cont : Continuous (fun G : Profile K.G =>
      Arith.width a b * ((F ⊓ G).mass * C.rank)) :=
    continuous_const.mul ((continuous_mass.comp
      (continuous_const.inf continuous_id')).mul continuous_const)
  rw [show F.mass = (F ⊓ F).mass by rw [inf_idem]]
  exact closure_minimal (fun G h => bound G h.1.1 h.2) (isClosed_le cont continuous_const)
    (trim (s.phase.separation.dense s.phase.label s.phase.tape) pos)

public lemma transferArc (C : R.Bundle) (hp : p ∈ S.m.retained)
    (hq : q ∈ S.m.retained) (ne : q ≠ p) (ha : Arc K q F)
    (hv : F.mass ≤ v) (h : v ≤ w) :
    S.Shuttle C q v w p F :=
  s.stable g C hq ha hv h (s.station hp)
    (s.phase.tape.places.coprime (s.phase.subset hq) (s.phase.subset hp) ne)

variable {G : Profile K.G} (C : R.Bundle) (hp : p ∈ S.m.retained)
    (hv : F.mass + G.mass ≤ v) (h : v ≤ w)
    (a b : ℝ) (e : S.P.Eval p)
include hp hv h

private lemma bigger :
    ∃ q, S.Shuttle C q v w p (F ⊔ G) := by
  obtain ⟨q, hq, ne, ha⟩ := (s.frequently_retained.and_eventually
    ((eventually_cofinite_ne p).and (eventually_arc K (F ⊔ G)))).exists
  exact ⟨q,s.transferArc g C hp hq ne ha ((mass_sup_le_add ..).trans hv) h⟩

public lemma lens_width :
    e.elength (S.lens C v p a b F G) = e.elength (S.lens C w p a b F G) := by
  obtain ⟨q,t⟩ := s.bigger g C hp hv h
  unfold lens aper
  rw [← g.rad_slot C t.use t.nonneg h F, ← g.rad_slot C t.use t.nonneg h G]
  exact t.elength_inf a b e (g.slot_mono C t.nonneg' (.of_forall fun _ => le_sup_left))
    (g.slot_mono C t.nonneg' (.of_forall fun _ => le_sup_right))

public lemma ele_width (k : e.ele (S.aper C w p a b F) (S.aper C w p a b G)) :
    e.ele (S.aper C v p a b F) (S.aper C v p a b G) := by
  obtain ⟨q,t⟩ := s.bigger g C hp hv h
  rw [← (t.mono (.of_forall fun _ => le_sup_left)).carry,
    ← (t.mono (.of_forall fun _ => le_sup_right)).carry]
  exact (S.ferry_radWin ..).ele k

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Valid
