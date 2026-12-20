module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Depth

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix WeierstrassCurve

variable {p q : Nat.Primes} {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ_[q]} {V : GRep p}

variable {P Q : Pt (gulf W)}

abbrev Ash (P : Pt (gulf W)) := P ∉ coast W

lemma Ash.ne (h : Ash P) : P ≠ 0 := fun e => h (e.symm ▸ (coast W).zero_mem)

lemma Ash.neg (h : Ash P) : Ash (-P) := (coast W).neg_mem_iff.not.mpr h

namespace Hinge

lemma offshore {D : WeierstrassCurve (ZMod q.val)} (h : Hinge D) :
    Hinge (island D (kL q)) := (map_iff _).mpr h

variable (s : Hinge (shoal W))
include s

lemma ash (h : Ash P) : (spray q).Wet P 0 0 := by
  have hd : ¬(spray q).Disk P :=
    fun e => h ⟨0,Lagoon.spec_zero_iff.mpr e⟩
  obtain ⟨x,y,he⟩ := (sea W).exists_wet hd
  have eq := (sea W).equation_wet he
  by_cases hx : x = 0
  · rwa [hx,s.offshore.y_zero eq hx] at he
  have hn := s.offshore.smooth eq hx
  exact (h ⟨Pt.ofNS hn, .inr ⟨Pt.ofNS_ne _,he⟩⟩).elim

lemma ash_of (h : (spray q).Wet P 0 0) : Ash P := by
  rintro ⟨P',hp⟩
  have hn : P' ≠ 0 := hp.zero_iff.not.mpr h.not_disk
  exact s.offshore.x_ne hn ((hp.wet hn).x.unique h.x)

lemma ash_act (h : Ash P) (g : GLoc q) : Ash (ride g P) := by
  apply s.ash_of
  have he := s.ash h
  exact ⟨(ride_zero_iff g).not.mpr h.ne,
    by rw [ride_x,spray_zero,norm_gloc]; exact spray_zero.mp he.x,
    by rw [ride_y,spray_zero,norm_gloc]; exact spray_zero.mp he.y⟩

lemma ash_dy (h : Ash P) : (spray q).Res P.dy 0 := by
  rw [Pt.dy_eq_sub h.ne]
  simpa using (s.ash h).y.sub (s.ash h.neg).y

lemma ash_chord (hp : Ash P) (hq : Ash Q) (ha : Ash (P+Q)) {m}
    (c : Pt.Chord P Q m) : ∃ a, Root (isle W) a ∧ (spray q).Res m a := by
  have h₁ := (s.ash hp).x
  have h₂ := (s.ash hq).x
  have h₃ := (s.ash ha).x
  obtain ⟨a,hm⟩ := (sea W).slope_bdd c h₁.bdd h₂.bdd h₃.bdd
  have e := (spray q).transfer c.x_add h₃
    (((((hm.pow 2).add ((sea W).a₁.mul hm)).sub (sea W).a₂).sub h₁).sub h₂)
  rw [sub_zero,sub_zero] at e
  exact ⟨a,e.symm,hm⟩

end Hinge

lemma Buoy.ash_twice (b : Buoy W V) (ht : P ∈ sprayTor p W) (hp : Ash P) :
    Ash (P+P) := by
  obtain ⟨j,hj⟩ := b.twice_preimage ht
  exact fun h => hp (hj ▸ (coast W).nsmul_mem h j)

end OAI.NumberTheory.RankCircuits.XL.Reef
