module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Tunnel
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Irrigate
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Award

/-!
Tunnel implies payment via fair funding.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {X Y Z : Face}
variable [Serre.Available.{0}]

variable {ι : Type} {C D : TriCat.{0}} {E L : Ac.{0}}
variable [Abel E] [Abel L] [Measured L]
variable {c : Rider x U m Y} {r : Sun C D ι E L} {z : AF c.G L} {A : C}

namespace Post

section
variable {P : Post c} {k : Pack (c := c)} {t : ℚ}
local notation "B" => P.farm k t

variable {g : c.V} {h : Gate c ((P.farm k t).whole g)}

private def ticket (good : h.Good)
    (i : Mor (r.read A) (z (c.val h.seat))) (m : i.Monic) :
    (P.farm k t).Ticket r.s r.F r.e z A g :=
  ⟨i ≫ₐ z.map h.route, m.seq (z.iso good.2.iso).hom_monic⟩

private lemma accepts (good : h.Good)
    {i : Mor (r.read A) (z (c.val h.seat))} (e : Ector c r z i)
    (further : ∀ v, (B).Seed v (B).c → ∀ f : (B).hedge.Arrow v g,
       ∃ j : Gate c ((B).whole v), j.Good ∧ j.Moves h ((B).carry f.shoot)) :
    (ticket good i e.monic).Accepts := by
  intro v vs f ε pos
  obtain ⟨j, jg, a, eq⟩ := further v vs f
  obtain ⟨l, ⟨u, um, ue⟩, fill⟩ := e.nearly good.1 jg.1 ε pos
  let band := Band c (c.width h.seat) (c.width j.seat)
  have p : band j.seat := ⟨jg.1, .inr rfl⟩
  have q : band h.seat := ⟨good.1, .inl rfl⟩
  obtain ⟨w, we, -⟩ := l.ride p q a
  refine ⟨_, _, ticket jg _ (l.bib p).monic, ticket good _ (l.bib q).monic, w, u,
    l.bright p, ?_, um, ?_, ?_, ?_⟩
  · obtain ⟨a, h, l⟩ := l.bright q
    have h0 : a ≤ 0 := fun i => (h i).le
    exact fun _ hu => l (h0.trans hu)
  · change r.map u ≫ₐ (_ ≫ₐ _) = i ≫ₐ _
    rw [← Mor.seq_assoc, ue]
  · change r.map w ≫ₐ (_ ≫ₐ _) = (_ ≫ₐ _) ≫ₐ _
    rw [← Mor.seq_assoc, we, Mor.seq_assoc, ← AF.map_seq, eq, AF.map_seq, ← Mor.seq_assoc]
    rfl
  · exact ((len L).monic_le (z.iso jg.2.iso).symm.hom_monic).trans fill

end

theorem Tunnel.pays [FairFundAPI] {P : Post c} (p : P.Tunnel) : P.Pays where
  here := p.good.1
  route := p.good.2
  swell := p.swell
  relates := by
    intro s good ι C D E L _ _ _ _ r z n l e pos scale path A T q src tgt i ector covers b budget
    apply close
    intro ε εp
    have h := good.cont.const_mul P.mass |>.const_mul (l / n)
    obtain ⟨t, tp, ts, wide, tax⟩ := show
      ∃ t : ℚ, 0 < t ∧ t < 1 ∧ s.wide (t•P.width) ∧
      l / n * (P.mass * s.pay P.width) - ε < l / n * (P.mass * s.pay (t•P.width))
      from ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
        (Eventually.and (show ∀ᶠ t : ℚ in 𝓝[<] 1, t < 1 from self_mem_nhdsWithin) (good.near.and
          (h.eventually (lt_mem_nhds (sub_lt_self _ εp)))))).exists
    obtain ⟨k, h, u⟩ := p.dig t tp ts
    let farm := P.farm k t
    have ewd : farm.x - farm.c = t•P.width := by
      change P.width - ((1 - t)•P.width) = _
      rw [sub_smul, one_smul, sub_sub_cancel]
    apply FairFundAPI.relates (k := s.pay (farm.x - farm.c)) h.toFair path e pos scale src tgt
    · intro g seed
      let w := wager (r := r) (c := c) (Z := P.Z) (A := A) scale.exact good (r.e.sub (r.s.map 0 q).ker)
      obtain ⟨h', gd, ⟨j, ej, cj⟩, next⟩ := u w ⟨i, ector, covers⟩ g seed
      obtain ⟨_, sw⟩ := p.swell
      rw [← ewd] at wide
      have d := white sw.white tp
      rw [← ewd] at d
      exact ⟨h.fund good wide sw.white d seed, ticket gd j ej.monic, cj, accepts gd ej next⟩
    · apply budget.trans
      rw [ewd, mul_comm (s.pay (t•P.width)), add_assoc]
      exact add_le_add (le_refl b) (sub_le_iff_le_add'.mp tax.le)

end Post
end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
