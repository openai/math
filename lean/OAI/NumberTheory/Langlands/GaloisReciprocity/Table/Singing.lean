module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Chamber.Whistle
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Charge
import OAI.NumberTheory.Langlands.Biscore.BiscoreSplit

/-!
# Shear approximation uniformly on sectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

/-- Cone comparison spending a strict buffer h. -/
lemma cone {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {F G H : Score L} (e : H + F = H + G) {s t u v} (h : u+v < s+t) :
    F.ge s ⊓ H.ge t ≤ G.ge u ⊔ H.ge v := by
  rw [add_comm] at h
  refine (earn inf_le_right inf_le_left).trans ?_
  rw [e,add_comm t]
  refine ((H+G).ge_le_gt h).trans ?_
  rw [Score.gt_add]
  refine iSup₂_le ?_
  rintro ⟨x,y⟩ (lt : v+u < x+y)
  rcases le_or_gt v x with hx|hx
  · exact le_sup_of_le_right (inf_le_left.trans (H.ge_antitone hx))
  · exact le_sup_of_le_left (inf_le_right.trans (G.ge_antitone (by linarith)))

variable {t : Terrain} {d : Desk t}

/-- Zone for one residue value. -/
def sectionOf {R : Type} (c : Nat.Primes → ℤ → R) (u : R) : Zone t :=
  fun p i => c p i = u

namespace Chamber

variable {R : Type} [CommRing R] [Finite R] [Nontrivial R] {k : ℕ}

namespace Whistle
variable {C : Chamber R k d.F.Single} {c : Nat.Primes → ℤ → R} {r q : ℝ}
  (w : Whistle d C c r q)

variable (a : WX R k) (u : R) (h : Bool)

include w

omit [Finite R] [Nontrivial R] in
lemma strong (s) : Strong d ((C.D a u h).pos.ge s) :=
  w.play.D a u h (.inl ⟨_,rfl⟩)

omit [Finite R] [Nontrivial R] in
lemma shade (s) : Strong d ((C.axis .z).neg.ge (-s)) := by
  obtain ⟨x,e⟩ := w.play.X (block {.z}) (.inr ⟨-s,rfl⟩)
  exact ⟨d.hs x,e⟩

lemma night {s x y} (hx : d.sf x = (C.D a u h).pos.ge s)
    (hy : d.sf y = (C.axis .z).neg.ge (-s)) : IsCompl x y := by
  rw [← w.sound.D_pole a u h] at hy
  have e := (w.row a u h).compl w.hq s
  rw [← hx, ← hy] at e
  constructor
  · rw [disjoint_iff]
    exact d.sf.injective (by rw [d.sf.app_inf,d.sf.app_bot,e.inf_eq_bot])
  · rw [codisjoint_iff]
    exact d.sf.injective (by rw [d.sf.app_sup,d.sf.app_top,e.sup_eq_top])

variable (b : Bout d (sectionOf c u))

lemma source {s x} (hx : d.sf x = (C.D a 0 h).pos.ge s) (n i) :
    ((w.remote b n).near i).Splits (b.zone x) := by
  apply w.nearby
  rw [hx]
  exact (w.sound.D_comm _ le_rfl (by cases h <;> simp [mark])).symm.1 _

lemma target {s y} (hy : d.sf y = (C.D a u h).pos.ge s) (n i) :
    ((w.remote b n).far i).Splits (b.zone y) := by
  obtain ⟨v,hv⟩ := w.shade s
  apply w.faraway b (w.night a u h hy hv)
  intro p i hc z hz
  have conn := w.play.switch p i a h
  rw [show c p i = u from hc] at conn
  obtain ⟨l,r,hl,hr,sw⟩ := conn hz s
  rw [(w.row a u h).neg.gt w.hq,w.sound.D_pole] at hr
  rwa [d.sf.injective (hy.trans hl.symm), d.sf.injective (hv.trans hr.symm)]

lemma cross {s x y} (n)
    (hx : d.sf x = (C.D a 0 h).pos.ge s)
    (hy : d.sf y = (C.D a u h).pos.ge (s-2*width n)) (i) :
    b.zone x ⊓ (w.remote b n).hi i ≤ b.zone y ⊔ (w.remote b n).hi (i+1) := by
  apply b.cone (w.hi ..) (w.hi ..)
  rw [hx,hy]
  exact cone (w.sound.erase_u a u h).symm (by rw [key_step]; linarith [wp n])

lemma bound {s x y} (hx : d.sf x = (C.D a 0 h).pos.ge s)
    (hy : d.sf y = (C.D a u h).pos.ge s) (n) :
    rdist (w.cmd.act n b.ctrl (b.zone x)) (b.zone y) ≤
      2*(rk (C.F.pos.ge n) + rk ((C.axis .u).pos.ge n) +
        gap ((C.D a u h).pos.ge (s-2*width n)) ((C.D a u h).pos.ge s)) := by
  obtain ⟨v,hv⟩ := w.shade s
  obtain ⟨z,hz⟩ := w.strong a u h (s-2*width n)
  have rank := b.rank_compl (w.night a _ h hx hv) (w.night a _ h hy hv)
  refine ((w.remote b n).move rank (limit n) (w.source a _ h b hx n)
    (w.target a _ h b hz n) (w.cross a _ h b n hx hz)).trans ?_
  have e : rk ((w.remote b n).dst 0) = rk (C.F.pos.ge n) := by
    change rk (b.ctrl (C.F.pos.ge (-key n 0))) = _
    simp [key]
  have e' : rk ((w.remote b n).hi (limit n)) = rk ((C.axis .u).pos.ge n) := by
    change rk (b.ctrl ((C.axis .u).pos.ge (key n (limit n)))) = _
    simp [key_limit]
  rw [e,e', ← hz, ← hy]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply add_le_add le_rfl
  exact (b.gap_zone ..).trans (by rw [gap,gap, ← d.sf.app_inf,d.sf.rk_app,d.sf.rk_app])

open Filter _root_.Topology

/-- The command sends the row without U towards the row adjusted by u,
at any threshold and uniformly in the allowed zone. -/
theorem sing (s) :
    Glides w.cmd (sectionOf c u) ((C.D a 0 h).pos.ge s) ((C.D a u h).pos.ge s) := by
  obtain ⟨x,hx⟩ := w.strong a 0 h s
  obtain ⟨y,hy⟩ := w.strong a u h s
  refine ⟨x,y,hx,hy, fun ε he => ?_⟩
  have ht : Tendsto (fun n => s-2*width n) atTop (𝓝[<] s) := by
    apply tendsto_nhdsWithin_iff.mpr
    have ht : Tendsto width atTop (𝓝 0) := by
      simpa [one_div] using! (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    refine ⟨?_, Eventually.of_forall (fun n => sub_lt_self _ (mul_pos two_pos (wp _)))⟩
    simpa using (tendsto_const_nhds (x:=s)).sub (ht.const_mul 2)
  have tail (F : Score d.F.Single) : Tendsto (fun n : ℕ => rk (F.ge n)) atTop (𝓝 0) := by
    rw [← rk_bot (α:=d.F.Single)]
    exact (continuous_rk.tendsto _).comp (F.tendsto_ge_atTop.comp tendsto_natCast_atTop_atTop)
  let F := (C.D a u h).pos
  have strip : Tendsto (fun n => gap (F.ge (s-2*width n)) (F.ge s)) atTop (𝓝 0) := by
    rw [← gap_self (F.ge s)]
    exact (continuous_gap.tendsto (_, _)).comp (((F.tendsto_ge_left s).comp ht).prodMk_nhds
      tendsto_const_nhds)
  have lim := (((tail C.F.pos).add (tail (C.axis .u).pos)).add strip).const_mul 2
  rw [add_zero,add_zero,mul_zero] at lim
  filter_upwards [lim.eventually (ge_mem_nhds he)] with n hn b
  exact (w.bound a u h b hx hy n).trans hn

end Whistle
end Chamber

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
