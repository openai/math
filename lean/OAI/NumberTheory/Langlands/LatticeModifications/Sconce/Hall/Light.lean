module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Passage
import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Day.Packet.Sale.Ready.Share

/-!
# Light: lowering the pressure

Actual Wick ⇒ Earns ⇒ Glow. Towards unary saturation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce


open Wall Ordnance AG Filter _root_.Topology

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

namespace Hall
variable {h : Hall u l}

/-- Quantitative supply of marginal-income witnesses.
Currency size locks two scales: the floor on the pricing horizon,
and the hit depth at which we can read witnesses.
-/
def Beam [Serre.Available.{0}] (h : Hall u l) (P : Reserve) : Prop :=
  ∀ v < h.wage P, 0 ≤ v → ∀ B > 0,
    ∃ m : Panes h, m.Clear ∧ ∃ α > 0, ∃ θ > 0,
    ∀ᶠ c in 𝓝[>] (0 : ℝ), Till.Cash c →
      ∀ H ≤ B, α*c ≤ H → (H = B ∨ h.g.Ordinary) →
        ∀ E, m.Reflects P (θ*c) E H → Glow (h.tone P) E H v

namespace Day
open Crochet Insertion
variable [Serre.Available.{0}] (d : h.Day)

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma cash {P : ℝ → Prop} (g : ∀ᶠ t in 𝓝[>] 0, P t) : ∃ t, 0 < t ∧ Till.Cash t ∧ P t := by
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp g
  obtain ⟨q,hq,l⟩ := exists_rat_btwn (show 0 < r from hr)
  exact ⟨_,hq,⟨q,rfl⟩,h ⟨hq,l⟩⟩

variable {d} {n : d.Bir}

lemma Packet.Live.ready {a : d.Packet} {x : h.Blaze} {v B}
    (g : a.Live x n v (B/4)) (flash : h.Flash x.Q) (hB : 0 < B) (wick : d.Wick n) :
    ∃ m : Panes h, m.Clear ∧ ∃ α > 0,
    ∀ᶠ c in 𝓝[>] (0 : ℝ), Till.Cash c →
      ∀ H ≤ B, α*c ≤ H → (H = B ∨ h.g.Ordinary) →
        ∃ (s : a.Sale) (δ : ℝ), s.m = m ∧ s.c = c ∧ s.Ready x n H v δ := by
  obtain ⟨τ,hτ,_,j,ε,hj,hε,issue⟩ := g.kit
  obtain ⟨U,read,cost,clear,t,ht,cheap,ct,pay⟩ := wick x flash a _ _ g τ hτ ε hε j hj
  obtain ⟨b,sound,tickets⟩ := issue U read cost t ht cheap ct
  obtain ⟨δ,tol⟩ := margin g.high (h.g.shape h.g.base).dim
  have sell := g.sell clear sound hB (mul_pos (sq_pos_of_pos tol.pos) sound.κ_pos)

  have θp := d.D.A.positive
  let α := max (4*d.θ) (4*d.θ*t*τ)
  have hα : 0 < α := lt_max_of_lt_left (mul_pos (by norm_num) θp)
  refine ⟨_,clear,α,hα,?_⟩
  filter_upwards [self_mem_nhdsWithin,tickets,sell,eventually_nhdsGT_zero_mul_left hτ pay]
    with c (hc : 0 < c) tick serve pay' cc H hH short rule
  obtain ⟨trial,Y,r,w,f,ticket⟩ := tick cc
  let s : a.Sale := ⟨U,τ,t,c,b,Y,r,w,f⟩
  have hp := (mul_pos hα hc).trans_le short
  have bound {v} (hv : v ≤ α) : v*c ≤ H :=
    (mul_le_mul_of_nonneg_right hv hc.le).trans short
  refine ⟨s,δ,rfl,rfl,?_,tol,hc,ht,?_,?_,sound.κ_pos,ticket,
    (serve trial).restrict hH,pay' r s.on ticket.well⟩
  · intro z
    rcases rule with rfl | ord
    · exact g.hearth.tiny z
    · rw [quote',g.hearth.ordinary ord,map_zero,mul_zero]
      positivity
  · change d.θ * c ≤ _
    linarith only [bound (le_max_left ..)]
  · change d.θ * (t * (τ*c)) ≤ _
    linarith only [bound (le_max_right ..)]

lemma beam (seller : SellerLaw f l) (kit : KitLaw (h.g.shape h.g.base))
    {c : Census} (fan : c.Fanfare l) (yes : c.accept d.k)
    (tenor : d.Tenor) {ap} (hp : d.Piano n ap)
    (pass : d.Passage n) (wick : d.Wick n)
    {P : Reserve} (live : h.r.Live u.U P h.A) : h.Beam P := by
  intro v hv pos B hB
  obtain ⟨x,rfl,flash,high⟩ := exists_blaze live hv
  obtain ⟨_,g⟩ := packet seller kit fan yes hp flash high pos
    (show 0 < B/4 from by positivity)
  obtain ⟨_,clear,α,hα,get⟩ := g.ready flash hB wick
  refine ⟨_,clear,α,hα,d.θ,d.D.A.positive,?_⟩
  filter_upwards [self_mem_nhdsWithin,get] with c hc ready cc H hH short rule E reflects
  obtain ⟨s,_,rfl,rfl,ok⟩ := ready cc H hH short rule
  exact ok.shine hp pass tenor ((mul_pos hα hc).trans_le short) reflects

end Day

lemma Beam.lower [Serre.Available.{0}] {P} (b : h.Beam P) (top : h.Top P) :
    h.Lower P := by
  have o : IsOpen h.home := Station.isOpen_home ..
  refine glow_height Snapshot.rk_bot top.rich o ?_
  intro H hH v hv
  rcases le_total v 0 with neg|pos
  · exact ⟨1,zero_lt_one,by rw [one_mul]; exact neg.trans (clip_nonneg ..)⟩
  obtain ⟨_,_,_,hα,_,_,get⟩ := b v hv pos H hH
  obtain ⟨_,_,cc,glow,short⟩ :=
    Day.cash (get.and (Ioc_mem_nhdsGT (div_pos hH hα)))
  exact glow cc H le_rfl ((le_div_iff₀' hα).mp short.2) (.inl rfl) _
    (fun s hs _ => (top.rich.forms (Soft.const o H)).covers s hs)

end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
