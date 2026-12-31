module

public import OAI.NumberTheory.Langlands.Panel.Campaign
public import OAI.NumberTheory.Langlands.SessionSublattice
import OAI.NumberTheory.Langlands.Layout.Align

/-! Domestic flags. Grade, and they are invariant under the turns of any reassembly. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Panel.Session.Circuit

open Filter (Tendsto)
open Topology CutSeq

variable {τ : Type} {U : UFrame τ} {Ω : τ → Type} {S : Session U Ω}
  (w : S.Circuit) (e : ∀ i, w.Hi i → Equiv.Perm (Ω i))

attribute [local instance] CutSeq.latMetric RankMetric.topologicalLattice
  RankMetric.orderClosedTopology

def raw : Set (S.cuts.lat × S.cuts.lat) :=
  {p | ∃ (x y : S.cuts.Sec) (δ : τ → ℝ),
    p = (S.cuts.lim x, S.cuts.lim y) ∧
    Tendsto (fun i => (w.c i).tax * δ i) U.f (𝓝 0) ∧
    ∀ᶠ i in U.f, 0 ≤ δ i ∧ (w.c i).Latches (S.P i) (e i) (x i) (y i) (δ i)}

/-- Domestic cuts: approximately a raw pair in both coordinates. -/
def domestic : Set S.cuts.lat := {x | (x,x) ∈ closure (w.raw e)}

def Domestic (x : S.Flag) : Prop := x.Over (w.domestic e)

private theorem add_rate {δ ε : τ → ℝ}
    (hd : Tendsto (fun i => (w.c i).tax * δ i) U.f (𝓝 0))
    (he : Tendsto (fun i => (w.c i).tax * ε i) U.f (𝓝 0)) :
    Tendsto (fun i => (w.c i).tax * (3 * (w.c i).fee + (δ i + ε i))) U.f (𝓝 0) := by
  rw [show (0:ℝ) = 3*0 + (0+0) from by ring]
  exact ((w.rate.const_mul 3).add (hd.add he)).congr fun _ => by ring

private theorem raw_top : ⊤ ∈ w.raw e := by
  refine ⟨⊤,⊤,fun i => (w.c i).fee,by rw [map_top]; rfl, w.rate, ?_⟩
  filter_upwards [w.good] with i h
  exact ⟨h.pos,fun j => ((S.P i).latch_top _ _).mono (h.source j)⟩

private theorem raw_sup {p q} (hp : p ∈ w.raw e) (hq : q ∈ w.raw e) :
    p ⊔ q ∈ w.raw e := by
  obtain ⟨x,y,δ,rfl,hd,h⟩ := hp
  obtain ⟨x',y',ε,rfl,he,h'⟩ := hq
  refine ⟨x ⊔ x', y ⊔ y', _, by rw [map_sup,map_sup]; rfl, w.add_rate hd he, ?_⟩
  filter_upwards [h,h',w.good] with i h h' hc
  exact ⟨add_nonneg (by linarith [hc.pos]) (add_nonneg h.1 h'.1), fun j =>
    ((h.2 j).sup (h'.2 j)).mono
      (add_le_add (mul_le_mul_of_nonneg_left (hc.source j) (by norm_num)) le_rfl)⟩

private theorem raw_bot : ⊥ ∈ w.raw e := by
  refine ⟨⊥,⊥,fun i => (w.c i).fee,by rw [map_bot]; rfl, w.rate, ?_⟩
  filter_upwards [w.good] with i h
  exact ⟨h.pos,fun j => ((S.P i).latch_bot _ _).mono (h.source j)⟩

private theorem raw_inf {p q} (hp : p ∈ w.raw e) (hq : q ∈ w.raw e) :
    p ⊓ q ∈ w.raw e := by
  obtain ⟨x,y,δ,rfl,hd,h⟩ := hp
  obtain ⟨x',y',ε,rfl,he,h'⟩ := hq
  refine ⟨x ⊓ x', y ⊓ y', _, by rw [map_inf,map_inf]; rfl, w.add_rate hd he, ?_⟩
  filter_upwards [h,h',w.good] with i h h' hc
  exact ⟨add_nonneg (by linarith [hc.pos]) (add_nonneg h.1 h'.1), fun j =>
    ((h.2 j).inf (h'.2 j)).mono
      (add_le_add (mul_le_mul_of_nonneg_left (hc.source j) (by norm_num)) le_rfl)⟩

theorem rankSub : IsRankSub (w.domestic e) where
  top_mem := subset_closure (w.raw_top e)
  bot_mem := subset_closure (w.raw_bot e)
  sup_mem x y hx hy :=
    closure_minimal (s := w.raw e ×ˢ w.raw e)
      (t := {z | z.1 ⊔ z.2 ∈ closure (w.raw e)}) (a := ((x,x),(y,y)))
      (fun _ h => subset_closure (w.raw_sup e h.1 h.2))
      (isClosed_closure.preimage (show Continuous (fun z :
        (S.cuts.lat × S.cuts.lat) × (S.cuts.lat × S.cuts.lat) => z.1 ⊔ z.2) from
        (continuous_fst.fst.sup continuous_snd.fst).prodMk
          (continuous_fst.snd.sup continuous_snd.snd))) (by rw [closure_prod_eq]; exact ⟨hx,hy⟩)
  inf_mem x y hx hy :=
    closure_minimal (s := w.raw e ×ˢ w.raw e)
      (t := {z | z.1 ⊓ z.2 ∈ closure (w.raw e)}) (a := ((x,x),(y,y)))
      (fun _ h => subset_closure (w.raw_inf e h.1 h.2))
      (isClosed_closure.preimage (show Continuous (fun z :
        (S.cuts.lat × S.cuts.lat) × (S.cuts.lat × S.cuts.lat) => z.1 ⊓ z.2) from
        (continuous_fst.fst.inf continuous_snd.fst).prodMk
          (continuous_fst.snd.inf continuous_snd.snd))) (by rw [closure_prod_eq]; exact ⟨hx,hy⟩)
  closed := isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem closed : IsClosed {x | w.Domestic e x} := (w.rankSub e).closed_over
theorem cone : IsGeoCone {x | w.Domestic e x} := (w.rankSub e).cone_over

theorem of_edges {x : S.Flag} {a} (hx : x.Edges a)
    (ha : ∀ s t : ℝ, s < t → (a t, a s) ∈ w.raw e) :
    w.Domestic e x := by
  intro t
  have hm : Antitone a := antitone_iff_forall_lt.mpr fun _ _ h =>
    (hx.upper _).trans (hx.lower h)
  have ht : Tendsto a (𝓝[<] t) (𝓝 (x.ge t)) := by
    rw [hx.ge_eq]
    exact Score.tendsto_nhdsLT_iInf hm t
  apply isClosed_closure.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds ht)
  filter_upwards [self_mem_nhdsWithin] with s hs
  apply isClosed_closure.mem_of_tendsto (ht.prodMk_nhds tendsto_const_nhds)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show s < t from hs))]
    with u hu using subset_closure (ha s u hu)

def twist (M : S.Layouts w.Edge) : Ray S.cuts S.cuts :=
  S.turn M (fun i => e i ∘ Prod.snd)

variable {w} {M : S.Layouts w.Edge}

theorem Option.twist (h : w.Option M) : (w.twist e M).Rigid := h.clean.rigid_turn _

private theorem viaClosed {A : Type*} [TopologicalSpace A] [Preorder A] [OrderClosedTopology A]
    {f g : A → A} (hf : Continuous f) (hg : Continuous g)
    {s : Set (A × A)} {p} (hp : p ∈ closure s)
    (h : ∀ x ∈ s, g (f x.1) ≤ f x.2) :
    g (f p.1) ≤ f p.2 :=
  closure_minimal (s := s) (t := {p | g (f p.1) ≤ f p.2}) (fun _ hx => h _ hx)
    (isClosed_le (hg.comp (hf.comp continuous_fst)) (hf.comp continuous_snd)) hp

theorem Option.transfer (h : w.Option M) {p} (hp : p ∈ closure (w.raw e)) :
    (w.twist e M).cut (w.grade.cut p.1) ≤ w.grade.cut p.2 := by
  apply viaClosed w.sound.continuous_cut (h.twist e).continuous_cut hp
  rintro _ ⟨x,y,δ,rfl,hd,hl⟩
  change (w.twist e M).cut (w.grade.cut (S.cuts.lim x)) ≤ w.grade.cut (S.cuts.lim y)
  rw [w.sound.cut_lim,w.sound.cut_lim,(h.twist e).cut_lim]
  have hz := (w.rate.add hd).const_mul 100
  rw [add_zero,mul_zero] at hz
  apply S.cuts.lim_le_of_error hz
  filter_upwards [w.good,h,hl] with i hc hm ha
  exact hc.transfer (S.P i) ha.1 ha.2 hm

theorem Option.fixed (h : w.Option M) {x} (hx : w.Domestic e x) :
    w.twist e M (w.grade x) = w.grade x := by
  ext t
  rw [(h.twist e).ge,w.sound.ge]
  apply eq_of_le_of_rk_ge (h.transfer e (p := (x.ge t,x.ge t)) (hx t))
  exact (h.twist e).rk _ |>.ge

variable [API] [BookAPI] [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

theorem domestic_eval {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι}
    (hL : S.Clean L) {x} (hx : S.Calm x)
    (h : ∀ t s : ℝ, s < t → ∃ δ : τ → ℝ,
      Tendsto (fun i => (w.c i).tax * δ i) U.f (𝓝 0) ∧
      ∀ᶠ i in U.f, 0 ≤ δ i ∧
        (w.c i).Latches (S.P i) (e i)
          ((S.P i).stamp (L i) ((S.P i).mark (L i) (x i) t))
          ((S.P i).stamp (L i) ((S.P i).mark (L i) (x i) s))
          (δ i)) :
    w.Domestic e (S.eval L x) := by
  apply of_edges _ _ (hL.edges hx)
  intro s t hlt
  obtain ⟨δ,hδ,hl⟩ := h t s hlt
  exact ⟨_,_,δ,rfl,hδ,hl⟩

end OAI.NumberTheory.Langlands.Panel.Session.Circuit
