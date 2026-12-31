module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Port
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.WitnessPost
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Landing

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise

variable {I : Type} {U : UFrame I} {s : I → ℝ} {X P : I → Plate}

namespace Port

variable {w : Window U s P} (r : Port w X)
variable {D : Plate} (q : PLim U s X D)

lemma rank_q (a) : rk (r.lim a) = rk (q a) :=
  tendsto_nhds_unique (r.rk_lim a) (q.tendsto_rk a)

lemma le_q {a b} : r.lim a ≤ r.lim b ↔ q a ≤ q b := by
  rw [← gap_eq_zero, gap, ← r.inf, r.rank_q q, r.rank_q q,
    map_inf q, ← gap, gap_eq_zero]

lemma eq_q {a b} : r.lim a = r.lim b ↔ q a = q b := by
  rw [le_antisymm_iff, r.le_q q, r.le_q q, le_antisymm_iff]

lemma lim_bot : r.lim ⊥ = ⊥ := by rw [lim,r.bot,map_bot w.q]

variable {q} (W : WitnessPost q (fun i => (X i).c) D.c)
include W

lemma win_q {a} (h : Got q (fun i => (X i).c) D.c a) :
    w.Wins (r.ff a) := by
  have reg := (r.reg_ff a).mpr h.regular
  have tend (T) :
      Tendsto (fun i => s i * (P i).c.d T (r.ff a i)) U.f (𝓝 (D.c.d T (q a))) :=
    (h.tendsto T).congr' (h.regular.mono fun i u => congrArg _ ((r.emb i).d T u).symm)
  obtain ⟨u,v⟩ := w.sees reg (fun T => D.c.d T (q a))
    (fun T _ _ g => (tend T).eventually (lt_mem_nhds g))
  obtain ⟨b,e,g⟩ := r.pure (r.mono (a := a) le_top) u
  have E (T) (ht : T ∈ ST.K) : w.view.c.d T (r.lim a) = D.c.d T (q a) := by
    refine le_antisymm ?_ (v T ht)
    have up := W.upper T ht b
    rw [(r.eq_q q).mp e] at up
    by_contra! lt
    rw [← e] at lt
    obtain ⟨x,x₁,x₂⟩ := exists_between lt
    obtain ⟨i,h₁,h₂⟩ := ((((r.reg_ff b).mp g.regular).mp (up h.reg x x₁)).and
      ((r.d_lim g T).eventually (lt_mem_nhds x₂))).exists
    exact lt_asymm h₁ h₂
  refine ⟨reg,u,fun T => ?_⟩
  have eq : w.view.c.d T (r.lim a) = D.c.d T (q a) := by
    obtain ⟨T,hT,V,hV,rfl⟩ := ST.cone.exists_sub T
    simpa [Chart.d] using congrArg₂ (· - ·) (E T hT) (E V hV)
  exact eq.symm ▸ tend T

lemma sight {a} (h : D.c.reg (q a)) :
    w.view.c.reg (r.lim a) ∧ ∀ T, w.view.c.d T (r.lim a) = D.c.d T (q a) := by
  obtain ⟨b,_,e,_,g,-⟩ := W.intervalRec h h le_rfl
  rw [← (r.eq_q q).mpr e,← e]
  have u := r.win_q W g
  exact ⟨u.reg, fun T => tendsto_nhds_unique (r.d_lim u T) (g.tendsto T)⟩

lemma width {a b} (ha : D.c.reg (q a)) (hb : D.c.reg (q b))
    (h : q a ≤ q b) {T} (ht : T ∈ ST.K) (t) :
    tab w.view T ((r.le_q q).mpr h) t = tab D T h t := by
  obtain ⟨x,y,e,v,r₁,r₂,k,g⟩ := W.intervalRec ha hb h
  have lim := r.tab_lim (r.win_q W r₁) (r.win_q W r₂) k ht t
  exact (tab_congr _ ((r.eq_q q).mpr e).symm ((r.eq_q q).mpr v).symm
    ((r.le_q q).mpr h) (r.mono k) _ _).trans (tendsto_nhds_unique lim (g T ht t))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → Pay}

lemma landing {R P' J T Y} (hp : D.c.reg (q P')) (hj : D.c.reg (q J))
    (g : Landing μ h D.c (q R) (q P') (q J) (q T) (q Y)) :
    Landing μ h w.view.c (r.lim R) (r.lim P') (r.lim J) (r.lim T) (r.lim Y) := by
  obtain ⟨ry,y⟩ := r.sight W g.regY
  obtain ⟨rt,t⟩ := r.sight W g.regT
  have p := (r.sight W hp).2
  have j := (r.sight W hj).2
  have rs : D.c.reg (q (P' ⊔ Y)) := by rw [map_sup q]; exact D.c.reg_sup hp g.regY
  have ri : D.c.reg (q (T ⊓ P')) := by rw [map_inf q]; exact D.c.reg_inf g.regT hp
  exact {
    le := (r.le_q q).mpr g.le
    leR := (r.le_q q).mpr g.leR
    regY := ry
    regT := rt
    leT := by rw [← r.sup, r.le_q q,map_sup q]; exact g.leT
    right := by rw [← r.inf,r.eq_q q,map_inf q,g.right]
    rkT := by rw [r.rank_q q,r.rank_q q,r.rank_q q,g.rkT]
    rkY := by rw [r.rank_q q,r.rank_q q,g.rkY]
    ker := by rw [← r.inf,r.rank_q q,r.rank_q q,map_inf q,g.ker]
    sup_deg V := by rw [← r.sup,(r.sight W rs).2,p,y,map_sup q,g.sup_deg]
    crossing V := by rw [p,j,t,g.crossing]
    strict V := by rw [← r.inf,(r.sight W ri).2,t,y,map_inf q,g.strict]
    total V := by rw [y,j,g.total]
  }


lemma landed {σ} (R : PSeq X) (B J : Bool → PSeq X) (T : Bool → Bool → PSeq X)
    (g : Landed σ μ h D.c ⟨q R, fun j => q (B j), fun k => q (J k), fun j k => q (T j k)⟩) :
    Landed σ μ h w.view.c ⟨r.lim R, fun j => r.lim (B j), fun k => r.lim (J k),
      fun j k => r.lim (T j k)⟩ := by
  have p j := r.sight W (a := B j) (g.regP j)
  have b k := r.sight W (a := J k) (g.regJ k)
  refine ⟨?_,fun j => (p j).1,fun k => (b k).1,
    fun j => ((p j).2 _).le.trans (g.costP j),fun k => ((b k).2 _).le.trans (g.costJ k),?_⟩
  · intro j
    change r.lim (B j) ⊓ r.lim R = ⊥
    rw [← r.inf,← r.lim_bot,r.eq_q q,map_bot q,map_inf q]
    exact g.disjoint j
  · intro j k e
    obtain ⟨y,l,t⟩ := g.edge e
    obtain ⟨a,_,rfl,-⟩ := W.intervalRec l.regY l.regY le_rfl
    refine ⟨r.lim a,r.landing W (g.regP j) (g.regJ k) l,?_⟩
    intro d₁ d₂ V hv t'
    exact (r.width W (a := J k) (g.regJ k) l.regY l.le (interior_subset hv) t').trans
      (t d₁ d₂ V hv t')

end Port
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
