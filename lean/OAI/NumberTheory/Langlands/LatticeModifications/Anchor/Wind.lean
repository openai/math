module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Canvas.Eclipse
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Rope
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.TiltOften
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Cyclones

/-!
# Guarding through beacon rays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

namespace Anchor
open Filter
variable {a : S.QuakeShape}


variable {b : Banner l a} {K : Set S.clock.Color} {R : ℝ}
open Gale Canvas Capsule _root_.Topology

private lemma levelBound (b : Banner l a) (h : IsCompact K) (M : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {I} (e : Episode I l a), e.Booked b K M →
      level (e.r.votes e.A ⊤) ≤ L := by
  let w := (⊤ : WorkerSet).width
  have : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, |w * S.clock.vote t i| ≤ C := by
    intro i
    have cont : Continuous fun t => |w * S.clock.vote t i| :=
      (continuous_const.mul ((continuous_apply i).comp S.clock.continuous_vote)).abs
    obtain ⟨C,hC⟩ := (h.image cont).bddAbove
    exact ⟨max C 0, le_max_right .., fun t ht => le_max_of_le_left (hC ⟨t,ht,rfl⟩)⟩
  choose C pos bound using this
  let f := ∑ i, (M*C i)*size S i
  refine ⟨max (2*(2*f)) 0, le_max_right .., ?_⟩
  intro I e he
  apply le_max_of_le_left
  calc
    _ ≤ ∑ _k : e.A.slots, ∑ _s : Bool, f := by
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun s _ =>
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc
        _ ≤ ∑ d ∈ e.A, (e.r.x d).width * C i := by
          unfold Station.votes
          refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun d hd => ?_)
          have hq : 0 ≤ (e.r.x d).width := (e.r.x d).width_pos.le
          split
          · change |(e.r.x d).width * w * _| ≤ _
            rw [mul_assoc,abs_mul,abs_of_nonneg hq]
            exact mul_le_mul_of_nonneg_left (bound i _ (he.color d hd)) hq
          · rw [abs_zero]
            exact mul_nonneg hq (pos i)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right he.total (pos i)
    _ = _ := by
      simp [he.part.slots,he.part.ne]

private lemma radius {x y D H B W : ℝ} (lt : x < y) (d : 0 < D) :
    ∃ σ ε, 0 < ε ∧ ε ≤ 1 ∧ ε * H + W * (B * ε) ≤ σ ∧
      2*σ ≤ D ∧ x + 2*σ ≤ y := by
  let g (ε : ℝ) := ε * H + W * (B * ε)
  have c : ContinuousAt g 0 := by unfold g; fun_prop
  have t : Tendsto (fun ε => 2*g ε) (𝓝[>] 0) (𝓝 0) := by
    simpa [g] using (tendsto_const_nhds (x := (2:ℝ))).mul (c.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have p : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  have q : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ≤ 1 := nhdsWithin_le_nhds (ge_mem_nhds one_pos)
  obtain ⟨ε,h,h',s,s'⟩ := (p.and <| q.and <|
    (t.eventually (ge_mem_nhds d)).and (t.eventually (ge_mem_nhds (sub_pos.mpr lt)))).exists
  exact ⟨g ε,ε,h,h',le_rfl,s, (le_sub_iff_add_le').mp s'⟩

open Wall
variable [HaveLocale]
  {n : Bower l a} {m : Mode n} {u : n.nest.Spinner}
  {j jm t C A₀ : ℝ} {W : Set (Offset S.n F)}

private lemma impossible {e : Episode I l a} {i : I}
    (r : Canvas b (e.r.v i) e.A.slots)
    (s : Shade b m u j jm t C A₀)
    (tim : m.OK s.sketch.H ((e.r.v i).tag b.x))
    {v : Viewport e.U} (hv : v.width i = 1)
    {k N} (le : k ≤ N)
    (ad : ∀ g ∈ W, Admits u N (s.E (k+u.n)) g)
    {ι : Type} {stall : ι → b.Stall e.r.v}
    (guarded : ∀ z ∈ s.sketch.list, ∀ d ∈ S.levels (s.E (k+u.n)),
      ∀ g ∈ W, s.sketch.Sees stall i z d g)
    {rain w : e.r.poses e.A i → ℝ}
    (inv : Invariant rain)
    (high : ∀ a P, ⟨i,P⟩ ∈ ((stall a).plaint (0,0)).twin e.A v s.D →
        jm*s.D ≤ rain P)
    (lo : ∃ P, e.r.Quay e.A k i P ∧
      P.Linked b.x b.z b.w (v.width i*t) W ∧
      (e.r.AllowsMark e.A N i P → w P < j*t))
    (halo : Halo (r.fan u) (e.r.AllowsMark e.A N i) R C N w)
    (hr : 0 < R)
    (bound : ∀ P, e.r.AllowsMark e.A N i P → w P ∈ Set.Icc 0 (s.D*A₀))
    (lower : ∀ P, e.r.AllowsMark e.A N i P → rain P ≤ w P) :
    False := by
  rw [hv,one_mul] at lo
  obtain ⟨P,⟨ok,_⟩,⟨hx,hz,g,hg,link⟩,cheap⟩ := lo
  have inside (Q : e.r.poses e.A i) (eq : Q.offset = P.offset) :
      Q.Inside e.r.x (e.r.micro i) e.A := by
    unfold Venue.Pose.Inside
    rw [eq]
    exact ok.inside
  have recpt : Receive (e.r.AllowsMark e.A N i) P.offset N :=
    fun Q h eq j => (Station.Allows.mark ⟨h,inside Q eq⟩).remark j
  obtain ⟨z,hz',d,hd,win⟩ := r.reply s tim ok.tier link recpt (ad g hg)
    halo hr bound lower inv (cheap (ok.mark.mono le))
  obtain ⟨a,y,hy,b',hb',bg,j,h,eq,sy⟩ := guarded z hz' d hd g hg
  obtain ⟨Q,off,lit,low⟩ := win (stall a).port ((stall a).c i) y hy b' hb' bg j h eq sy
  apply low.not_ge
  apply high a Q
  refine ⟨inside Q off,⟨hx,?_⟩,⟨hz,?_⟩⟩
  · simp only [hv,one_mul]
    exact lit.1
  · simp only [hv,one_mul]
    exact lit.2


variable [GenericKit.{0}] [Serre.Available.{0}]
  {L : LabelKit} {A : RateAtlas L}
variable {f : Fleet A p}
variable [BeaconAPI.{0}] [MatchAPI] {M j' D : ℝ}

private lemma catches
    (sq : Squared f l) (cy : f.Cyclones.{0} l)
    (hb : b.Open K)
    (hj : 0 < j) (lt : j < j') (lt' : jm < j') (ht : 0 < t)
    (Ω : Plaque S)
    {B : ℕ} (packs : Packs l (1+u.n) B)
    {L₀ : ℝ} (bound : ∀ {I} (e : Episode I l a), e.Booked b K M →
      level (e.r.votes e.A ⊤) ≤ L₀)
    (s : Shade b m u j jm t ((1+L₀)*B) (j'+1)) :
    s.sketch.Catches f b K M j t Ω (fun k => s.E (k+u.n)) j' s.D := by
  intro I e book tim v hv k W sub ι _ stall _ guarded T h G hit
  by_contra miss
  let H := j'*s.D
  have hj' := hj.trans lt
  have d := ht.trans_le s.deep
  have hH : 0 < H := mul_pos hj' d
  have := book.ci
  obtain ⟨V,bc⟩ := exists_beacon (e.c T) v h G H hH
  unfold Episode.strip Station.inlet Station.berth at miss
  rw [← UFrame.sees_inter] at miss
  obtain ⟨x,hx,fail⟩ := Beacon.fails bc miss (mul_le_mul lt.le s.deep ht.le hj'.le)
  let R := level (e.r.votes e.A ⊤)
  obtain ⟨σ,ε,pos,small,slack,tiny,tiny'⟩ := radius (W := R) (H := H) (B := B) hx d
  obtain ⟨N,big,ad⟩ := admits u Ω (s.E (k+u.n)) (max B k)
  obtain ⟨bN,kN⟩ := max_le_iff.mp big
  have high := eventually_all.mpr fun a =>
    Beacon.high bc (hit a) le_rfl (mul_lt_mul_of_pos_right lt' d)
  have gales := cy e.U T.D T.has e.r e.A book.valid ⊤
  have cut : SquareAE (e.c T) e.U := sq e.U T.D T.has e.r e.A book.valid _ _
  have fc := Beacon.forecast bc hH gales N ε pos (B*ε/H)
  suffices ∀ᶠ _ in V.f, False by exact this.exists.choose_spec
  filter_upwards [fail, high, fc, Beacon.range bc hH.le, bc.proj.eventually cut,
    bc.proj.eventually book.same, bc.proj.eventually guarded, bc.proj.eventually tim]
    with q lo hi fc' range sq' same gd tm
  have r : Canvas b (e.r.v q.1) e.A.slots :=
    ⟨hb.ordinary,hb.ne,book.part.slots,same⟩
  rw [hv,one_mul] at hi range fc'
  obtain ⟨pred⟩ := fc' (B*ε) ⟨by positivity, (div_mul_cancel₀ _ hH.ne').symm.le⟩
  obtain ⟨w,bounds,halo⟩ := halo pred packs (r.spun u) bN pos.le slack
    (mul_le_mul_of_nonneg_right (add_le_add small (bound e book)) (by positivity))
  refine impossible r s tm (hv _) kN (fun g hg => ad g (sub hg)) gd
    (fun _ _ _ t => sq'.ray q t) hi ?_ halo pos ?_ (fun P hP => (bounds P hP).1)
  · obtain ⟨P,⟨ok,link⟩,low⟩ := lo
    rw [hv,one_mul] at low
    exact ⟨P,ok,link,fun hP => (bounds P hP).2.trans_lt
      (lt_of_lt_of_le (by gcongr) tiny')⟩
  · intro P hp
    refine ⟨(range P).1.trans (bounds P hp).1, (bounds P hp).2.trans
      ((add_le_add (range P).2 tiny).trans ?_)⟩
    unfold H
    exact le_of_eq (by ring)

open FieldSetup Scope

theorem wind (inner : Rig.COn p) (box : Scene.BoxChordAPI)
    [SatAPI] [EscapeAPI l] [ShuntingAPI]
    (hs : S.Strong p)
    (sq : Squared f l) (cy : f.Cyclones.{0} l) :
    Wind f l := by
  intro a b K hb n hn m M j t j' hj lt ht Ω
  obtain ⟨jm,hjm,lt'⟩ := exists_between lt
  obtain ⟨v,pref⟩ := m.exists_preferred hn.spun
  obtain ⟨B,_,packs⟩ := packs l (1+v.n)
  obtain ⟨L,pos,bound⟩ := levelBound b hb.compact M
  have hj' := hj.trans lt
  obtain ⟨s⟩ := shade inner box hs hb.native pref hjm ht
    (C := (1+L)*B) (A := j'+1) (by positivity) (by positivity)
  exact ⟨_,s.deep,_,_,catches sq cy hb hj lt lt' ht Ω packs bound s⟩

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
