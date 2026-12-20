module

public import OAI.NumberTheory.RankCircuits.PF.Relocate

/-! Double ultralimit of witnesses on charts: fitting the geometry. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


open OAI.NumberTheory.ExtendedRiemannHypothesis Set
open scoped Classical

namespace Chart
variable (C : Chart S)

/-- Hidden name and visible counterpart are near in the cooled CAT geometry. -/
lemma near [Price.Geometry]
    {v : AbsoluteValue K ℝ} {W} (p : Price W v) (h : C.Sound p.d 0)
    (x : S.Site) (hx : C.Ready x) :
    p.d (C.name x) (.inl (C.visible x)) ^ 2 ≤ 20*C.ε*C.R := by
  rcases em (x ∈ range S.core) with ⟨y,rfl⟩|hoff
  swap
  · rw [C.name_off x hoff,p.d_self]
    cash [C.big,C.pos]
  let z : C.H := ⟨y,hx (mem_range_self _)⟩
  let b := C.visible (S.core z)
  rw [C.name_core z z.prop]
  let d := p.d C.l C.r
  have lo : C.A ≤ d := h.length.1
  have hi : d ≤ 3*C.R := h.length.2
  have left : p.d C.l (.inr z) ≤ y+C.R := by simpa using! h.left z
  have right : p.d (.inr z) C.r ≤ d - (y+C.R) := by simpa using! h.right z
  have line : OnLine p C.l C.r (.inr z) (y+C.R) := by
    constructor <;> cash [p.d_triangle C.l (.inr z) C.r]


  have low : -C.R < y := C.lo z
  have high : y < C.R - 1 := C.hi z
  have be : b.val = S.core y := C.visible_val _ (C.named z)
  have dl : C.d C.L b = dist (-C.R) y := C.exact_d _ _ _ (by rw [be]; exact .core _ _)
  have du : C.d b C.U = dist y C.R := C.exact_d _ _ _ (by rw [be]; exact .core _ _)
  have lbd : p.d C.l (.inl b) ≤ y+C.R + 2*C.ε := by
    have := h.visible C.L b; rw [dl,Real.dist_eq] at this
    unfold l
    cash [C.pos]
  have rbd : p.d (.inl b) C.r ≤ d - (y+C.R) + 2*C.ε := by
    have := h.visible b C.U; rw [du,Real.dist_eq] at this
    change |p.d (.inl b) C.r - _| ≤ _ at this
    cash unfold [A]
  apply (line_stable p (C.Apos.trans_le lo) line (by cash [C.pos]) lbd rbd).trans
  cash [C.big,C.small,C.pos,C.ε*C.R]

end Chart

def second : Ultrafilter ℕ := Ultrafilter.of atTop

lemma second_top : second.toFilter ≤ atTop := Ultrafilter.of_le _

def Atlas.double (M : Atlas S) : Ultrafilter (Chart S × ℕ) :=
  M.u.bind (fun C => second.map (Prod.mk C))

abbrev Atlas.f (M : Atlas S) := M.double.toFilter

lemma Atlas.ev (M : Atlas S) {p : Chart S × ℕ → Prop} :
    (∀ᶠ i in M.f, p i) ↔ ∀ᶠ C in M.u.toFilter, ∀ᶠ n in second.toFilter, p (C,n) := Iff.rfl


namespace Atlas
variable (M : Atlas S)

lemma eventually {p : Chart S × ℕ → Prop}
    (h : ∀ C, ∀ᶠ n in atTop, p (C,n)) : ∀ᶠ i in M.f, p i :=
  M.ev.mpr (.of_forall fun C => (h C).filter_mono second_top)

lemma snd : Tendsto Prod.snd M.f atTop :=
  fun _ h => M.eventually (fun _ => h)

lemma fst : Tendsto Prod.fst M.f M.u :=
  fun _ h => M.ev.mpr (Eventually.mono h fun _ hi => .of_forall fun _ => hi)

lemma ready (x : S.Site) : ∀ᶠ i in M.f, i.1.Ready x :=
  (M.fst.eventually (M.hidden x.1)).mono fun _ h _ => h

lemma tendsto {g : Chart S × ℕ → ℝ} {r}
    (h : ∀ C, Tendsto (fun n => g (C,n)) atTop (𝓝 r)) : Tendsto g M.f (𝓝 r) :=
  fun _ hs => M.eventually (fun C => (h C).eventually hs)

lemma vanish (g : Chart S → ℝ) :
    Tendsto (fun i => g i.1 / N i.2) M.f (𝓝 0) :=
  M.tendsto fun C => (tendsto_const_nhds (x := g C)).div_atTop large_N

lemma shift : Tendsto (fun i => i.1.shift i.2) M.f (𝓝 0) :=
  M.tendsto fun C => (tendsto_const_nhds (x := 10*C.R)).div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp large_N)

end Atlas

structure Trail (S : Scene) (a : Air K) (c : ℝ) where
  p (C : Chart S) (n : ℕ) : LocalPrice C a c n
  sound (C : Chart S) : ∀ᶠ n in atTop, C.Sound (p C n).dist (η n)


namespace Trail
variable {a : Air K} {c : ℝ} (T : Trail S a c)

lemma cool_chart (C : Chart S) :
    ∃ W : Finset C.Site → ℝ, ∃ p : Price W (trivAV a.L),
      C.Sound p.d 0 ∧ ∀ x y, Tendsto (fun n => (T.p C n).dist x y) second (𝓝 (p.d x y)) := by
  have ev := (T.sound C).filter_mono second_top
  have hb (x : C.Site) : ∃ B, ∀ᶠ n in second.toFilter, (T.p C n).dist (.inl C.L) x ≤ B := by
    cases x with
    | inl x =>
      refine ⟨C.d C.L x + C.ε, ev.mono (fun n h => ?_)⟩
      cash [h.visible C.L x]
    | inr x =>
      refine ⟨x+C.R+1, ?_⟩
      filter_upwards [ev,(small_η.mono_left second_top).eventually
        (ge_mem_nhds zero_lt_one)] with n h hn
      cash [h.left x]
  have tk : Tendsto (fun n => c / date n) second (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp large_date)).mono_left second_top
  obtain ⟨W,p,t⟩ := cool a.arch second (T.p C) tk _ hb


  have u := small_η.mono_left second_top
  refine ⟨W,p,⟨?_,?_,?_,?_⟩,t⟩
  · exact fun x y => le_of_tendsto ((t ..).sub_const _).abs (ev.mono fun _ h => h.visible x y)
  · exact fun x y => le_of_tendsto_of_tendsto ((t ..).sub_const _).abs
      (u.const_mul _) (ev.mono fun _ h => h.core x y)
  · exact fun x => le_of_tendsto_of_tendsto (t ..) (u.const_add _) (ev.mono fun _ h => h.left x)
  · exact fun x => le_of_tendsto_of_tendsto (t ..) (((t ..).sub_const _).add u)
      (ev.mono fun _ h => h.right x)

variable (M : Atlas S)

lemma hidden_near [Price.Geometry] (x : S.Site) :
    Tendsto (fun i => (T.p i.1 i.2).dist (i.1.name x) (.inl (i.1.visible x)))
      M.f (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => M.ev.mpr ?_
  filter_upwards [M.hidden x.1,M.precise (δ^2/30) (by cash)] with C h hid
  obtain ⟨_,p,hp,t⟩ := T.cool_chart C
  refine (t _ _) (U := Metric.ball 0 δ) (Metric.isOpen_ball.mem_nhds ?_)
  rw [Metric.mem_ball, Real.dist_eq]
  have hi := C.near p hp x (fun _ => h)
  cash


lemma sound_ev : ∀ᶠ i in M.f, i.1.Sound (T.p i.1 i.2).dist (η i.2) :=
  M.eventually T.sound

lemma step [Price.Geometry] {x y : S.Site} {r} (h : Scene.Step x y r) :
    Tendsto (fun i => (T.p i.1 i.2).dist (i.1.name x) (i.1.name y))
      M.f (𝓝 r) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have hd := ge_mem_nhds (by cash : 0 < δ/4)
  filter_upwards [T.sound_ev M, M.fst.eventually (M.visible x), M.fst.eventually (M.visible y),
    (T.hidden_near M x).eventually hd, (T.hidden_near M y).eventually hd,
    M.fst.eventually (M.precise (δ/4) (by cash))]
  rintro ⟨C,n⟩ hp hx hy h1 h2 hr
  have ex := C.exact_d (C.visible x) (C.visible y) r
    (by rw [C.visible_val x hx,C.visible_val y hy]; exact h)
  have hi := hp.visible (C.visible x) (C.visible y)
  dsimp only at *
  rw [ex] at hi
  rw [Real.dist_eq]
  cash [C.big,C.pos,pair_diff _ (T.p C n).dist_comm (T.p C n).dist_triangle
    (C.name x) (C.name y) (.inl (C.visible x)) (.inl (C.visible y))]


end Trail

lemma close_limit {ι : Type*} {l : Filter ι} {f g b : ι → ℝ} {x : ℝ}
    (hg : Tendsto g l (𝓝 x)) (hb : Tendsto b l (𝓝 0))
    (h : ∀ᶠ i in l, |f i - g i| ≤ b i) : Tendsto f l (𝓝 x) := by
  have t := (squeeze_zero_norm' (f := fun i => f i - g i) h hb).add hg
  simpa using t

namespace Trail

variable {a : Air K} {c : ℝ} (T : Trail S a c)

abbrev Index (S : Scene) := Chart S × ℕ

def mark (i : Index S) : a.State S c := a.mark i.1 i.2 (T.p i.1 i.2)

abbrev Also (S : Scene) (a : Air K) (c : ℝ) :=
  (i : Index S) → QPrice S.Site a.v a.na (c / date i.2)

def state (q : Also S a c) (i : Index S) : a.State S c :=
  ⟨date i.2,date_pos _,q i⟩

variable {M : Atlas S} {q : Also S a c}

def Close (M : Atlas S) (q : Also S a c) :=
  ∀ᶠ i in M.f, i.1.Close i.2 (T.p i.1 i.2) (q i)


lemma close_exists [Price.Geometry] [NumberField K] (M : Atlas S) (hv : Valid a c) :
    ∃ q, T.Close M q := by
  have ultra : a.na = true → IsNonarchimedean a.v := by
    cases hv with
    | base => exact fun _ => trivAV_ultra _
    | place w =>
      cases w with
      | arch => intro h; contradiction
      | fin e =>
        have na (F : Type) [NormedField F] [IsUltrametricDist F] :
            IsNonarchimedean (NormedField.toAbsoluteValue F) :=
          fun x y => IsUltrametricDist.norm_add_le_max x y
        exact fun _ => na (Cp e.1)
  have ex (C : Chart S) (n) :
      ∃ q, C.Sound (T.p C n).dist (η n) → C.Close n (T.p C n) q := by
    by_cases h : C.Sound (T.p C n).dist (η n)
    · obtain ⟨q,hq⟩ := C.relocate n _ h ultra (by cash [hv.nn])
      exact ⟨q,fun _ => hq⟩
    · exact ⟨(T.p C n).pull C.name, fun hp => (h hp).elim⟩
  choose q h using ex
  exact ⟨fun i => q i.1 i.2,(T.sound_ev M).mono fun i => h i.1 i.2⟩

lemma fits [Price.Geometry] (hq : T.Close M q) :
    Good (M.double.map (state q)).toFilter := by
  change Good (map (state q) M.f)
  refine ⟨tendsto_map'_iff.mpr (large_date.comp M.snd), ?_, ?_, ?_⟩
  · intro x y r h
    rw [tendsto_map'_iff]
    have lim : Tendsto (fun i => 2*i.1.shift i.2) M.f (𝓝 0) := by
      simpa using M.shift.const_mul 2
    exact close_limit (T.step M h) lim (by
      filter_upwards [hq,M.ready x,M.ready y] with i hi hx hy
      exact hi.dist hx hy)

  · intro h R
    rw [eventually_map]
    filter_upwards [hq,M.fst.eventually (M.large (R+1))] with i hi he x hx y hy
    have hr : R+1 ≤ i.1.R := he
    exact hi.core h x (by constructor <;> cash [hx.1,hx.2])
      y (by constructor <;> cash [hy.1,hy.2])
  · intro x y
    rw [tendsto_map'_iff]
    apply squeeze_zero_norm' _ (M.vanish (fun C => (20*C.R + 2)*8))
    filter_upwards [hq,T.sound_ev M,
      M.fst.eventually (M.hidden x),M.fst.eventually (M.hidden y)]
    rintro ⟨C,n⟩ hi hp hx hy
    have h1 := hi.dist (x := S.core x) (y := S.core y) (fun _ => hx) (fun _ => hy)
    dsimp only at *
    rw [C.name_core _ hx,C.name_core _ hy] at h1
    have h2 := hp.core ⟨x,hx⟩ ⟨y,hy⟩
    dsimp only at h2
    have ey : |(q (C,n)).dist (S.core x) (S.core y) - dist x y| ≤ 2*C.shift n + 2*η n := by
      rw [Real.dist_eq]
      cash
    simp only [Function.comp_apply,state,Real.norm_eq_abs,abs_mul]
    have ln := Real.log_nonneg (by cash [date_pos n] : 1 ≤ (date n:ℝ))
    rw [abs_of_nonneg ln]
    apply (mul_le_mul ey (log_date n) ln (by cash [C.shift_pos n])).trans
    unfold Chart.shift η
    have : 1 ≤ N n := by cash unfold [N]
    field_simp
    cash


lemma action_near (hq : T.Close M q) (m : Menu S K) (j : Option m.I) :
    Tendsto (fun i =>
      m.action a.σ (T.mark i) j - m.action a.σ (state q i) j) M.f (𝓝 0) := by
  cases j with
  | none => simp [Menu.action]
  | some j =>
    let g := m.card j
    obtain ⟨b,hb⟩ := g.format_date
    apply squeeze_zero_norm' _ (M.vanish (fun C => g.rate * (10*C.R) * b))
    filter_upwards [hq,M.snd.eventually hb,
      eventually_all.mpr (fun d => M.ready (g.site d))]
    rintro ⟨C,n⟩ hi hn h
    let r := g.round (date n)
    have hcost := hi.real r.lay (a.σ ∘ r.tensor) g.site h
    change ‖g.play _ _ - g.play _ _‖ ≤ _
    simp only [Card.play,mark,Air.mark,state,add_sub_add_left_eq_sub,← mul_sub,
      Real.norm_eq_abs,abs_mul,abs_of_pos g.pos]
    rw [abs_sub_comm]
    apply (mul_le_mul_of_nonneg_left (hcost.trans
      (mul_le_mul_of_nonneg_left hn (C.shift_pos n).le)) g.pos.le).trans
    dsimp only [Chart.shift]
    apply le_of_eq
    have := Npos n
    field_simp

lemma near (hq : T.Close M q) (m : Menu S K) :
    Tendsto (fun i => m.play a.σ (T.mark i) - m.play a.σ (state q i)) M.f (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  filter_upwards [eventually_all.mpr fun j =>
    Metric.tendsto_nhds.mp (T.action_near hq m j) (δ/2) (by cash)] with i hi
  simp only [Real.dist_eq,sub_zero] at *
  have left : m.play a.σ (T.mark i) ≤ m.play a.σ (state q i) + δ/2 :=
    ciSup_le (fun j => by cash [hi j,m.le_play a.σ (state q i) j])
  have right : m.play a.σ (state q i) ≤ m.play a.σ (T.mark i) + δ/2 :=
    ciSup_le (fun j => by cash [hi j,m.le_play a.σ (T.mark i) j])
  cash

lemma representative [NumberField K] [Price.Geometry] (M : Atlas S) (h : Valid a c) :
    ∃ p : a.Rep S c, ∀ m : Menu S K,
      Tendsto (fun i => m.play a.σ (T.mark i)) M.f (𝓝 (m.eval a.σ p)) := by
  obtain ⟨q,hq⟩ := T.close_exists M h
  let p : a.Rep S c := ⟨_, T.fits hq⟩
  refine ⟨p,fun m => ?_⟩
  have t : Tendsto (fun i => m.play a.σ (state q i)) M.f (𝓝 (m.eval a.σ p)) :=
    tendsto_map'_iff.mp (m.tendsto a.σ p h.mode)
  simpa using (T.near hq m).add t

end Trail
end OAI.NumberTheory.RankCircuits.PF
