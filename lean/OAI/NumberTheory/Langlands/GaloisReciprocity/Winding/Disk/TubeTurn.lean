module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Tubes
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Axle
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.TrackShield

/-!
# Turn through a tube
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open BLine ArithmeticIntersections Mixed
variable {X Y Z : Type}
variable {p : Nat.Primes} {Λ : Type}
    {C : Crown p Λ} {R : AinfC p → ℝ → X} {o : X} {q : Y}
    {r : Λ → ℝ → X} {m : Λ → ℝ → Y}
    {I : Ink p X} {J : Ink p Y} {L : ℝ}

def Node.atColor (w : Node p) (C : Crown p Λ) (R : AinfC p → ℝ → X) (y : Y) :
    Sample Λ X Y :=
  ⟨C.depths w.x, R w.lift (C.span w.x), y⟩

variable [Fintype Λ]

lemma Node.atColor_span (w : Node p) (y : Y) :
    (w.atColor C R y).span = C.span w.x :=
  (C.span_eq w.x).symm

variable [Lattice X] {w : Node p}

lemma Node.OK.good (hw : w.OK C) (hr : Roll C I o r R) (y : Y) :
    (w.atColor C R y).Good o := by
  constructor
  · exact Crown.nonneg hw.center.small
  · rw [atColor_span]
    exact hw.center.span_pos
  · have hp := hw.center.span_pos.le
    exact (hr.anti hw.root Set.self_mem_Ici hp hp).trans_eq (hr.zero hw.root)

lemma Node.OK.top (hw : w.OK C) (hr : Roll C I o r R) {τ}
    (hc : C.Light τ) {y}
    (hy : ∀ i, C.Near w.x i → y = m i (L * C.span w.x)) :
    Sample.Top r m L τ (w.atColor C R y) := by
  obtain ⟨i,hi⟩ := C.near w.x
  have hd := hw.center.pos hi.mem
  refine ⟨(hw.good hr y).nonneg, i, hd, ?_, ?_, ?_⟩
  · rw [atColor_span]
    exact (Crown.span_sub hi).trans (hc _ hi.mem)
  · refine (hr.anti hw.root hd.le hw.center.span_pos.le
      (Crown.depths_le hw.center.small hi.mem)).trans_eq ?_
    refine hr.atDepth hw.root hi.mem hd ?_
    rw [hw.theta,Crown.depths_eq hi.mem,neg_neg,
      Real.exp_log (dist_pos.mpr (hw.center.ne hi.mem))]
  · rw [atColor_span]
    exact hy i hi

variable [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y] [Lattice Z] [Ranked Z] [BT Z]
    {P : BT.Product X Y Z} [MetricSpace Y]
    {U : Set (Paper p)} {n : Ground p → Node p}
    {a b : ℝ} {g : Ground p → Y}

lemma Tube.turn (h : Tube C a b U n) (hL : 0 < L)
    (hp : Partner P I J) (hr : Roll C I o r R)
    (hg : Teeth J q g)
    {u v} (hu : a < u) (hv : v < b) {src : Set (Sample Λ X Y)}
    (hc : ∀ z, pt z ∈ U → C.span (n z).x ≤ u ∨ v ≤ C.span (n z).x →
      (n z).atColor C R (shorten q (g z) (L*C.span (n z).x) (L*b)) ∈ src) :
    Turn P q L src ((n 0).atColor C R (shorten q (g 0) (L*C.span (n 0).x) (L*b))) := by
  let s z := (n z).atColor C R (shorten q (g z) (L*C.span (n z).x) (L*b))
  have hspan (z) (hz : pt z ∈ U) : 0 < C.span (n z).x ∧ C.span (n z).x ≤ b :=
    ⟨(h.node z hz).center.span_pos, (h.span z hz).2.le⟩
  have he (z) (hz : pt z ∈ U) : (s z).Extension q L (L*b) (g z) := by
    unfold s
    constructor
    · exact Crown.nonneg (h.node z hz).center.small
    · rw [Node.atColor_span]
      exact mul_pos hL (hspan z hz).1
    · rw [Node.atColor_span]
      exact mul_le_mul_of_nonneg_left (hspan z hz).2 hL.le
    · rw [Node.atColor_span]; rfl
  refine ⟨_,_,he 0 h.zero,?_⟩
  intro w t c d hs
  have hw : WPSHOn U (fun z =>
      gap ((s z).axle P q (L*b) (g z) w) (shift t (c+∑ i, (s z).depths i * d i))) := by
    refine hp.gap t h.isOpen ?_ (hg h.isOpen h.inside _) ?_
    · refine hr.draws h.isOpen h.path ?_ (fun z hz => ⟨(hspan z hz).1.le,(hspan z hz).2⟩)
      exact HarmOn.sum fun i _ => h.harm i
    · refine (harmOn_const _).add (HarmOn.sum fun i _ => ?_)
      simp_rw [mul_comm _ (d i)]
      exact (h.harm i).const_mul _
  exact gap_nonpos.mp (h.collar hw hu hv (fun z hz ho =>
    gap_nonpos.mpr (hs _ (hc z hz ho) _ (he z hz))))

lemma Tubes.lowTurn (h : Tubes C) (hL : 0 < L)
    (hp : Partner P I J) (hr : Roll C I o r R)
    {g₀ : ℝ → Y} (hg : Earlier q g₀) (hw : w.OK C)
    (ha : 0 < a) (hab : C.span w.x ∈ Set.Ioo a b)
    {u v} (hu : a < u) (hv : v < b) {src : Set (Sample Λ X Y)}
    (hc : ∀ w' : Node p, w'.OK C → C.span w'.x ∈ Set.Ioo a b →
      C.span w'.x ≤ u ∨ v ≤ C.span w'.x →
        w'.atColor C R (g₀ (L * C.span w'.x)) ∈ src) :
    Turn P q L src (w.atColor C R (g₀ (L*C.span w.x))) := by
  obtain ⟨F,hF⟩ := h.flares ha hw.center
  obtain ⟨U,n,hn,rfl,_⟩ := h.lift hw ha hab hF
  have hg' : Teeth J q (fun _ => g₀ (L*b)) :=
    fun _ hU _ a => hp.const _ hU
  have he (t) (ht : t ∈ Set.Ioo a b) :
      shorten q (g₀ (L*b)) (L*t) (L*b) = g₀ (L*t) :=
    hg (mul_pos hL (ha.trans ht.1)) (mul_le_mul_of_nonneg_left ht.2.le hL.le)
  rw [← he _ hab]
  refine hn.turn hL hp hr hg' hu hv (fun z hz ho => ?_)
  rw [he _ (hn.span z hz)]
  exact hc _ (hn.node z hz) (hn.span z hz) ho

lemma Tubes.highTurn (h : Tubes C) (hL : 0 < L)
    (hp : Partner P I J) (hr : Roll C I o r R)
    (hw : w.OK C) (ha : 0 < a) (hab : C.span w.x ∈ Set.Ioo a b)
    {T : Cp p → Y → Prop}
    {F} (hF : Flare C a w.x F) (hg : Teeth J q g)
    (hT : ∀ z, ‖z‖ < 1 →
      let x := F.eval z.sharp
      C.At x → C.span x < b →
        T x (shorten q (g z) (L*C.span x) (L*b)))
    {u v} (hu : a < u) (hv : v < b) {src : Set (Sample Λ X Y)}
    (hc : ∀ w' : Node p, w'.OK C → C.span w'.x ∈ Set.Ioo a b →
      C.span w'.x ≤ u ∨ v ≤ C.span w'.x → ∀ y, T w'.x y →
        w'.atColor C R y ∈ src) :
    ∃ y, T w.x y ∧ Turn P q L src (w.atColor C R y) := by
  obtain ⟨U,n,hn,rfl,he⟩ := h.lift hw ha hab hF
  have ht (z) (hz : pt z ∈ U) :
      T (n z).x (shorten q (g z) (L*C.span (n z).x) (L*b)) := by
    have htz := hT z (hn.inside z hz)
    rw [← he] at htz
    exact htz (hn.node z hz).center (hn.span z hz).2
  exact ⟨_, ht 0 hn.zero, hn.turn hL hp hr hg hu hv (fun z hz ho =>
    hc _ (hn.node z hz) (hn.span z hz) ho _ (ht z hz))⟩

variable {τ : ℝ} {i : Λ} {d : ℝ}

omit [Ranked X] [BT X] in
lemma Roll.exitProbe (hr : Roll C I o r R) (hc : C.Light τ)
    (hi : i ∈ C.tips) (hd : τ < d)
    {x} (hx : x ∈ probes p R (C.root i) d) :
    ∃ w : Node p, w.OK C ∧ C.Near w.x i ∧
      C.span w.x ∈ Set.Icc d (3*d) ∧ C.leaf i d ≤ C.depths w.x ∧
      x ≤ R w.lift (C.span w.x) := by
  obtain ⟨y,t,hy,⟨ht,ht'⟩,he,rfl⟩ := hx
  have hl := hc.late hi (he.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg (hd.trans_le ht))))
  have hw := hl.at_ (dist_pos.mp (he.symm ▸ Real.exp_pos _))
  have hv : C.depths (theta p y) i = t := by rw [Crown.depths_eq hi, he, Real.log_exp, neg_neg]
  have hlow : d ≤ C.span (theta p y) :=
    ht.trans (hv ▸ Crown.depths_le hw.small hi)
  have hhigh : C.span (theta p y) ≤ 3*d := by
    rw [hl.span,hv]
    linarith only [ht',hc _ hi,hd]
  refine ⟨⟨_,y⟩,⟨hw,hy,rfl⟩,(hl.near_iff i).mpr rfl, ⟨hlow,hhigh⟩,
    ?_,hr.anti hy hw.span_pos.le (hw.span_pos.le.trans hhigh) hhigh⟩
  dsimp only
  rw [hl.depths, hv]
  exact C.leaf_mono i ht

lemma Tubes.shield [BTMetric Y] [BT.Flat Y] [BT.Charted Z] {A D}
    (h : Tubes C) (hp : Partner P I J)
    (hr : Roll C I o r R) (hs : Shade C J q m L D) (hL : 0 < L)
    (hc : C.Light τ) (hi : i ∈ C.tips) (hd : τ < d) (hD : D ≤ d) (hA : 0 ≤ A) :
    Shield P o q r m L A i (C.leaf i d) (probes p R (C.root i) d) := by
  have ht := hc.nonneg
  have hd' : 0 < d := ht.trans_lt hd
  have hδ := Crown.leaf_nonneg hi hd'.le
  have hδ' : 0 < ∑ j, C.leaf i d j := by
    rw [C.sum_leaf]
    exact add_pos_of_pos_of_nonneg hd' (Crown.contact_nonneg hi)
  have hdeep : D ≤ 3*d := hD.trans (by linarith only [hd'])
  refine shield_of_track hL hA hs.1 hδ hδ' ht (show 0 ≤ 3*d by positivity) ?_
  intro lo roof hlo _
  obtain ⟨a,b,m₀,ha,hab,hb,earlier,high⟩ := hs.2
  obtain ⟨H,hH⟩ := exists_gt (max roof (3*d))
  have hbH := hb.trans hdeep
  have hH' := (le_max_right ..).trans_lt hH
  obtain ⟨u,hu,hu'⟩ := exists_between hab
  obtain ⟨v,hv,hv'⟩ := exists_between hu'
  let checkpoint (t : Set ℝ) : Set (Sample Λ X Y) :=
    {s | ∃ w : Node p, w.OK C ∧ C.span w.x ∈ t ∧
      s = w.atColor C R (m₀ (L*C.span w.x))}
  let U := checkpoint (Set.Ioc a u)
  let V := checkpoint (Set.Ico v b)
  let exit : Set (Sample Λ X Y) :=
    {s | Turn P q L (U ∪
      {s | Sample.Top r m L τ s ∧ s.span ∈ Set.Icc roof H}) s}
  have hex (w : Node p) (hw : w.OK C) (hs : C.span w.x ∈ Set.Ioo a H) :
      ∃ y, Tint C m L b D m₀ w.x y ∧ w.atColor C R y ∈ exit := by
    obtain ⟨F,g,hF,hg,hT⟩ := high hw.center hs.1 hs.2
    refine h.highTurn hL hp hr hw ha hs hF hg hT hu hH ?_
    rintro w' hw' hs' (hu₁|hu₁) y hy
    · exact Or.inl ⟨w', hw', ⟨hs'.1, hu₁⟩, by rw [hy.1 (hu₁.trans hu'.le)]⟩
    · exact Or.inr ⟨hw'.top hr hc (hy.2 (hdeep.trans ((le_max_right ..).trans hu₁))),
        by rw [Node.atColor_span]; exact ⟨(le_max_left ..).trans hu₁,hs'.2.le⟩⟩
  refine ⟨H,U,V,exit,u,v,lt_trans (by positivity) hH', ha.trans hu,hv, ?_,?_,?_,?_,?_⟩
  · rintro _ ⟨w,hw,hs,rfl⟩
    exact ⟨hw.good hr _, by rw [Node.atColor_span]; exact hs.2⟩
  · rintro _ ⟨w,hw,hs,rfl⟩
    rw [Node.atColor_span]; exact hs.1
  · apply pathway_of_turn
    rintro _ ⟨w,hw,hs,rfl⟩
    obtain ⟨a',ha₁,ha₂⟩ := exists_between (lt_min hlo ha)
    refine h.lowTurn hL hp hr earlier hw ha₁
      ⟨(ha₂.trans_le (min_le_right ..)).trans hs.1, hs.2.trans_lt hu'⟩
      (ha₂.trans_le (min_le_left ..)) hv' ?_
    rintro w' hw' hs' (hv₁|hv₁)
    · exact Or.inl ⟨hw'.good hr _, by rw [Node.atColor_span]; exact hv₁⟩
    · exact Or.inr ⟨w', hw', ⟨hv₁,hs'.2⟩, rfl⟩
  · apply pathway_of_turn
    rintro s (⟨w,hw,hs,rfl⟩ | hturn)
    · obtain ⟨y,hy,hye⟩ := hex w hw
        ⟨(hu.trans hv).trans_le hs.1, (hs.2.trans_le hbH).trans hH'⟩
      rw [← hy.1 hs.2.le]
      exact hye
    · exact hturn
  · intro x hx
    obtain ⟨w,hw,hwi,⟨hlo',hhi⟩,hle,hx⟩ := hr.exitProbe hc hi hd hx
    have hs := hD.trans hlo'
    obtain ⟨y,hy,hye⟩ := hex w hw ⟨hab.trans_le (hb.trans hs), hhi.trans_lt hH'⟩
    refine ⟨_, hye, hle, ?_, hx, ?_⟩
    · rw [Node.atColor_span]; exact hhi
    · rw [Node.atColor_span]
      exact hy.2 hs i hwi

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
