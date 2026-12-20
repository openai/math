module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Patch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Resolution Encoder Stage Real Filter

variable {K : Type} [Field K]

namespace Game

variable (G : Game K) [G.Live] {z : Zoom K} {C g : ℝ}

/-- Realize a triform. -/
lemma triform (hf : Fuel z C) (hg : 32 ≤ g)
    {x y t : G.Signal} {a b c : ℝ}
    (hx : Width z a x) (hy : Width z b y) (ht : Width z c t) :
    G.Get g (fun U => ∃ d : G.Signal, Width z (a+b+c+2*C*g) d ∧
      ∀ w ∈ U, ∀ᶠ n in atTop, ∀ p : w.R.Point,
        p.e (w.e d) = w.tri n p (tray x y t)) := by
  have hc := hf.big
  have h {x y a b} := G.selector (x := x) (y := y) (a := a) (b := b) hf (show 32 ≤ g+2 by cash)
    (d := corner) (by simp only [corner]; lcash)
  refine ((h hx (hy.mul ht)).both
    ((h hy (ht.mul hx)).both (h ht (hx.mul hy)) (c := g+1) (by cash) (by cash))
    (by cash) le_rfl).map ?_
  rintro U ⟨⟨s,hs,cs⟩, ⟨u,hu,cu⟩, v,hv,cv⟩
  refine ⟨x*(y*t) - (s+(u+v)), ?_, ?_⟩
  · have w := hu.add (hv.mono (by cash))
    have w' := (hs.mono (by cash)).add w
    exact (((hx.mul (hy.mul ht)).mono (by cash)).sub w').mono (by cash)
  intro w hw
  filter_upwards [cs w hw,cu w hw,cv w hw] with n e f k
  intro p
  simp only [map_sub,map_add,map_mul,e p,f p,k p, Watch.tri_tray,
    tri, tray0, tray1, tray2]

/-- Realize the difference of two triforms with a width saving. -/
lemma triform_diff (hf : Fuel z C) (hg : 32 ≤ g)
    {X Y : Trio G.Signal} {a : Trio ℝ} {s : ℝ}
    (hx : ∀ j, Width z (a j) (X j)) (hy : ∀ j, Width z (a j) (Y j))
    (hs : ∀ j, Width z (a j - s) (X j - Y j)) :
    G.Get g (fun U => ∃ d : G.Signal, Width z (a.total - s + 4*C*g) d ∧
      ∀ w ∈ U, ∀ᶠ n in atTop, ∀ p : w.R.Point,
        p.e (w.e d) = w.tri n p X - w.tri n p Y) := by
  have hc := hf.big
  have h : 32 ≤ g+2 := by cash
  refine (((G.triform hf h (hs 0) (hx 1) (hx 2)).both
    (G.triform hf h (hy 0) (hs 1) (hx 2)) (c := g+1) (by cash) (by cash)).both
    (G.triform hf h (hy 0) (hy 1) (hs 2)) le_rfl (by cash)).map ?_

  rintro U ⟨⟨⟨x,hx',f⟩,y,hy',k⟩,t,ht,c⟩
  refine ⟨x+y+t,
    ((hx'.add (hy'.mono (by cash))).add (ht.mono (by cash))).mono (by cash unfold [Trio.total]),
    ?_⟩
  intro w hw
  filter_upwards [f w hw,k w hw,c w hw] with n e d l
  intro p
  simp only [map_add,e p,d p,l p,Watch.tri_tray,map_sub]
  exact (tri.diff n p (w.triple X) (w.triple Y)).symm

lemma read6 (hf : Fuel z C) (hg : 32 ≤ g)
    {x : G.Signal} {a : ℝ}
    (hx : Width z a x) {u : Cuts} (hu : u.length = 6) :
    G.Get g (fun U =>
      ∃ y : G.Signal, Width z (a+10*C*g) y ∧ (x = 0 → y = 0) ∧
        ∀ w ∈ U, w.Reads u x y) := by
  by_cases e : x = 0
  · rw [e]
    refine Get.pure (fun _ => ⟨0,.zero,id,?_⟩)
    intro w _ p; rw [map_zero,map_zero,map_zero]
  refine (G.read hf hg hx u).map ?_
  rintro _ ⟨y,hy,h⟩
  exact ⟨y,hy.mono (by cash [hf.big]),fun z => (e z).elim,h⟩

end Game

variable {Ω : Type}

/-- Budget for correcting v with one set of children. Each triple has
three nonnegative bulks, bounding difference widths; further, these
bounds may all have the same width bonus. -/
structure Allows (z : Zoom K) (C p cost : ℝ) (v : Ω → K)
    (x : Children (Ω → K)) : Prop where
  spare : Spare p v x
  paid s : ∃ a : Trio ℝ, ∃ b : ℝ,
    (∀ j, 0 ≤ a j) ∧ 0 ≤ b ∧
    (∀ j, Width z (a j - b) (x s j - v)) ∧
    a.total - b + 10^29*C*p ≤ cost

lemma Watch.Reads.fix {w : Watch K Ω} {u} {v y x d}
    (h : w.Reads u v y) (k : w.Reads u (x-v) d) :
    w.Reads u x (y+d) := by
  intro p
  rw [map_add,map_add,h p,k p, ← map_add, ← map_add, ← map_add, add_sub_cancel]

namespace Game

variable (G : Game K) [G.Live] {z : Zoom K} {r : Resolution} {C cost : ℝ}
    {v : G.Signal} {x : Children G.Signal}

/-- Realize the correction term of one patch. -/
lemma correct_one (hf : Fuel z C) (hx : Allows z C r.p cost v x)
    (a : Patch K G.Ω r) :
    G.Get (10^13*r.p) (fun U =>
      ∃ d : G.Signal, Width z (cost - 10^12*r.p) d ∧
        ∀ w ∈ U, a.tile.Sound w v →
          ∃ Z, a.Replaces w x Z ∧
            ∀ᶠ n in atTop, ∀ p : w.R.Point, p.e (w.e d) =
              a.value w n p Z - a.value w n p a.tile.x) := by
  obtain ⟨b,s,b0,s0,sm,le⟩ := hx.paid a.share
  have hr := r.big
  have hc := hf.big
  have hg : 32 ≤ 10^14*r.p := by cash
  refine (Get.batch (fun j => G.read6 hf hg (sm j) (a.tile.length j)) _
    (by rw [Fintype.card_fin]; lcash)).bind le_rfl ?_
  intro U h
  choose f fw f0 read using h
  let Z := a.tile.x + f
  let B j := b j + 10^26*C*r.p
  have wy j : Width z (B j - 1) (a.tile.x j) :=
    ((a.tile.int j).width z).mono (by cash [b0 j] unfold [B])
  have wz j : Width z (B j) (Z j) :=
    ((wy j).add ((fw j).mono (by cash unfold [B]))).mono (by cash)
  have ws j : Width z (B j - s) (Z j - a.tile.x j) := by
    rw [show Z j = _ + f j from rfl, add_sub_cancel_left]
    exact (fw j).mono (by cash unfold [B])
  refine (G.triform_diff hf hg wz
    (fun j => (wy j).mono (by cash)) ws).bind (by cash) ?_
  rintro V ⟨d,wd,h⟩
  refine (G.read hf hg wd a.post).use (by cash) ?_
  rintro W ⟨d',wd',read'⟩ sv su
  refine ⟨d', wd'.mono ?_, ?_⟩
  · have l : a.post.length = 2 := rfl
    rw [l]
    cash unfold [Trio.total,B]
  intro w hw sound
  refine ⟨Z,⟨fun j => (sound.read j).fix (read j w (su hw)),?_⟩,?_⟩
  · intro j e
    simp [Z,f0 j (sub_eq_zero.mpr (hx.spare _ j e))]
  · filter_upwards [h w (sv hw)] with n k
    intro p
    rw [read' w hw p,k p,map_sub]
    rfl

variable {σ : Arch K}

lemma _root_.OAI.NumberTheory.RankCircuits.Sharp.Width.half {a : ℝ} {d : Ω → K}
    (hd : Width (.focus σ) a d) :
    Width (.focus σ) a ((-2 : K)⁻¹ • d) := by
  have b : (Zoom.focus σ).Bound 0 (-2 : K)⁻¹ :=
    ⟨by rw [inv_neg]; exact Half.inv_two.neg, fun _ _ => by norm_num [map_ofNat]⟩
  simpa only [zero_add] using hd.smul b

/-- One folio realization, valid wherever the decomposition holds. -/
lemma correct_folio (hf : Fuel (.focus σ) C) (hx : Allows (.focus σ) C r.p cost v x)
    (f : r.Folio K G.Ω) :
    G.Get (2*r.p) (fun U =>
      ∃ y : G.Signal, Width (.focus σ) cost (y - v) ∧
        ∀ w ∈ U, f.Sound w v → f.Eval w x y) := by
  refine (Get.batch (fun i => G.correct_one hf hx (f i)) _
    (by lcash [r.pages_size,r.big])).map ?_
  intro U h
  choose d wd hd using h
  refine ⟨v + (-2 : K)⁻¹ • ∑ i, d i, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact (Width.sum (fun i _ => wd i) (by rw [Finset.card_univ]; lcash [r.pages_size])).half
  intro w hw sound
  choose Z g k using fun i => hd i w hw (sound.sound i)
  refine ⟨Z,g,?_⟩
  filter_upwards [eventually_all.mpr k] with n hn
  intro p
  simp only [map_add,map_smul,map_sum,fun i => hn i p]
  rw [sound.decomp n p, Finset.sum_sub_distrib, smul_sub, add_sub_cancel]

end Game

/-- Joint propagation properties for two corrected signals. -/
structure Correct (prec : ℝ) (w : Watch K Ω) (v : Ω → K)
    (x : Bool → Children (Ω → K)) (y : Bool → Ω → K) : Prop where
  cross {c : w.R.Hue} {a b} : (∀ s j, c.Like (w.e (x a s j)) (w.e (x b s j))) →
    c.Like (w.e (y a)) (w.e (y b))
  base {c : w.R.Hue} {a} : (∀ s j, c.Like (w.e (x a s j)) (w.e v)) →
    c.Like (w.e (y a)) (w.e v)
  track {T : w.R.Track} {a} {p : w.R.Point} {k} : Funded prec w T (x a) p k →
    T.port k p.r (p.e (w.e (y a)))

namespace Game

/-- Correct a sign signal in two ways, preserving positive-slice
equivalences and forwarding tracking from the children. -/
theorem correct [CharZero K] (G : Game K) [G.Live] {σ : Arch K} {C p : ℝ}
    (hf : Fuel (.focus σ) C) (hp : 32 ≤ p) {v : G.Signal} (hv : Sign v)
    {x : Bool → Children G.Signal} {cost : Bool → ℝ}
    (hx : ∀ a, Allows (.focus σ) C p (cost a) v (x a)) :
    G.Get p (fun U =>
      ∃ y : Bool → G.Signal, (∀ a, Width (.focus σ) (cost a) (y a - v)) ∧
        ∀ w ∈ U, Correct p w v x y) := by
  refine (G.folio ⟨p,hp⟩ hv).bind le_rfl ?_

  rintro U ⟨f,sound⟩
  refine (Get.pair (fun a => G.correct_folio (r := ⟨p,hp⟩) hf (hx a) f)).use
    (by change _ ≤ 2*p-1; cash) ?_
  intro V h sub
  choose y wy hy using h
  refine ⟨y,wy,?_⟩
  intro w hw
  have e := sound w (sub hw)
  have g a := hy a w hw e
  exact ⟨fun h => (g _).like (g _) h,
    fun h => (g _).like e.eval h,
    fun h => (g _).track h⟩

end Game
end OAI.NumberTheory.RankCircuits.Sharp
