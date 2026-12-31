module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame.CloseOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Support

/-!
# Preorder on flags in addressed scenes

Compare two points by costs against all (uniformly tame) static tests,
and motions against gates. At this stage the tests need not include further
fresh-factor extensions. We compare the *extended points* each time.
All comparisons are up to negligible error.
-/

@[expose] public section

noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

/-- A scene with an address for each pane. -/
structure Arena (g : Geo) where
  J : Type
  [fin : Fintype J]
  scene : Scene g.S J
  addr : J → g.Addr

attribute [instance] Arena.fin

namespace Arena

variable {g : Geo} (a : Arena g) {A : Alphabet}

abbrev Flag (A) := a.scene.Flag A
abbrev draw (F : g.Addr → g.S.Flag A) := a.scene.draw (F ∘ a.addr)
abbrev act (k : g.Addr → A.Gate A) := a.scene.act (k ∘ a.addr)

lemma draw_dist {F G : g.Addr → g.S.Flag A} (h : a.scene.Sound)
    {d : ℝ} (h₁ : 0 ≤ d) (h₂ : ∀ i, dist (F i) (G i) ≤ d) :
    dist (a.draw F) (a.draw G) ≤ d := h.dist_draw_le _ _ h₁ (fun _ _ => h₂ _)

/-- The arena of any slot divided into pixel addresses. -/
abbrev slot (g : Geo) (X : Shape g.K) : Arena g where
  J := g.Addr
  scene := g.scene X
  addr := id

end Arena

open _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame

variable {I : Type} {U : UFrame I} (s : Frame U)
  {g : I → Geo} {A : I → Alphabet}

abbrev Arenas (g : I → Geo) := ∀ i, Arena (g i)
abbrev Test (g : I → Geo) (A : I → Alphabet) := ∀ i, (g i).Addr → (g i).S.Flag (A i)
abbrev Move (g : I → Geo) (A : I → Alphabet) := ∀ i, (g i).Addr → (A i).Gate (A i)

namespace Arenas

variable (a : Arenas g)

abbrev Flags (A : I → Alphabet) := ∀ i, (a i).Flag (A i)
abbrev draw (F : Test g A) : a.Flags A := fun i => (a i).draw (F i)
abbrev act (k : Move g A) (x : a.Flags A) : a.Flags A := fun i => (a i).act (k i) (x i)

abbrev Sound (_s : Frame U) (a : Arenas g) : Prop :=
  ∀ᶠ i in U.f, (a i).scene.Sound

namespace Sound

variable {s a} (h : Sound s a) {x y : a.Flags A} {F G : Test g A}
include h

lemma act_close (k : Move g A) (hc : s.Close x y) : s.Close (a.act k x) (a.act k y) :=
  hc.of_dist_le (h.mono (fun _ hi => (hi.dist_act ..).le))

lemma act_sized (k : Move g A) (hx : s.Sized x) : s.Sized (a.act k x) := by
  apply Sized.of_le hx.moderate
  unfold Sound at h
  ultra [h] with i hi
  simpa only [hi.act_zero, Pi.zero_apply] using (hi.dist_act (k i ∘ (a i).addr) (x i) 0).le

lemma draw_close (hf : ∀ e : ∀ i, (g i).Addr,
    s.Close (fun i => F i (e i)) (fun i => G i (e i))) :
    s.Close (a.draw F) (a.draw G) := by
  have hn (i) : Nonempty (g i).Addr := ⟨(g i).C.tag 1⟩
  have hm (i) := Finset.univ.exists_max_image (fun j => dist (F i j) (G i j)) Finset.univ_nonempty
  choose e _ he using hm
  apply (hf e).of_dist_le
  exact h.mono fun i hi => Arena.draw_dist _ hi dist_nonneg (fun j => he i j (Finset.mem_univ _))

lemma draw_tame (hf : s.Uniform F) : s.Tame (a.draw F) := by
  obtain ⟨r, hp, hr, hh⟩ := hf.obtain_pos
  let G i j := clip (r i) (F i j)
  have hc := h.draw_close (G := G) (fun e => (hh e).close_clip)
  exact ⟨_, hr, _, h.mono (fun i hi => hi.draw_inRange
    (fun _ => clip_range (hp i).le _)), hc⟩

lemma draw_sized (hf : s.Uniform F) : s.Sized (a.draw F) :=
  (h.draw_tame hf).sized

end Sound
end Arenas

/-- The offering (cost and motion functional) of x beats y's. -/
structure Better (a : Arenas g) (x : a.Flags A) (b : Arenas g) (y : b.Flags A) : Prop where
  pair (F : Test g A) : s.Uniform F →
    s.CostLE (s.hp y (b.draw F)) (s.hp x (a.draw F))
  motion (k : Move g A) :
    s.CostLE (s.hd x (a.act k x)) (s.hd y (b.act k y))

namespace Better

variable {s} {a b c : Arenas g} {x x' : a.Flags A} {y : b.Flags A} {z : c.Flags A}

lemma refl : Better s a x a x := ⟨fun _ _ => .rfl, fun _ => .rfl⟩

lemma trans (h : Better s a x b y) (f : Better s b y c z) : Better s a x c z :=
  ⟨fun F ht => (f.pair F ht).trans (h.pair F ht), fun k => (h.motion k).trans (f.motion k)⟩

lemma of_close (ha : a.Sound s) (hx : s.Close x x') : Better s a x a x' :=
  ⟨fun _ ht => hx.symm.hp_left (ha.draw_sized ht), fun k => hx.hd (ha.act_close k hx)⟩

end Better

/-- Beam comparison. -/
structure Contracts (a b : Arenas g)
    (p : ∀ i, Beam (a i).scene.toScreen (b i).scene.toScreen) : Prop where
  dist {A : I → Alphabet} {x y : a.Flags A} :
    s.Sized x → s.Sized y →
      s.CostLE (s.hd (fun i => (p i).flag (x i)) (fun i => (p i).flag (y i))) (s.hd x y)
  pair {A : I → Alphabet} {x y : a.Flags A} :
    s.Tame x → s.Tame y →
      s.CostLE (s.hp x y) (s.hp (fun i => (p i).flag (x i)) (fun i => (p i).flag (y i)))

/-- Spatial compatibility of a beam. -/
structure Respects {g : Geo} (a b : Arena g)
    (p : Beam a.scene.toScreen b.scene.toScreen) : Prop where
  draw {A : Alphabet} (F : g.Addr → g.S.Flag A) : p.flag (a.draw F) = b.draw F
  act {A : Alphabet} (k : g.Addr → A.Gate A) (x : a.Flag A) : p.flag (a.act k x) = b.act k (p.flag x)

structure Encounter (a b : Arenas g)
    (p : ∀ i, Beam (a i).scene.toScreen (b i).scene.toScreen) : Prop extends Contracts s a b p where
  left : a.Sound s
  right : b.Sound s
  respects : ∀ᶠ i in U.f, Respects (a i) (b i) (p i)

variable {s} {a b : Arenas g} {p : ∀ i, Beam (a i).scene.toScreen (b i).scene.toScreen}
  {x y : a.Flags A}

lemma Contracts.sized (h : Contracts s a b p) (hx : s.Sized x) :
    s.Sized (fun i => (p i).flag (x i)) := by
  have := h.dist hx Sized.zero
  simp only [Pi.zero_apply, Beam.flag_zero] at this
  exact this.moderate hd_nonneg hx

lemma Contracts.close (h : Contracts s a b p) (hx : s.Sized x) (hc : s.Close x y) :
    s.Close (fun i => (p i).flag (x i)) (fun i => (p i).flag (y i)) :=
  ((h.dist hx (hx.close hc)).trans (CostLE.zero hc)).negligible hd_nonneg

/-- Forward comparison. The reverse uses support. -/
lemma Encounter.better (h : Encounter s a b p) (hx : s.Tame x) :
    Better s b (fun i => (p i).flag (x i)) a x where
  pair F ht := by
    apply (h.pair hx (h.left.draw_tame ht)).trans_le
    ultra [h.respects] with i hi
    exact le_of_eq (congrArg (fun v : (b i).Flag (A i) => ((p i).flag (x i)).pair v.toScore)
      (hi.draw (F i)))
  motion k := by
    refine CostLE.trans ?_ (h.dist hx.sized (h.left.act_sized k hx.sized))
    apply CostLE.of_le
    ultra [h.respects] with i hi
    exact le_of_eq (congrArg _ (hi.act (k i) _).symm)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

/-!
## Offering comparison by support

If q supports z, i.e. the objective at test x is pairing through
beam with q, then z has better offerings. Use that drawing tests costs
nearly nothing and moves preserve fees (modulo small errors).
-/

open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Analysis.Langlands

namespace Frame.CostLE

variable {I : Type} {U : UFrame I} {s : Frame U} {x y z : U.H ℝ}

lemma cancel (h : s.CostLE (x+z) (y+z)) : s.CostLE x y := by simpa [CostLE] using h

lemma sq_of (h : s.CostLE x y) (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : Moderate s.M y) :
    s.CostLE (x^2) (y^2) := by
  have := (h.mul_left hx (h.moderate hx hm)).trans (h.mul_right hy hm)
  simpa [pow_two] using this

lemma of_bound_add (he : Negligible s.M z) {a b : U.H ℝ}
    (ha : s.CostLE a b) (h : x + b ≤ y + a + z) : s.CostLE x y :=
  ((of_bound he h).trans (add .rfl ha)).cancel

lemma undo (ha : Negligible s.M (z - 1)) (hx : Moderate s.M x) :
    s.CostLE x (z*x) :=
  of_bound ((ha.mul_moderate hx).neg) (le_of_eq (by ring))

lemma factor_le (ha : Negligible s.M (z - 1)) (hx : Moderate s.M x) :
    s.CostLE (z*x) x :=
  of_bound (ha.mul_moderate hx) (le_of_eq (by ring))

end Frame.CostLE

namespace Proj
open _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame

section

variable {g : Geo}

structure Friendly (a : Arena g) (f : Fee a.scene.toScreen) (η : ℝ) : Prop where
  pay_draw {A} (F : g.Addr → g.S.Flag A) (M : ℝ) (hm : 0 < M)
      (hf : ∀ i, (F i).InRange (-M) M) : f.pay (a.draw F) ≤ ↑(η * M : ℝ)
  pay_act {A} (k : g.Addr → A.Gate A) (x : a.Flag A) (M : ℝ) (hm : 0 < M)
      (hx : x.InRange (-M) M) : f.pay (a.act k x) ≤ f.pay x + ↑(η * M : ℝ)

/-- Beam-based support with scalar factor. -/
structure Faces (a b : Arena g)
    (p : Beam a.scene.toScreen b.scene.toScreen) (f : Fee a.scene.toScreen)
    (δ M k t : ℝ) {A} (x : a.Flag A) (y : b.Flag A) : Prop
    extends Supported f δ M k (fun u Z => t * screenObj p y u Z) x where
  factor : 0 ≤ t

namespace Faces

variable {a b : Arena g} {p : Beam a.scene.toScreen b.scene.toScreen}
    {f : Fee a.scene.toScreen} {δ M k t η : ℝ}
    {A : Alphabet} {x : a.Flag A} {y : b.Flag A}
    (h : Faces a b p f δ M k t x y) (ha : a.scene.Sound)
    (hp : Respects a b p) (hf : Friendly a f η)

include h ha hp hf

lemma cost (F : g.Addr → g.S.Flag A) {r} (hr : 0 < r)
    (hrg : ∀ i, (F i).InRange (-r) r) :
    t * y.pair (b.draw F) ≤
      x.pair (a.draw F) + (k * η * r + δ * (1000 * M * r)) := by
  have ht := h.toSupported.lower (.refl A) (a.draw F) hr
    (ha.draw_inRange (fun _ => hrg _)) (hf.pay_draw F r hr hrg)
  rw [screenObj, Rack.run_refl, Rack.run_refl, hp.draw] at ht
  exact ht.trans (le_of_eq (by ring))

lemma motion (hb : b.scene.Sound) (gates : g.Addr → A.Gate A) :
    2 * dist x (a.act gates x)^2 ≤
      t * (dist y (b.act gates y)^2 + dist (p.flag x) (p.flag (a.act gates x))^2)
        + (k * η * (4*M) + δ * (8000*M*M)) := by
  let inv i := (gates i).symm
  have e : a.act gates (a.act inv x) = x := ha.act_act_symm _ x
  have e' : b.act gates (p.flag (a.act inv x)) = p.flag x := by rw [← hp.act, e]
  refine (h.toSupported.motion p y (b.act gates y) h.factor ?_ (a.act gates x) (a.act inv x)
    (ha.act_inRange _ h.range) (ha.act_inRange _ h.range)
    (hf.pay_act _ _ M h.pos h.range) (hf.pay_act _ _ M h.pos h.range)
    (ha.pair_act _ x x) ?_ ?_ ?_).trans (le_of_eq (by ring))
  · intro w; simp [screenObj]
  · nth_rw 4 [← e]; exact (ha.pair_act _ x (a.act inv x)).symm
  · rw [hp.act]; exact hb.pair_act _ _ _
  · rw [← e']; exact hb.pair_act _ _ _

end Faces
end

variable {I : Type} {U : UFrame I} {s : Frame U} {g : I → Geo} {A : I → Alphabet}
    {a b : Arenas g} {p : ∀ i, Beam (a i).scene.toScreen (b i).scene.toScreen}

private lemma motion_aux {x y u t e : U.H ℝ}
    (hh : 2 * x^2 ≤ t * (y^2 + u^2) + e) (ht : Negligible s.M (t-1)) (he : Negligible s.M e)
    (hx : Moderate s.M x) (hy : Moderate s.M y)
    (hx' : 0 ≤ x) (hy' : 0 ≤ y) (hu' : 0 ≤ u) (hu : s.CostLE u x) :
    s.CostLE x y := by
  apply CostLE.of_sq _ hy'
  rw [two_mul] at hh
  exact (((CostLE.of_bound he hh).trans (CostLE.factor_le ht
    ((hy.pow _).add ((hu.moderate hu' hx).pow _)))).trans
    (CostLE.add .rfl (hu.sq_of hu' hx' hx))).cancel

lemma Encounter.of_support (h : Encounter s a b p) {x : a.Flags A} {y : b.Flags A}
    {f : ∀ i, Fee (a i).scene.toScreen} {δ M k t η : I → ℝ}
    (hf : ∀ᶠ i in U.f, Friendly (a i) (f i) (η i))
    (hs : ∀ᶠ i in U.f,
      Faces (a i) (b i) (p i) (f i) (δ i) (M i) (k i) (t i) (x i) (y i))
    (hy : s.Sized y)
    (ht : Negligible s.M (U.cls t - 1))
    (hm : Moderate s.M (U.cls M))
    (hk : Negligible s.M (U.cls k * U.cls η))
    (hd : Negligible s.M (U.cls δ)) : Better s a x b y := by
  have ha : ∀ᶠ i in U.f, (a i).scene.Sound := h.left
  have hb : ∀ᶠ i in U.f, (b i).scene.Sound := h.right
  have hx : s.Sized x := Tame.sized ⟨_, hm, Soft.of_inRange (hs.mono fun _ hi => hi.range)⟩
  constructor
  · intro F hF
    obtain ⟨r, hr, hr', hrF⟩ := hF.obtain_pos
    let G : Test g A := fun i j => clip (r i) (F i j)
    have c := h.right.draw_close (G := G) (fun e => (hrF e).close_clip)
    refine (c.hp_right hy).trans (CostLE.trans ?_ ((h.left.draw_close
      (G := G) (fun e => (hrF e).close_clip)).symm.hp_right hx))
    refine (CostLE.undo ht (hy.hp ((h.right.draw_sized hF).close c))).trans ?_
    apply CostLE.of_bound ((hk.mul_moderate hr').add
      (hd.mul_moderate (((limited_ofNat 1000).moderate.mul hm).mul hr')))
    ultra [ha, h.respects, hf, hs] with i hai hp hfi hsi
    exact hsi.cost hai hp hfi (G i) (hr i) (fun _ => clip_range (hr i).le _)
  · intro K
    have hx' := h.left.act_sized K hx
    have hy' := h.right.act_sized K hy
    have hu := h.dist hx hx'
    refine motion_aux ?_ ht ((hk.mul_moderate ((limited_ofNat 4).moderate.mul hm)).add
      (hd.mul_moderate (((limited_ofNat 8000).moderate.mul hm).mul hm)))
      (hx.hd hx') (hy.hd hy') hd_nonneg hd_nonneg hd_nonneg hu
    ultra [ha, h.respects, hf, hs, hb] with i hai hp hfi hsi hbi
    exact hsi.motion hai hp hfi hbi (K i)

end Proj
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
