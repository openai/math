module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.FormalParameters

/-!
# Lifting homomorphisms through an infinitesimal step

Complete formal groups on smooth algebraic groups. Source ordinary
(here we isolate the property of [p] being Frobenius up to an
invertible coordinate change). No need to assume similitude of target!

To lift through a socle step, lift first as a plain map. Consider the
discrepancy commuting with [p]. It vanishes modulo the socle element,
and its derivative vanishes identically. Therefore it factors through
coordinatewise power; hence through [p] itself (ordinarity). We can
therefore correct our lift. It's additive on the "image" of [p],
and that suffices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

open Jar IsLocalRing
variable {S : Scheme.{0}} {a b c : Jar S} {X Y : AGp S} {ι κ : Type} {p : ℕ}

namespace Jar

def Bleach (f : a ⟶ b) : Prop :=
  maximalIdeal a ≤ RingHom.ker f.val

lemma Bleach.left {f : b ⟶ c} (hf : Bleach f) (e : a ⟶ b) : Bleach (e ≫ f) :=
  fun _ h => hf (pour_mem e h)

lemma Bleach.right {e : a ⟶ b} (he : Bleach e) (f : b ⟶ c) : Bleach (e ≫ f) :=
  fun x h => by
    have h' : e.val x = 0 := he h
    rw [RingHom.mem_ker,comp_val,RingHom.comp_apply,h',map_zero]

structure Speck (r : a) : Prop where
  mem : r ∈ maximalIdeal a
  mul : ∀ x ∈ maximalIdeal a, r * x = 0

end Jar

namespace Palette

/-- Modulo the maximal ideal of the base, [p] is coordinate-wise
power up to an invertible change on the target. -/
def Bounce (u : Palette a X ι) (p : ℕ) : Prop :=
  Falling a p ∧
  ∃ (hp : p ≠ 0) (j k : Glyph a X X), ∀ ⦃b : Jar S⦄ (f : a ⟶ b), Bleach f →
    ∀ x, j.send f (p • x) = (u.wheel hp).send f x ∧ k.send f (j.send f x) = x

variable {u : Palette a X ι}

lemma Bounce.res (h : u.Bounce p) (f : a ⟶ b) : (u.res f).Bounce p :=
  let ⟨h,hp,j,k,e⟩ := h
  ⟨h.push f,hp,j.res f,k.res f,fun _ i t => e (f ≫ i) (t.left _)⟩

variable (u) (v : Palette a Y κ) {r : a} (hr : Speck r)
include hr v

lemma speck_kills (ha : Falling a p) (f : a ⟶ b)
    {y : Bulb Y b} (hy : Fleck (f.val r) y) : p • y = 0 :=
  v.kill_fleck f hy (by rw [← map_mul,hr.mul r hr.mem,map_zero]) p
    (by rw [← map_natCast f.val p, ← map_mul,hr.mul _ ha,map_zero])

variable [Finite ι]

include u in
lemma agree (f : a ⟶ b) {g : Glyph b X Y} (hg : g.Tiny (f.val r))
    (e : b ⟶ c) {x y : Bulb X c}
    (he : ∀ ⦃d : Jar S⦄ (k : c ⟶ d), Bleach ((f ≫ e) ≫ k) →
      relay X k x = relay X k y) :
    g.send e x = g.send e y :=
  (u.res f).insensitive (v.res f) hg e fun _ k hk =>
    he k (fun z hz => hk ((f ≫ e).val z) (show (f ≫ e).val r * _ = 0 from by
      rw [← map_mul,hr.mul z hz,map_zero]))

variable {u} (hu : u.Bounce p)
include hu

lemma vanish (f : a ⟶ b) {g : Glyph b X Y} (hg : g.Tiny (f.val r))
    (kill : ∀ ⦃d : Jar S⦄ (e : b ⟶ d) x, g.send e (p • x) = 0)
    (e : b ⟶ c) (x) : g.send e x = 0 := by
  obtain ⟨_,hp,j,k,h⟩ := hu
  let z : Glyph b X Y := ⟨fun _ _ => 0,fun _ _ _ => map_zero _⟩
  have t : g.comp (k.res f) = z := by
    apply (u.res f).precomp_wheel (v.res f) hp
    ext1 d i y
    change g.send i (k.send (f ≫ i) ((u.wheel hp).send (f ≫ i) y)) = 0
    refine Eq.trans ?_ (kill i y)
    apply u.agree v hr f hg
    intro m l hl
    rw [k.moves,Glyph.moves,map_nsmul,← (h _ hl _).1]
    exact (h _ hl _).2
  have t' : g.send e (k.send (f ≫ e) (j.send (f ≫ e) x)) = 0 :=
    congrArg (fun w => w.send e (j.send (f ≫ e) x)) t
  refine Eq.trans ?_ t'
  apply u.agree v hr f hg
  intro m l hl
  rw [k.moves,j.moves]
  exact (h _ hl _).2.symm

lemma factor_flat [Fact p.Prime] {g : Glyph a X Y} (hg : g.Tiny r) (hf : g.Flat) :
    ∃ w : Glyph a X Y, w.Tiny r ∧ ∀ ⦃d : Jar S⦄ (f : a ⟶ d) x, w.send f (p • x) = g.send f x := by
  obtain ⟨ha,hp,j,_,h⟩ := hu
  have t := u.tiny_rewind v p hg
  refine ⟨(u.rewind v p g).comp j,fun _ f e _ => t f e _, ?_⟩
  intro d f x
  have E := congrArg (fun w => w.send f x) (u.rewind_wheel v hp ha hf)
  refine Eq.trans ?_ E
  rw [Glyph.send_comp,Glyph.send_comp]
  apply u.agree v hr (𝟙 a) t
  intro m l hl
  rw [j.moves,map_nsmul,Glyph.moves]
  rw [Category.id_comp] at hl
  exact (h _ hl _).1

end Palette

namespace Glyph

def err (g : Glyph a X Y) (f : a ⟶ b) (x y) :=
  g.send f (x+y) - (g.send f x + g.send f y)

lemma err_symm (g : Glyph a X Y) (f : a ⟶ b) (x y) : g.err f x y = g.err f y x := by
  rw [err,err,add_comm x,add_comm (g.send ..)]

/-- Additivity error in the second input with first input fixed. -/
def defect (g : Glyph a X Y) (f : a ⟶ b) (x : Bulb X b) : Glyph b X Y where
  send i y := g.err (f ≫ i) (relay X i x) y
  moves := by
    intros
    simp only [err,map_sub,map_add,g.moves,relay_comp,Category.assoc]

lemma defect_value (g : Glyph a X Y) (f : a ⟶ b) (x y) :
    (g.defect f x).send (𝟙 b) y = g.err f x y := by simp [defect]

def drift (g : Glyph a X Y) (p : ℕ) : Glyph a X Y where
  send f x := g.send f (p • x) - p • g.send f x
  moves := by intros; rw [map_sub,moves,map_nsmul,map_nsmul,moves]

def Nearly (g : Glyph a X Y) (r : a) : Prop :=
  ∀ ⦃b : Jar S⦄ (f : a ⟶ b), f.val r = 0 →
    ∀ x y, g.send f (x+y) = g.send f x + g.send f y

variable {r : a} {g : Glyph a X Y}

lemma Nearly.defect (h : g.Nearly r) (f : a ⟶ b) (x) :
    (g.defect f x).Tiny (f.val r) :=
  fun _ _ z _ => sub_eq_zero.mpr (h _ z _ _)

lemma Nearly.drift (h : g.Nearly r) (p : ℕ) : (g.drift p).Tiny r :=
  fun _ f z _ => sub_eq_zero.mpr (map_nsmul (AddMonoidHom.mk' _ (h f z)) _ _)

lemma Nearly.sub (h : g.Nearly r) {w : Glyph a X Y} (hw : w.Tiny r) :
    (g.sub w).Nearly r := by
  intro b f z x y
  simp [h f z,hw f z]

lemma Centered.defect (h : g.Centered) (f : a ⟶ b) (x) :
    (g.defect f x).Centered := by
  intro d i
  simp [Glyph.defect,err,h (f ≫ i)]

def recenter (g : Glyph a X Y) : Glyph a X Y where
  send f x := g.send f x - g.send f 0
  moves := by intros; rw [map_sub,moves,moves,map_zero]

lemma centered_recenter (g : Glyph a X Y) : g.recenter.Centered :=
  fun _ _ => sub_self _

lemma drift_err (g : Glyph a X Y) (p : ℕ) (f : a ⟶ b) (x y) :
    (g.drift p).err f x y =
      g.err f (p • x) (p • y) - p • g.err f x y := by
  simp only [err,drift,smul_add,smul_sub]
  abel

end Glyph

namespace Palette

variable (v : Palette a Y κ) {r : a} (hr : Speck r)
  {u : Palette a X ι} (hu : u.Bounce p) {g : Glyph a X Y}

include hr v

lemma kill_err (ha : Falling a p) (h : g.Nearly r) (f : a ⟶ b) (x y) :
    p • g.err f x y = 0 := by
  rw [← g.defect_value]
  exact v.speck_kills hr ha f ((h.defect f x).fleck (𝟙 b) y)

lemma drift_flat (ha : Falling a p) (h : g.Nearly r) (hg : g.Centered) : (g.drift p).Flat := by
  apply Glyph.flat_of_bud
  intro b f x t
  have d : (g.drift p).send (f ≫ b.up) (bud X b t) = 0 :=
    sub_eq_zero.mpr (hg.bud_nsmul f p t)
  have e : (g.drift p).err (f ≫ b.up) (relay X b.up x) (bud X b t) = 0 := by
    rw [g.drift_err, v.kill_err hr ha h, sub_zero, ← map_nsmul]
    have H := (hg.defect f (p • x)).bud_nsmul (𝟙 b) p t
    rw [Category.id_comp] at H
    exact H.trans (v.kill_err hr ha h _ _ _)
  rwa [Glyph.err,d,add_zero,sub_eq_zero] at e

include hu
variable [Finite ι]

lemma adds_of_pp (h : g.Nearly r)
    (pp : ∀ ⦃b : Jar S⦄ (f : a ⟶ b) x y, g.err f (p • x) (p • y) = 0) :
    g.Adds := by
  have l : ∀ ⦃b : Jar S⦄ (f : a ⟶ b) x y, g.err f (p • x) y = 0 := by
    intro b f x y
    rw [← g.defect_value]
    refine vanish v hr hu f (h.defect f (p • x)) ?_ _ _
    intro c e z
    simp only [Glyph.defect,map_nsmul]
    exact pp _ _ _
  intro b f x y
  apply sub_eq_zero.mp
  change g.err f x y = 0
  rw [← g.defect_value]
  exact vanish v hr hu f (h.defect f x)
    (fun _ _ _ => (g.err_symm ..).trans (l _ _ _)) _ _

lemma cure [Fact p.Prime] (h : g.Nearly r) (hg : g.Centered) :
    ∃ w : Glyph a X Y, w.Tiny r ∧ (g.sub w).Adds := by
  obtain ⟨w,t,e⟩ := factor_flat v hr hu (h.drift p) (v.drift_flat hr hu.1 h hg)
  have d {b : Jar S} (f : a ⟶ b) (x) :
      (g.sub w).send f (p • x) = p • g.send f x := by
    rw [Glyph.send_sub,e]
    exact sub_sub_cancel _ _
  refine ⟨w,t,v.adds_of_pp hr hu (h.sub t) ?_⟩
  intro b f x y
  rw [Glyph.err,← smul_add,d,d,d,← smul_add,← smul_sub]
  exact v.kill_err hr hu.1 h f x y

lemma tiny_ext {h : Glyph a X Y} (hg : g.Adds) (hh : h.Adds)
    (t : (g.sub h).Tiny r) : g = h := by
  ext1 b f x
  exact sub_eq_zero.mp (vanish v hr hu (𝟙 a) t (fun _ e y =>
    ((hg.sub hh).nsmul e _ y).trans (v.speck_kills hr hu.1 e (t.fleck e y))) f x)

end Palette

/-- The map of additive Glyphs along a change of base is bijective. -/
structure Stiff (X Y : AGp S) (f : a ⟶ b) : Prop where
  lift {g : Glyph b X Y} : g.Adds → ∃ h : Glyph a X Y, h.Adds ∧ h.res f = g
  eq {g h : Glyph a X Y} : g.Adds → h.Adds → g.res f = h.res f → g = h

lemma Stiff.comp {e : a ⟶ b} {f : b ⟶ c} (he : Stiff X Y e) (hf : Stiff X Y f) :
    Stiff X Y (e ≫ f) where
  lift p := by
    obtain ⟨_,m,rfl⟩ := hf.lift p
    obtain ⟨k,t,rfl⟩ := he.lift m
    exact ⟨k,t,(k.res_res e f).symm⟩
  eq p q h := he.eq p q (hf.eq (p.res _) (q.res _) (by rwa [Glyph.res_res,Glyph.res_res]))

lemma Palette.stiff_speck [Finite ι] [Fact p.Prime]
    (v : Palette a Y κ) {u : Palette a X ι} (hu : u.Bounce p)
    {r : a} (hr : Speck r) (f : a ⟶ b) (sur : Function.Surjective f.val)
    (ker : RingHom.ker f.val = Ideal.span {r}) :
    Stiff X Y f := by
  have factor' {c : Jar S} (e : a ⟶ c) (z : e.val r = 0) : ∃ l, f ≫ l = e :=
    factor f sur e (by rw [ker, Ideal.span_singleton_le_iff_mem]; exact z)
  have z : f.val r = 0 :=
    show r ∈ RingHom.ker f.val by rw [ker,Ideal.mem_span_singleton]
  constructor
  · intro t ht
    obtain ⟨g,rfl⟩ := u.res_surj v f sur t
    have ce : g.recenter.res f = g.res f := by
      ext1 c i x
      exact sub_eq_self.mpr (ht.center i)
    have cn : g.recenter.Nearly r := by
      intro c e he
      obtain ⟨l,rfl⟩ := factor' e he
      rw [← Glyph.send_res,ce]
      exact ht l
    obtain ⟨w,t,h⟩ := v.cure hr hu cn g.centered_recenter
    refine ⟨_,h,Eq.trans ?_ ce⟩
    ext1 c i x
    rw [Glyph.send_res,Glyph.send_res,Glyph.send_sub, t _ _ x,sub_zero]
    rw [comp_val,RingHom.comp_apply,z,map_zero]
  · intro g h p q eq
    apply v.tiny_ext hr hu p q
    intro c e he x
    obtain ⟨l,rfl⟩ := factor' e he
    exact sub_eq_zero.mpr (congrArg (fun k => k.send l x) eq)

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
