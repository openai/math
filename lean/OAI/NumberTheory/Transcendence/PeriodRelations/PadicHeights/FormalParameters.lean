module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.PowerSeries

/-!
# Formal parameters

We give the basic change/evaluation rules for natural transformations
as formal series. Based on genuine universal points on our category.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

open Jar IsLocalRing

variable {S : Scheme.{0}} {a b c : Jar S} {X Y : AGp S}

/-- Natural centered formal parameters on an origin disc. -/
structure Palette (a : Jar S) (X : AGp S) (ι : Type) where
  showAt {b : Jar S} (f : a ⟶ b) : Bulb X b ≃ Pad ι b
  pour {b c : Jar S} (f : a ⟶ b) (l : b ⟶ c) (x) :
    showAt (f ≫ l) (relay X l x) = drip l (showAt f x)
  zero {b : Jar S} (f : a ⟶ b) : showAt f 0 = 0

namespace Palette

variable {ι κ : Type} (u : Palette a X ι) (v : Palette a Y κ)

attribute [simp] zero

lemma relay_symm (f : a ⟶ b) (l : b ⟶ c) (x) :
    relay X l ((u.showAt f).symm x) =
      (u.showAt (f ≫ l)).symm (drip l x) := by
  apply (u.showAt (f ≫ l)).injective; simp [pour]

def res (k : a ⟶ b) : Palette b X ι where
  showAt f := u.showAt (k ≫ f)
  pour f l x := by rw [← Category.assoc,u.pour]
  zero _ := u.zero _

variable [Finite ι]

def master : Bulb X (a.ps ι) := (u.showAt (a.start ι)).symm (a.seed ι)

lemma show_master : u.showAt (a.start ι) u.master = a.seed ι :=
  Equiv.apply_symm_apply ..

lemma cast_master (f : a ⟶ b) (x) :
    relay X (castSeed f (u.showAt f x)) u.master = x := by
  rw [master,relay_symm,start_cast,cast_seed,Equiv.symm_apply_apply]

lemma extend_master (k : a ⟶ b) :
    relay X (extendPS k ι) u.master = (u.res k).master := by
  rw [master,relay_symm,start_extend,extend_seed]; rfl

def series (g : Glyph a X Y) : Pad κ (a.ps ι) :=
  v.showAt (a.start ι) (g.send (a.start ι) u.master)

lemma cast_series (g : Glyph a X Y) (f : a ⟶ b) (x) :
    drip (castSeed f (u.showAt f x)) (u.series v g) = v.showAt f (g.send f x) := by
  rw [series,← v.pour, g.moves, cast_master, start_cast]

lemma eval (g : Glyph a X Y) (f : a ⟶ b) (x) (i) :
    (v.showAt f (g.send f x) i : b) =
      (castSeed f (u.showAt f x)).val (u.series v g i) := by
  rw [← u.cast_series]; rfl

def paint (z : Pad κ (a.ps ι)) : Glyph a X Y where
  send f x := (v.showAt f).symm (drip (castSeed f (u.showAt f x)) z)
  moves := by intros; rw [relay_symm,← drip_comp,cast_comp,u.pour]

@[simp] lemma series_paint (z : Pad κ (a.ps ι)) :
    u.series v (u.paint v z) = z := by simp [series,paint,show_master]

lemma series_injective : Function.Injective (u.series v) :=
  fun _ _ h => Glyph.ext (fun _ f x => (v.showAt f).injective
    (by rw [← u.cast_series, h,cast_series]))

lemma extend_series (g : Glyph a X Y) (k : a ⟶ b) :
    drip (extendPS k ι) (u.series v g) =
      (u.res k).series (v.res k) (g.res k) := by
  rw [series,← v.pour,g.moves,extend_master,start_extend]
  rfl

include u v in
lemma res_surj (k : a ⟶ b) (hk : Function.Surjective k.val) :
    Function.Surjective (fun g : Glyph a X Y => g.res k) := by
  intro g
  choose z hz using (fun i =>
    extendPS_surj (ι := ι) k hk ((u.res k).series (v.res k) g i))
  have hm i : z i ∈ maximalIdeal (a.ps ι) := by
    have h : (extendPS k ι).val (z i) ∈ maximalIdeal (b.ps ι) :=
      hz i ▸ ((u.res k).series (v.res k) g i).property
    exact fun e => h (e.map _)
  refine ⟨u.paint v (fun i => ⟨z i,hm i⟩),
    (u.res k).series_injective (v.res k) ?_⟩
  rw [← extend_series, series_paint]
  exact funext fun i => Subtype.ext (hz i)

open MvPowerSeries

lemma centered_iff (g : Glyph a X Y) :
    g.Centered ↔ ∀ i, constantCoeff (u.series v g i : a.ps ι) = 0 := by
  constructor
  · intro h i
    have := u.eval v g (𝟙 a) 0 i
    rwa [h,zero,zero,cast_zero_val,eq_comm] at this
  · intro h b f
    apply (v.showAt f).injective
    ext i
    rw [u.eval,zero,cast_zero_apply,h,map_zero,zero]; rfl

variable {p : ℕ} (hp : p ≠ 0)

omit [Finite ι] in
def wheel (u : Palette a X ι) (hp : p ≠ 0) : Glyph a X X where
  send f x := (u.showAt f).symm (flash hp (u.showAt f x))
  moves := by intros; rw [relay_symm,drip_flash,u.pour]

lemma swell_master :
    relay X (swell hp a ι) u.master = (u.wheel hp).send (a.start ι) u.master := by
  rw [master,relay_symm,start_swell,swell_seed]; simp [wheel]

lemma swell_series (g : Glyph a X Y) :
    drip (swell hp a ι) (u.series v g) =
      u.series v (g.comp (u.wheel hp)) := by
  rw [series,← v.pour,g.moves,swell_master,start_swell]; rfl

include v in
lemma precomp_wheel : Function.Injective (fun g : Glyph a X Y => g.comp (u.wheel hp)) := by
  intro g h e
  have eq : drip (swell hp a ι) (u.series v g) = drip (swell hp a ι) (u.series v h) := by
    rw [swell_series,swell_series]; exact congrArg _ e
  exact u.series_injective v (funext fun i =>
    Subtype.ext (swell_injective hp (congrArg Subtype.val (congrFun eq i))))

lemma flat_coeff (g : Glyph a X Y) (h : g.Flat) (i : κ) (m : ι →₀ ℕ) (j : ι) :
    (m j : a) * coeff m (u.series v g i : a.ps ι) = 0 := by
  apply ps_stationary_coeff
  intro f e d
  have H : drip f (u.series v g) = drip (a.ps ι).up (u.series v g) := by
    rw [series,← v.pour,← v.pour,g.moves,e,h,← relay_comp,d,relay_id]
  exact congrArg Subtype.val (congrFun H i)

def rewind (p : ℕ) (g : Glyph a X Y) : Glyph a X Y :=
  u.paint v (fun i => ⟨_,pare_mem p (u.series v g i).property⟩)

lemma series_rewind (g : Glyph a X Y) (p : ℕ) (i : κ) :
    (u.series v (u.rewind v p g) i : a.ps ι) = pare p (u.series v g i) := by
  rw [rewind,series_paint]

lemma center_rewind (p : ℕ) {g : Glyph a X Y} (h : g.Centered) :
    (u.rewind v p g).Centered := by
  rw [u.centered_iff v] at *
  intro i; rw [series_rewind,constantCoeff_pare,h]

lemma rewind_wheel [Fact p.Prime] (ha : Falling a p)
    {g : Glyph a X Y} (h : g.Flat) :
    (u.rewind v p g).comp (u.wheel hp) = g := by
  apply u.series_injective v
  rw [← swell_series]
  refine funext fun i => Subtype.ext ?_
  change (swell hp a ι).val _ = _
  rw [series_rewind,swell_pare hp ha _ (u.flat_coeff v _ h i)]

end Palette

/-- Tiny point: zero whenever a particular scalar vanishes. -/
def Fleck (r : a) (x : Bulb X a) : Prop :=
  ∀ ⦃b : Jar S⦄ (f : a ⟶ b), f.val r = 0 → relay X f x = 0

namespace Glyph

/-- Zero at every stage where r vanishes. -/
def Tiny (g : Glyph a X Y) (r : a) : Prop :=
  ∀ ⦃b : Jar S⦄ (f : a ⟶ b), f.val r = 0 → ∀ x, g.send f x = 0

lemma Tiny.fleck {g : Glyph a X Y} {r : a} (h : g.Tiny r)
    (f : a ⟶ b) (x) : Fleck (f.val r) (g.send f x) :=
  fun _ _ z => (g.moves ..).trans (h _ z _)

end Glyph

namespace Palette

variable {ι κ : Type} (u : Palette a X ι) (v : Palette a Y κ)

lemma fleck_dvd (f : a ⟶ b) {x : Bulb X b} {r : b} (h : Fleck r x) (i : ι) :
    r ∣ (u.showAt f x i : b) := by
  rw [← Ideal.mem_span_singleton]
  by_cases hr : Ideal.span {r} = ⊤
  · simp [hr]
  obtain ⟨_,k,_,e⟩ := exists_quotient b _ hr
  have z : k.val r = 0 :=
    show r ∈ RingHom.ker k.val from by rw [e,Ideal.mem_span_singleton]
  rw [← e]
  exact congrArg Subtype.val (congrFun
    ((u.pour f k _).symm.trans (by rw [h k z,u.zero])) i)

open DualNumber

def sprout (b : Jar S) (w : ι → b) : Pad ι b.dual :=
  fun i => ⟨(⟨0,w i⟩ : b.R[ε]), fun h => by
    have := (h.map b.down.val).ne_zero
    exact this rfl⟩

lemma sprout_down (w : ι → b) : drip b.down (sprout b w) = 0 :=
  funext fun _ => Subtype.ext rfl

lemma bud_sprout (f : a ⟶ b) (w : ι → b) :
    ∃ v, u.showAt (f ≫ b.up) (bud X b v) = sprout b w := by
  obtain ⟨x,h⟩ := (u.showAt (f ≫ b.up)).surjective (sprout b w)
  have d : relay X b.down x = 0 :=
    (u.showAt ((f ≫ b.up) ≫ b.down)).injective (by rw [pour,h,sprout_down,u.zero])
  obtain ⟨v,rfl⟩ := exists_bud d
  exact ⟨v,h⟩

include u in
lemma kill_fleck (f : a ⟶ b) {x : Bulb X b} {r : b} (h : Fleck r x)
    (hr : r*r = 0) (n : ℕ) (hn : r*n = 0) :
    n • x = 0 := by
  choose w hw using u.fleck_dvd f h
  obtain ⟨j,ej,jval⟩ := subs_eps _ hr
  obtain ⟨v,hv⟩ := u.bud_sprout f w
  have e : relay X j (bud X b v) = x := by
    apply (u.showAt ((f ≫ b.up) ≫ j)).injective
    rw [pour,hv,Category.assoc,ej,Category.comp_id]
    refine funext fun i => Subtype.ext ((jval _).trans ?_)
    exact (zero_add (w i * r)).trans ((mul_comm _ _).trans (hw i).symm)
  have je : b.scale n ≫ j = b.down :=
    Pour.ext (RingHom.ext fun z => (jval _).trans (by
      change z.fst + (n * z.snd) * r = z.fst
      rw [mul_comm _ r,← mul_assoc,hn,zero_mul,add_zero]))
  rw [← e,← map_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul b.R,
    ← scale_bud, ← relay_comp, je, down_bud]

open MvPowerSeries
variable [Finite ι] {g : Glyph a X Y} {r : a}

lemma tiny_iff :
    g.Tiny r ↔ ∀ i, C r ∣ (u.series v g i : a.ps ι) := by
  refine ⟨fun h => v.fleck_dvd _ (h.fleck _ u.master), fun h b f e x => ?_⟩
  apply (v.showAt f).injective
  ext i
  obtain ⟨z,hz⟩ := h i
  rw [u.eval,v.zero,hz,map_mul,cast_C,e,zero_mul]; rfl

lemma tiny_rewind (p : ℕ) (h : g.Tiny r) : (u.rewind v p g).Tiny r := by
  rw [u.tiny_iff v] at *
  intro i
  obtain ⟨z,hz⟩ := h i
  rw [series_rewind,hz,pare_mul]
  exact dvd_mul_right _ _

include u v in
lemma insensitive (h : g.Tiny r)
    (f : a ⟶ b) {x y : Bulb X b}
    (e : ∀ ⦃c : Jar S⦄ (k : b ⟶ c),
      (∀ z, f.val r * z = 0 → k.val z = 0) → relay X k x = relay X k y) :
    g.send f x = g.send f y := by
  by_cases n : f.val r = 0
  · rw [h f n,h f n]
  let I : Ideal b :=
    LinearMap.ker (LinearMap.mul b b (f.val r))
  have i : I ≠ ⊤ :=
    fun z => n ((mul_one _).symm.trans (show 1 ∈ I from z.symm ▸ Submodule.mem_top))
  obtain ⟨c,k,_,hk⟩ := exists_quotient _ _ i
  have eq := e k (fun z hz => show z ∈ RingHom.ker k.val from by rw [hk]; exact hz)
  have ce : castSeed f (u.showAt f x) ≫ k = castSeed f (u.showAt f y) ≫ k := by
    rw [cast_comp, cast_comp, ← u.pour, ← u.pour, eq]
  apply (v.showAt f).injective
  ext j
  obtain ⟨z,hz⟩ := (u.tiny_iff v).mp h j
  rw [u.eval,u.eval,hz,map_mul,map_mul,cast_C,cast_C,← sub_eq_zero,← mul_sub]
  change _ - _ ∈ I
  rw [← hk, RingHom.mem_ker,map_sub,sub_eq_zero]
  exact congrArg (fun m => Pour.val m z) ce

end Palette

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
