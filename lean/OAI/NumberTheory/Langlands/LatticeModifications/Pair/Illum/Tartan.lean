module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.RectSolver
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
import OAI.NumberTheory.Langlands.CatClimb
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Plains
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Detect
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Latch
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Scout
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Screen
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Traverse
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Curl
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.EchoDuel
import OAI.NumberTheory.Langlands.PayProof
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Scud
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Umpire
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GalleryWash
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib.RibTape

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

set_option backward.isDefEq.lazyProjDelta false
set_option autoImplicit false

open Emission Supply PIT Cuisine DG
open scoped Ac
open Tide Stereo Hold Ridge
open Cache.Freight (joint dyn)

variable {I : Type} {Z : Type} {n : ℕ}

/-! Test the joint kernel via intersection of pullbacks along
outgoing arrows of a Flight. Critical that these arrows are produced
by whiskering in just one slot.

Step 1 (Rib): reformulate the intersection ("screen") on
`(b ⊗ a) ⊗ x` in terms of `b ⊗ (a ⊗ x)` or `(a ⊗ x) ⊗ b`, as desired. -/

section Rib

variable {M : Machine I}

def dance (d : Bool) (b a x : Batch M.N) :
    Rib ((b.mul a).mul x) (joint d b (a.mul x)) :=
  match d with
  | false => Rib.assoc _ _ _
  | true => (Rib.assoc _ _ _).trans (Rib.braid _ _)

set_option backward.isDefEq.respectTransparency.types false in
lemma dance_exit (v : Viewer M) (φ : Flight M n)
    (d : Bool) (b a : Batch M.N) (i : Exit n) :
    (dance d b a _).band.seq (dyn d b (egress v φ a i)) =
      (egress v φ (b.mul a) i).seq (dance d b a _).band := by
  let t := (φ.path i.2.le).tape v.mask
  change Tape.seq _ (dyn d b (t.wl a)) = (t.wl (b.mul a)).seq _
  cases d
  · exact Rib.band_assoc_right _ _ _
  · simp only [dance, dyn, Rib.band_trans, Tape.assoc]
    erw [Rib.band_braid_right, ← Tape.assoc, Rib.band_assoc_right, Tape.assoc]
    rfl

lemma band_withdraws (U : UFrame I) {a b : Batch M.N} (r : Rib a b) :
    Withdraws U r.band :=
  ⟨r.rewind, by simp [Tape.Same.refl], by simp [Tape.Same.refl]⟩

variable [Serre.Available.{0}] {s : PIT.Station I} {p : Lamps M}
    {r : Recipe s.U p Z} {wide : Qty → Prop} {vol : Qty → ℝ}

lemma screen_band {A : Type} [Finite A] {a a' : Batch M.N} {b b' : A → Batch M.N}
    (send : Sends s wide r) (worth : Worthy s p vol)
    {x y} (lo : wide x) (hi : wide y)
    {u v m}
    (ha : Swell M s x a u m 1)
    (hb : ∀ i, Swell M s y (b i) v m 1)
    (ha' : Swell M s x a' u m 1)
    (hb' : ∀ i, Swell M s y (b' i) v m 1)
    {g : ∀ i, Tape M a (b i)} {g' : ∀ i, Tape M a' (b' i)}
    (ρ : Rib a a') (π : ∀ i, Rib (b i) (b' i))
    (sq : ∀ i, ρ.band.seq (g' i) = (g i).seq (π i).band) (z : Z)
    (eq : r.k x a z = screen (fun i => mealMap _ _ (g i)) (fun i => r.k y (b i) z)) :
    r.k x a' z = screen (fun i => mealMap _ _ (g' i)) (fun i => r.k y (b' i) z) := by
  rw [← send.withdraws worth lo ha ha' (band_withdraws _ ρ), eq]
  have H := (band_withdraws _ ρ).iso (worth.fits ha) (worth.fits ha')
  have K := fun i => (band_withdraws _ (π i)).iso (worth.fits (hb i)) (worth.fits (hb' i))
  refine push_screen (h:=H.iso) (fun i => (K i).iso) ?_ ?_
  · intro i
    change mealMap _ _ ρ.band ≫ₐ _ = _ ≫ₐ mealMap _ _ (π i).band
    rw [← meal_seq (worth.fits ha'), sq, meal_seq (worth.fits (hb i))]
  · exact fun i => send.withdraws worth hi (hb i) (hb' i) (band_withdraws _ _) _

end Rib

/-! Step 2: Now pick a fresh Flight (unary direction width w) satisfying
the screen condition on joint frames by the recipe's Ridge Rule.
Reformulate on pairs with whiskered test arrows. -/

variable {f : Starlight} {U : UFrame I} {m : f.records I}
    {p : (f.years I).Buttons} {s : ℕ → ℕ}
    {F G : Face}
    [Serre.Available.{0}] [GeneralizedBooleanAlgebra Z]
    {r : Recipe U (f.lamp m) Z} {wide : Qty → Prop}

open scoped Wage

lemma ray_rule (pg : Primed U p s G m)
    (li : Live (m.station U G) r wide)
    (la : r.Lasts (m.station U G) ((f.years I).viewer m) wide (bareSky (f.years I) U F m)) :
    Rule (m.station U G) ((f.years I).viewer m) wide wide (Ridge.ray (f.years I) U F m) r := by
  -- As in ../../Cuisine/Ridge/Harbor floats.
  obtain ⟨fee,good,_⟩ := li
  have : U.CI := pg.ci
  apply renewed
  · intro _ _ _ _ _ h v z
    have rev := good.earns h v
    exact ⟨_, rev, Recipe.total_assembly (U.ranked_climb _) rev z⟩
  · intro _ _ _ _ t _ _ _ _ _ h v fit
    exact la _ _ _ _ _ t _ 0 ⟨h,rfl⟩ _ _ ⟨⟨_,v⟩,fit.1,fit.2⟩

/-- A finite family of next-box tests in one moving slot casts the
joint-screen condition of our recipe. The source slate may change (at
the very same width). -/
lemma cast_net
    (pf : Primed U p s F m) (pg : Primed U p s G m) (sub : F ⊆ G)
    (li : Live (m.station U G) r wide)
    (la : r.Lasts (m.station U G) ((f.years I).viewer m) wide (bareSky (f.years I) U F m))
    (d : Bool)
    {x y w} (sun : F.Sunray w) (lo : wide (x+y)) (hi : wide ((x+w)+y))
    {a b : Slate f U m} (sight : a.Clicks F x)
    (v : I → Qty)
    (pair : ∀ e {x' a' u}, Wave (f.years I) U m F a' x' u 1 →
      Wave (f.years I) U m G (joint e b.box a') (x'+y) (u+v) 1)
    (z : Z) :
    ∃ (n : ℕ) (a₀ : Slate f U m) (a₁ : Exit n → Slate f U m)
      (g : ∀ i, Tape (f.press m) a₀.box (a₁ i).box),
      a₀.Clicks F x ∧ (∀ i, (a₁ i).Clicks F (x+w)) ∧
      r.k (x+y) (joint d b.box a₀.box) z =
        screen (fun i => mealMap _ _ (dyn d b.box (g i)))
          (fun i => r.k ((x+w)+y) (joint d b.box (a₁ i).box) z) := by
  obtain ⟨u,ha⟩ := sight
  have hb := pair false ha

  let A := fun i => a.box.use i ∪ (joint false b.box a.box).use i
  have : ∃ n, ∃ φ : Flight (f.press m) n,
      Ridge.ray (f.years I) U F m w φ ∧ Soon (m.station U F) φ ∧
      apartFrom (m.station U F) A φ.all := by
    obtain ⟨_,_,_,_,_,⟨ticket,_⟩,early,free⟩ :=
      scout_seeds F pf sun (fun _ => And.intro) ManyRoles.univ
        (Buffered.union (spare ha) (spare (s:=m.station U G) hb))
    exact ⟨_,_,ticket,early.before,free.apart⟩
  obtain ⟨n,φ,ticket,soon,dj⟩ := this
  have vf := ticket.2.1
  have vg : φ.Valid (m.station U G) w := vf.enlarge ⟨rfl,rfl,sub⟩
  have sooner : Soon (m.station U G) φ := soon
  have fa := soon.fits pf.ne ha one_ne_zero
    (dj.mono fun _ h => h.mono_left Finset.subset_union_left)
  have fb := sooner.fits pg.ne hb one_ne_zero
    (dj.mono fun _ h => h.mono_left Finset.subset_union_right)

  have h₀ := swell_bottom vf ha fa
  have h₁ := swell_exit vf ha fa
  let a₀ := Slate.onSwarm pf (h₀.swarm le_rfl)
  let a₁ := fun i => Slate.onSwarm pf ((h₁ i).swarm le_rfl)
  let vis := (f.years I).viewer m
  refine ⟨n,a₀,a₁,egress vis φ a.box,⟨_,h₀⟩,fun i => ⟨_,h₁ i⟩,?_⟩
  rw [add_right_comm x w y] at hi ⊢
  have net := ray_rule pg li la lo hb vg ticket hi fb z
  obtain ⟨_,good,_⟩ := li
  refine screen_band good.sends pg.geo.worth lo hi
    (swell_bottom vg hb fb) (swell_exit vg hb fb)
    (pair d h₀) ?_
    (dance d _ _ _) (fun _ => dance d _ _ _) (dance_exit vis φ d b.box a.box) z net
  intro i
  have eq : (fun i => (u+v) i + w) = (fun i => u i + w) + v := by
    funext i; exact add_right_comm _ _ _
  rw [eq, add_right_comm x y w]
  exact pair d (h₁ i)

/-! Step 3: Obtain credit on any smaller frame from credit on one
larger frame, on any domain of admissible widths. Fuse and twist to apply
the Umpire (one-slot screen reflection) and Scud (change of frames). -/

omit [Serre.Available] in
lemma via_screen {C : Ac.{0}} [Abel C] {A : Type} [Finite A]
    {X X' : C} {Y Y' : A → C}
    {g : (i : A) → Mor X (Y i)} {g' : (i : A) → Mor X' (Y' i)}
    {p : Sb X} {q : ∀ i, Sb (Y i)} {p' : Sb X'} {q' : ∀ i, Sb (Y' i)}
    {u : Mor X X'} {v : (i : A) → Mor (Y i) (Y' i)}
    (net : p' = screen g' q')
    (lo : p = u.pull p') (hi : ∀ i, q i = (v i).pull (q' i))
    (sq : ∀ i, g i ≫ₐ v i = u ≫ₐ g' i) :
    p = screen g q := by
  rw [lo, net, pull_screen]
  unfold screen
  simp_rw [hi, ← sq, Mor.seq_pull]

/-- Credit at one width and mask, for all unit waves. -/
def Solvent (t : Twin) (r : Recipe U (f.lamp m) Z) (x y : Qty) (z : Z) :=
  ∀ ⦃a b : Slate f U m⦄, a.Clicks t.fx x → b.Clicks t.fy y →
    ∀ p, (f.see U).sub p = (a.fuse b).pull (r.k (x+y) _ z) → stepBank U _ p 0

section
variable {t : Twin} {σ : Strait t} {x y w : Qty} {z : Z} {a b : Slate f U m}
    (e : Echo U f.W) (it : f.W.Inert) (re : Ready U p s t m) (ac : Tide.Active σ m r)

include re in
omit [Serre.Available] in
lemma poses (ha : a.Clicks t.fx x) (hb : b.Clicks t.fy y) :
    a.Poses b :=
  (Slate.splits re ha.floats hb.floats).poses

include e it re ac
lemma see_frame (lo : σ.Wide (x+y))
    (ha : a.Clicks t.fx x) (hb : b.Clicks t.fy y) (z : Z) :
    (f.see U).sub (a.frame b r (x+y) z) = (a.fuse b).pull (r.k (x+y) _ z) := by
  obtain ⟨_,g,_⟩ := ac.live
  exact Soak.crop (soaks e it g) (poses re ha hb) lo
    (joint_click re ha.choose_spec hb.choose_spec) z

variable [Coast]

lemma solvent (lo : σ.Wide (x+y))
    (ha : a.Clicks t.fx x) (hb : b.Clicks t.fy y)
    (k : stepBank U _ (a.frame b r (x+y) z) 0) :
    Solvent t r x y z := by
  intro a' b' ha' hb' v eq
  obtain ⟨c⟩ := scud re.l ha ha'
  obtain ⟨d⟩ := scud re.r hb hb'
  have h := c.swivel d e re ac.switching lo z
  unfold Slate.pairInk at h
  rw [← see_frame e it re ac lo ha hb, ←eq] at h
  exact h.credit (echoLatch e it) (echoDuel e) k

lemma lower_left
    (sun : t.fx.Sunray w) (lo : σ.Wide (x+y)) (hi : σ.Wide ((x+w)+y))
    (paid : Solvent t r (x+w) y z) :
    Solvent t r x y z := by
  intro a b ha hb
  have merge : ∀ d {x' a' u}, Wave (f.years I) U m t.fx a' x' u 1 →
      Wave (f.years I) U m t.face (joint d b.box a') (x'+y) (u+hb.choose) 1 := by
    intro d _ _ _ w
    have h := re.estate.merge (!d) w hb.choose_spec
    rw [one_mul] at h
    cases d <;> exact h
  obtain ⟨n,c,d,g,hc,hd,net⟩ := cast_net re.l re.xy Finset.subset_union_left ac.live
    ac.kept.left true sun lo hi (b:=b) ha _ (@merge) z
  refine solvent e it re ac lo hc hb ?_ ha hb
  have high := fun i => see_frame e it re ac hi (hd i) hb z
  refine (echoUmpire e).left (fun i => c.voice (d i) (g i))
    _ (fun i => paid (hd i) hb _ (high i)) ?_
  exact via_screen net (see_frame e it re ac lo hc hb z) high fun i =>
    Slate.fuse_wr e (g i) (poses re hc hb) (poses re (hd i) hb)

lemma lower_right
    (sun : t.fy.Sunray w) (lo : σ.Wide (x+y)) (hi : σ.Wide (x+(y+w)))
    (paid : Solvent t r x (y+w) z) :
    Solvent t r x y z := by
  intro a b ha hb
  have merge : ∀ d {y' b' v}, Wave (f.years I) U m t.fy b' y' v 1 →
      Wave (f.years I) U m t.face (joint d a.box b') (y'+x) (v+ha.choose) 1 := by
    intro d _ _ _ w
    rw [add_comm _ x, add_comm _ ha.choose]
    simpa only [one_mul] using re.estate.merge d ha.choose_spec w
  obtain ⟨n,c,d,g,hc,hd,net⟩ := cast_net re.r re.xy Finset.subset_union_right ac.live
    ac.kept.right false sun (add_comm x y ▸ lo) (add_comm x _ ▸ hi) (b:=a) hb _ (@merge) z
  rw [add_comm y x, add_comm (y+w) x] at net
  refine solvent e it re ac lo ha hc ?_ ha hb
  have high := fun i => see_frame e it re ac hi ha (hd i) z
  refine (echoUmpire e).right (fun i => c.voice (d i) (g i))
    _ (fun i => paid ha (hd i) _ (high i)) ?_
  exact via_screen net (see_frame e it re ac lo ha hc z) high fun i =>
    Slate.fuse_wl e (g i) (poses re ha hc) (poses re ha (hd i))

lemma lower {X Y : Qty}
    (hx : t.fx.supports x) (hy : t.fy.supports y)
    (hX : t.fx.supports X) (hY : t.fy.supports Y)
    (lo : σ.Wide (x+y))
    (h : x+y ≤ X+Y)
    (over : σ.Wide (X+Y) → Solvent t r X Y z) :
    Solvent t r x y z := by
  have both (c : Col) : x c ≤ X c ∧ y c ≤ Y c := by
    have hc : x c + y c ≤ X c + Y c := h c
    by_cases l : c ∈ t.fx
    · have n : c ∉ t.fy := by
        intro hc'
        have a : c.1 ∈ t.fx.slots := Finset.mem_image_of_mem _ l
        have b : c.1 ∈ t.fy.slots := Finset.mem_image_of_mem _ hc'
        rw [re.good.left, Finset.mem_singleton] at a
        rw [re.good.right, Finset.mem_singleton] at b
        exact re.good.ne (a.symm.trans b)
      rw [hy c n, hY c n] at hc ⊢
      exact ⟨le_of_add_le_add_right hc, le_rfl⟩
    · rw [hx c l, hX c l] at hc ⊢
      exact ⟨le_rfl, le_of_add_le_add_left hc⟩
  have nx : 0 ≤ X-x := sub_nonneg.mpr fun c => (both c).1
  have ny : 0 ≤ Y-y := sub_nonneg.mpr fun c => (both c).2
  have sx := hX.sub hx
  have sy := hY.sub hy
  have mid := lo.add (sx.mono Finset.subset_union_left) nx
  rw [add_right_comm, add_sub_cancel] at mid
  have hi := mid.add (sy.mono Finset.subset_union_right) ny
  rw [add_assoc, add_sub_cancel] at hi
  have top : Solvent t r X Y z := over hi
  have here : Solvent t r X y z := by
    by_cases n : Y-y = 0
    · rwa [← sub_eq_zero.mp n]
    refine lower_right e it re ac ⟨sy, ny, n⟩ mid ?_ ?_ <;> rwa [add_sub_cancel]
  by_cases n : X-x = 0
  · rwa [← sub_eq_zero.mp n]
  refine lower_left e it re ac ⟨sx, nx, n⟩ lo ?_ ?_ <;> rwa [add_sub_cancel]
end

omit [Serre.Available] in
public theorem tartan [∀ [Serre.Available.{0}], Coast] : RectSolver where
  lower e it re _ ac x y lo X Y h z k := by
    refine lower e it re ac x.wave.white.supports y.wave.white.supports
      X.wave.white.supports Y.wave.white.supports lo h (z:=z) ?_ x.clicks y.clicks
    intro hi
    refine solvent e it re ac hi X.clicks Y.clicks ?_
    exact k _ (see_frame e it re ac hi X.clicks Y.clicks z)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
