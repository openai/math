module

public import OAI.NumberTheory.Langlands.GM.PaletteDetect
public import OAI.NumberTheory.Langlands.GM.Glide

/-!
# Twisted section and its monomials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}


structure Station (G : Subgroup Aˣ) where
  a : Aˣ
  θ : Whirl G
  steady : Steady a θ
  p : Rig G
  l : List (Key G)
  wheel : Wheel θ l

abbrev Scene (G : Subgroup Aˣ) := Tor G × Snow G

namespace Station
open LAG

variable (s : Station G)

def point (x : Scene G) := torPoint x.1 * (sled s.p s.l x.2 * s.a)

lemma band (hc : HasCut G) (x) : Band G s.a (s.point x) :=
  ((Band.refl s.steady.mem).left (sled_mem ..)).left (hc.tor_comp _)

def mono (w : Weight G) (x : Scene G) : ℂ := x.1 w * drift s.l w x.2

def cone : AddSubmonoid (Weight G) where
  carrier := {w | s.θ w = w ∧ Dominant w}
  zero_mem' := ⟨map_zero _, fun _ _ => by simp⟩
  add_mem' h k := ⟨by rw [map_add,h.1,k.1],fun i hi => by rw [map_add]; exact add_nonneg (h.2 i hi) (k.2 i hi)⟩

lemma mono_zero (x) : s.mono 0 x = 1 := by simp [mono,drift_zero]

lemma mono_add (hd : Diadem G) {w v} (hw : w ∈ s.cone) (hv : v ∈ s.cone) (x) :
    s.mono (w+v) x = s.mono w x * s.mono v x := by
  unfold mono
  rw [x.1.map_add_eq_mul,drift_add _ hd hw.2 hv.2,mul_mul_mul_comm]

variable {f : (Matrix ι ι ℂ)ˣ → ℂ} {p : Palette G f} {w : Weight G}

lemma inject (hd : Diadem G) (pl : Placed G) (hf : CyclicOn G f) (hr : Regular ℂ f)
    (h : ∀ x, f (s.point x) = 0) {g} (hg : Band G s.a g) : f g = 0 := by
  obtain ⟨l,hl,u,hu,e⟩ := sled_lu s.p s.l hd s.wheel.nodup
  exact detect hd pl s.steady hr hf hl hu (fun t => by rw [← e]; exact h (t,1)) hg

private lemma right_step (hc : HasCut G) (hf : CyclicOn G f)
    (hw : w ∈ p.s) (t : Tor G) (z) :
    p.paint w (sled s.p s.l z * torPoint t * s.a) =
      t (s.θ w) * p.paint w (sled s.p s.l z * s.a) := by
  rw [mul_assoc,s.steady.tor,← mul_assoc,
    p.right hc hf hw (G.mul_mem (idComp_le (sled_mem ..)) s.steady.mem)]
  rfl

private lemma invariant (hc : HasCut G) (hf : CyclicOn G f) (hw : w ∈ p.s)
    {z} (hne : p.paint w (sled s.p s.l z * s.a) ≠ 0) : s.θ w = w := by
  apply wt_ext_tor
  intro t
  obtain ⟨x,rfl⟩ := expTor_surjective t
  obtain ⟨y,hy,he⟩ := s.wheel.adjust x
  let b := expTor (x-y)
  have e (i) (hi : i ∈ s.l) : b i.val = 1 := by simp [b,expTor_apply,he i hi]
  have u := s.right_step hc hf hw b z
  rw [← (sled_comm s.p s.l b e z).eq,mul_assoc,
    p.left hc hw (G.mul_mem (idComp_le (sled_mem ..)) s.steady.mem)] at u
  have d := mul_right_cancel₀ hne u.symm
  simp only [b,expTor_apply,AddMonoidHom.sub_apply,hy,Complex.exp_sub] at d
  exact div_left_inj' (Complex.exp_ne_zero _) |>.mp d

lemma term (hd : Diadem G) (hf : CyclicOn G f) (hw : w ∈ p.s) :
    let F (z) := p.paint w (sled s.p s.l z * s.a)
    (F 1 ≠ 0 → w ∈ s.cone) ∧ ∀ z, F z = drift s.l w z * F 1 := by
  intro F
  by_cases hn : ∃ z, F z ≠ 0
  swap
  · push Not at hn
    simp [hn]
  obtain ⟨z₀,h₀⟩ := hn
  have e := s.invariant hd.cut hf hw h₀
  have c : Continuous F := (p.reg w).continuous.comp
    ((sled_cont _ _).mul continuous_const)
  have eq (z) (hz : ∀ i, z i ≠ 0) : F z = drift s.l w z * F 1 := by
    obtain ⟨t,r,hr,ht⟩ := glide s.p s.l hd s.wheel.nodup z hz
    have u := p.left hd.cut hw (G.mul_mem (idComp_le (sled_mem s.p s.l 1)) s.steady.mem) t
    rw [← mul_assoc,hr,s.right_step hd.cut hf hw, e, ht, mul_assoc] at u
    exact mul_left_cancel₀ (tor_ne _ _) u
  have ne : F 1 ≠ 0 := fun h => h₀ (snow_dense c (continuous_const (y := 0))
    (fun z hz => by rw [eq z hz,h,mul_zero]) z₀)
  have d := s.wheel.dom w e (drift_detect _ w c ne eq)
  exact ⟨fun _ => ⟨e,d⟩, snow_dense c ((drift_cont _ hd d).mul continuous_const) eq⟩

def coef (p : Palette G f) (w) := p.paint w (sled s.p s.l 1 * s.a)

lemma formula (hd : Diadem G) (hf : CyclicOn G f) (p : Palette G f) (x) :
    f (s.point x) = ∑ w ∈ p.s, s.coef p w * s.mono w x := by
  rw [point,p.sum _ _ (G.mul_mem (idComp_le (sled_mem ..)) s.steady.mem)]
  refine Finset.sum_congr rfl (fun w hw => ?_)
  have e := (s.term hd hf hw).2 x.2
  dsimp only at e
  rw [e]
  unfold mono coef
  ring

lemma coef_mem (hd : Diadem G) (hf : CyclicOn G f) (hw : w ∈ p.s)
    (hne : s.coef p w ≠ 0) : w ∈ s.cone := (s.term hd hf hw).1 hne

lemma coef_top (hd : Diadem G) (hf : CyclicOn G f) (hw : w ∈ p.s)
    (ht : p.Top s.a w) : s.coef p w = p.paint w s.a := by
  obtain ⟨l,hl,u,hu,e⟩ := sled_lu s.p s.l hd s.wheel.nodup
  rw [coef,e]
  exact ht.lu hd.cut hf hw s.steady hl hu
