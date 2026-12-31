module

public import OAI.NumberTheory.Langlands.GM.PaletteTop

/-!
# Top Fourier term detection; restriction injective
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


open LAG
local notation "H" => idComp ℂ G

namespace Palette
variable {f : (Matrix ι ι ℂ)ˣ → ℂ} {p : Palette G f} {w : Weight G}
  {g g' l u : (Matrix ι ι ℂ)ˣ}

lemma paint_shine_eq (hc : HasCut G) (hw : w ∈ p.s) (hg : g ∈ G) (hg' : g' ∈ G)
    (h : ∀ t : Tor G, p.shine w (torPoint t*g) = p.shine w (torPoint t*g')) :
    p.paint w g = p.paint w g' := by
  have he (t : Tor G) :
      ∑ v ∈ p.s, t v * (if high v = high w then p.paint v g - p.paint v g' else 0) = 0 := by
    conv_rhs => rw [← sub_eq_zero.mpr (h t), shine, shine, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [p.left hc hv hg, p.left hc hv hg']
    split <;> ring
  simpa [sub_eq_zero] using wt_coeff_zero_scalar _ _ he w hw

lemma Top.cell (hp : p.Top a w) (hc : HasCut G) (hf : CyclicOn G f) (hw : w ∈ p.s)
    (ha : Steady a θ) (hl : l ∈ DownWing G) (t : Tor G) (hu : u ∈ UpWing G) :
    p.paint w (l * torPoint t * u * a) = t w * p.paint w a := by
  have ba := Band.refl ha.mem
  have band := (ba.left (hc.wing_comp hu)).left (hc.tor_comp t)
  rw [mul_assoc, mul_assoc, ← p.left hc hw ha.mem]
  apply paint_shine_eq hc hw (band.left (hc.wing_comp hl)).mem (ba.left (hc.tor_comp t)).mem
  intro r
  have hu' : a⁻¹ * u * a ∈ UpWing G := by simpa using ha.inv.up_conj hu
  rw [← hp.up hc hf ((ba.left (hc.tor_comp t)).left (hc.tor_comp r)) hu',
    show torPoint r * (torPoint t * a) * (a⁻¹ * u * a) =
      torPoint r * (torPoint t * (u*a)) by group,
    ← hp.down hc hf (band.left (hc.tor_comp r)) ((hc.tor_steady r).down_conj hl)]
  congr 1
  group

lemma Top.zero (hp : p.Top a w) (hd : Diadem G) (pl : Placed G) (hf : CyclicOn G f)
    (hw : w ∈ p.s) (ha : Steady a θ) (h : p.paint w a = 0) (hg : Band G a g) :
    p.paint w g = 0 := by
  have he : Set.EqOn (fun x => p.paint w (x*a)) (fun _ => 0) (Cell G) := by
    rintro _ ⟨l,hl,t,u,hu,rfl⟩
    exact (hp.cell hd.cut hf hw ha hl t hu).trans (by rw [h,mul_zero])
  have e : p.paint w (g*a⁻¹*a) = 0 :=
    ((p.reg w).comp (regular_id.mul regular_const)).eqOn_zClosure regular_const he
      (hd.cell_dense pl hg.diff)
  simpa using e

lemma Top.lu (hp : p.Top a w) (hc : HasCut G) (hf : CyclicOn G f)
    (hw : w ∈ p.s) (ha : Steady a θ)
    (hl : l ∈ DownWing G) (hu : u ∈ UpWing G) :
    p.paint w (l*u*a) = p.paint w a := by
  simpa using hp.cell hc hf hw ha hl 1 hu

end Palette

lemma detect (hd : Diadem G) (pl : Placed G) (ha : Steady a θ)
    {f : Aˣ → ℂ} (hr : Regular ℂ f) (hf : CyclicOn G f)
    {l u} (hl : l ∈ DownWing G) (hu : u ∈ UpWing G)
    (h : ∀ t : Tor G, f (torPoint t * (l*u*a)) = 0)
    {x} (hx : Band G a x) : f x = 0 := by
  classical
  obtain ⟨p⟩ := exists_palette G hr
  suffices hz : ∀ w ∈ p.s, ∀ g, Band G a g → p.paint w g = 0 by
    have he := p.sum 1 x hx.mem
    rw [map_one,one_mul] at he
    exact he.trans (Finset.sum_eq_zero fun w hw => by rw [hz w hw x hx,mul_zero])
  have lu : l*u*a ∈ G :=
    G.mul_mem (G.mul_mem (idComp_le (hd.cut.wing_comp hl))
      (idComp_le (hd.cut.wing_comp hu))) ha.mem
  have hlu := wt_coeff_zero_scalar p.s (fun w => p.paint w (l*u*a))
    (fun t => (p.sum t _ lu).symm.trans (h t))
  by_contra! hn
  let S := p.s.filter fun w => ∃ g, Band G a g ∧ p.paint w g ≠ 0
  obtain ⟨w,hw,hm⟩ := S.exists_max_image high
    (by obtain ⟨w,hw,hg⟩ := hn; exact ⟨w, Finset.mem_filter.mpr ⟨hw,hg⟩⟩)
  obtain ⟨hw,g,hg,ne⟩ := Finset.mem_filter.mp hw
  have hp : p.Top a w := by
    intro y hy v hv hh
    by_contra e
    exact hh.not_ge (hm v (Finset.mem_filter.mpr ⟨hv,y,hy,e⟩))
  exact ne (hp.zero hd pl hf hw ha
    ((hp.lu hd.cut hf hw ha hl hu).symm.trans (hlu w hw)) hg)
