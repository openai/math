module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.BlendRules
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Grain

/-!
# Blending windows and grains
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

structure WinRack (M : Type) (C : Ac) [Abel C] [Measured C] where
  w : M → Win C
  bounded (a b : ℝ) : ∃ d, ∀ i, len C (w i a b) ≤ d

variable {M : Type} {C T : Ac} [Abel C] [Measured C] [Abel T] [Measured T]

abbrev WinRack.seg (X : WinRack M C) (a b : ℝ) : Rack M C :=
  ⟨fun i => X.w i a b, X.bounded a b⟩

namespace Blend

variable [AddGroup M] (B : Blend M C T)

section Morphisms
variable (R S S' U : Rack M C) {p : M → M}

theorem aid_of (f : R.Arrows R (fun i => i)) (h : ∀ i, f i = aid _) :
    B.image R R (fun i => i) f = aid _ :=
  (B.image_eq _ _ h).trans (B.image_aid R)

theorem seq_vertical (f g k) (h : ∀ i, f i ≫ₐ g i = k i) :
    B.image R S (fun i => i) f ≫ₐ B.image S U (fun i => i) g =
      B.image R U (fun i => i) k :=
  (B.seq _ _ _ .identity .identity _ _).trans (B.image_eq _ _ h)

theorem square (hp : Offset p) (f g f' g')
    (h : ∀ i, f i ≫ₐ g i = f' i ≫ₐ g' (p i)) :
    B.image R S (fun i => i) f ≫ₐ B.image S U p g =
      B.image R S' p f' ≫ₐ B.image S' U (fun i => i) g' := by
  rw [B.seq _ _ _ .identity hp, B.seq _ _ _ hp .identity]
  exact B.image_eq _ _ h

theorem sup_sub {ι : Type} [Fintype ι] (s : ι → R.Subs) :
    (Finset.univ.sup fun j => B.sub R (s j)) =
      B.sub R (fun i => Finset.univ.sup fun j => s j i) :=
  (map_finset_sup (B.sub R) _ s).symm.trans (B.sub_eq _ fun i => Finset.sup_apply _ s i)

end Morphisms

variable (X X' : WinRack M C)

@[implicit_reducible]
def win : Win T :=
  Win.mk (fun a b => B.obj (X.seg a b))
    (fun a b c d => B.image _ _ (fun i => i) fun i => (X.w i).ch a b c d)
    (fun _ _ => B.aid_of _ _ fun i => (X.w i).ch_self _ _)
    (fun h k h' k' => B.seq_vertical _ _ _ _ _ _ fun i => (X.w i).ch_trans h k h' k')

theorem win_law {r} (h : ∀ i, Win.Law (X.w i) r) : Win.Law (B.win X) r where
  zero hab := len_faithful _ _ (B.len_const _ fun i =>
    (len_faithful C).eq_zero.mpr ((h i).zero hab))
  cut hab hbc := B.short _ _ _ _ _ fun i => (h i).cut hab hbc
  len hab := B.len_const _ fun i => (h i).len hab

def winImage {p} (hp : Offset p)
    (f : ∀ i, Mor (X.w i) (X'.w (p i))) : Mor (B.win X) (B.win X') :=
  Win.mkMor
    (fun a b => B.image (X.seg a b) (X'.seg a b) p (fun i => (f i).seg a b))
    (fun h k => B.square _ _ _ _ hp _ _ _ _ fun i => (f i).seg_nat h k)

variable {A Y : Type} (g : ∀ i, Grain Y (X.w i)) (g' : ∀ i, Grain Y (X'.w i))
  {s : Site A Y}

def grain : Grain Y (B.win X) :=
  fun w J a b => B.sub (X.seg a b) fun i => g i w J a b

theorem grain_law {H} (h : ∀ i, (g i).Law s H) : (B.grain X g).Law s H where
  mono hw hwu hJK hK a b := B.sub_le _ fun i => (h i).mono hw hwu hJK hK a b
  cap hw hJ _ _ hab := B.cap _ fun i => (h i).cap hw hJ hab
  isSub hw hJ _ _ _ _ hac hbd :=
    B.push_le _ _ .identity _ _ _ fun i => (h i).isSub hw hJ hac hbd
  upper hw hJ _ _ _ hab hbc :=
    B.push _ _ .identity _ _ _ fun i => (h i).upper hw hJ hab hbc
  cover hw hK J hJ a b := by
    unfold grain
    rw [sup_sub]
    exact B.sub_eq _ fun i => (h i).cover hw hK J hJ a b
  sheet hw J hJ hs _ _ hab := by
    unfold grain
    rw [sup_sub]
    exact B.sb_const _ fun i => (h i).sheet hw J hJ hs hab
  forward hl hlj hJ hK hp _ _ hc := B.sub_le _ fun i => (h i).forward hl hlj hJ hK hp hc
  reverse hh hj hl hJ hK hp _ _ _ hc hd := by
    unfold grain
    dsimp only [win]
    rw [← map_sup]
    exact B.push_le _ _ .identity _ _ _ fun i => (h i).reverse hh hj hl hJ hK hp hc hd

theorem grain_step {p} (hp : Offset p) {x f}
    (h : ∀ i, (g i).Step (g' (p i)) s x (f i)) :
    (B.grain X g).Step (B.grain X' g') s x (B.winImage X X' hp f) where
  push hw hJ a b := B.push_le _ _ hp _ _ _ fun i => (h i).push hw hJ a b
  onto hz _ _ hw hJ a b := B.push _ _ hp _ _ _ fun i => (h i).onto hz hw hJ a b
  reset haddr hx _ hw c a b hab := by
    have K : ((B.winImage X X' hp f).seg a b).ker =
        B.sub (X.seg a b) (fun i => ((f i).seg a b).ker) :=
      B.ker _ _ hp _
    rw [K]
    exact ⟨fun e => B.sub_le _ fun i => ((h i).reset haddr hx hw c hab).1 e,
      fun e => B.sub_le _ fun i => ((h i).reset haddr hx hw c hab).2 e⟩

end Blend
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
