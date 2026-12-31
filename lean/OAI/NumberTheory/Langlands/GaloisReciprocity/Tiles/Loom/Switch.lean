module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Shear
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Loom.Quadrature
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag

/-!
# Static temperature lines and the two-word shifts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Loom
open Logic.Langlands.Pulse Shear

section
variable {A : Alphabet} [AddCommGroup A]

lemma orbit_k (a b : A.prod A) : (k A).Orbit a b ↔ a.2 = b.2 := by
  rcases a with ⟨u,v⟩; rcases b with ⟨s,t⟩
  simp [Port.Orbit,k]
  constructor
  · intro e; exact congrArg Prod.snd e
  intro e; rw [e]; simp

lemma orbit_n (a b : A.prod A) :
    (n A).Orbit a b ↔ a.2 - a.1 = b.2 - b.1 := by
  rcases a with ⟨u,v⟩; rcases b with ⟨s,t⟩
  simp [Port.Orbit,n]
  constructor
  · intro e; have : t - (v-u) = s := congrArg Prod.fst e; rw [← this]; simp
  · intro e; rw [e]; simp

lemma orbit_z (a b : A.prod A) :
    (z A).Orbit a b ↔ a.2 - a.1 = b.2 - b.1 := by
  rcases a with ⟨u,v⟩; rcases b with ⟨s,t⟩
  simp [Port.Orbit,z,eq_sub_iff_add_eq]
  constructor
  · intro e; exact congrArg Prod.snd e
  · intro e; rw [e]

lemma orbit_kn (a b : A.prod A) : (kn A).pair.Orbit a b := by
  simp [Port.Orbit,Port.Apart.pair,k,n]

def pair (A : Alphabet) [AddCommGroup A] : Two A (A.prod A) :=
  ⟨x _,y _,k _,n _,z _⟩

variable {S : Static} (R : Screen S) {C : Climate S} {H : Alphabet}

/-- Full temperatures and one coarse reading `p`. -/
def lines (C : Climate S) (t : ℝ) (p : Port H A) : Axis R.toRack A :=
  ⟨R.play (C.thermal A t),R.play (C.thermal A (-t)),R.play (C.tag p t)⟩

private lemma switch (h : C.Valid) {t : ℝ} (ht : 0 ≤ t) (p : Port H A)
    (hp : ∀ u v a, p.get (u-a) = p.get (v-a) ↔ p.get u = p.get v) :
    C.tag (p.trans (k A)) t + C.tag (x A) t =
    C.tag (p.trans (y A)) t + C.tag (x A) t := by
  have k' : C.tag (p.trans (k A)) t = C.tag (p.trans (j A)) t :=
    h.tag_eq_hot ht fun _ _ => Iff.rfl
  have x' : C.tag (x A) t = C.tag (z A) t := h.tag_eq_hot ht fun _ _ => Iff.rfl
  rw [k']
  conv_lhs => rw [x']
  rw [← h.tag_joint ((jz A).pre_left p),
    ← h.tag_joint ((Port.apart A A).symm.pre_left p)]
  apply h.tag_eq_hot ht
  rintro ⟨a,u⟩ ⟨b,v⟩
  change ((p.get (u-a),a) : H × A) = (p.get (v-b),b) ↔ (_,a) = (_,b)
  by_cases e : a=b
  · simp [e,hp]
  · simp [e]

end

variable [Scope] [Clock] {S : ∀ [Tick], Static} (R : ∀ [Tick], Screen S)
  {A H : ∀ [Tick], Alphabet} [∀ [Tick], AddCommGroup A]
  {C : ∀ [Tick], Climate S} {t : ∀ [Tick], ℝ}

lemma switch_pair (p : ∀ [Tick], Port H A)
    (xy : Plaid R.toRack (x A) (y A)) (kn' : Plaid R.toRack (k A) (n A))
    (hc : Often C.Valid) (ht : Often (0 ≤ t))
    (hp : Often (∀ u v a, p.get (u-a) = p.get (v-a) ↔ p.get u = p.get v)) :
    Shifts (lines R C t p) (pair A) where
  xy := xy
  kn := kn'
  full := by
    apply hazy_of_eq; pulse [hc,ht] with h g
    simp only [lines,pair,← Screen.play_run]
    exact congrArg R.play (h.tag_eq_hot g fun _ _ => Iff.rfl)
  cold := by
    apply hazy_of_eq; pulse [hc,ht] with h g
    simp only [lines,pair,← Screen.play_run]
    exact congrArg R.play (h.tag_eq_cold (neg_nonpos.mpr g)
      (fun a b => by rw [x,Port.orbit_left,orbit_k]))
  cold' := by
    apply hazy_of_eq; pulse [hc,ht] with h g
    simp only [lines,pair,← Screen.play_run]
    exact congrArg R.play (h.tag_eq_cold (neg_nonpos.mpr g)
      (fun a b => by rw [orbit_z,orbit_n]))
  joint := by
    apply hazy_of_eq; pulse [hc,ht] with h g
    simp only [lines,pair,← Screen.play_run,← Screen.play_add]
    apply congrArg R.play
    change C.tag (x A) (-t) + C.tag (y A) (-t) = C.tag (k A) (-t) + C.tag (n A) (-t)
    rw [← h.tag_joint (Port.apart A A),← h.tag_joint (kn A)]
    exact h.tag_eq_cold (neg_nonpos.mpr g) (fun a b => iff_of_true rfl (orbit_kn a b))
  coarse := by
    apply hazy_of_eq; pulse [hc,ht,hp] with h g gp
    simp only [lines,pair,← Screen.play_run,← Screen.play_add,← Climate.tag_trans]
    exact congrArg R.play (switch h g p gp)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Loom
