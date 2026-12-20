/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Split
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Arena Harp Harp.Pattern Harp.Arc ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable {A : NSA.Obj.{0}}
  {X Y : z.Z.Pt} {u : Line z.E}

open IPred
variable [topS.Small A]

def screen (X : z.Z.Pt) (u : Line z.E) (t : A ⟶ᵢ ℕˢ) :=
  z.rake X (iconst A u) t

@[legal] lemma legal_screen : Legal (z.screen (A:=A)) := by unfold screen; legal

lemma screen_empty (X u) (t : A ⟶ᵢ ℕˢ) : z.screen X u t emptyP = X :=
  z.rake_empty

variable {t : A ⟶ᵢ ℕˢ}

private lemma screen_plus (s i) :
    z.screen X u t (plus i s) = z.screen X u t s ⊔ z.spit X (frac u (t i)) := by
  rw [screen, z.rake_plus, show iconst A u i = u by standardize; rfl]

private lemma screen_le (s) :
    z.screen X u t s ≤ Y ↔ X ≤ Y ∧ ∀ i ∈ s, z.spit X (frac u (t i)) ≤ Y := by
  rw [screen,z.rake_le]; simp only [show ∀ i, iconst A u i = u by standardize; intro; rfl]

lemma screen_expand (mild : z.Gentle X)
    (h : Soft u) (safe : ∀ i, z.Safe u (t i)) (s) :
    Loss.Expand z.sounds X (z.screen X u t s) :=
  z.rake_expand mild (fun i => by
    rw [show iconst A u i = u by standardize; rfl]
    exact (safe i).inv h) s

/-- Adding a new shift to the screen absorbs its fraction action on
the entire current screen (by partial fractions). -/
lemma screen_progress (mild : z.Gentle X) (h : Soft u)
    (safe : ∀ i, z.Safe u (t i)) (inj : Function.Injective (fun i => t i))
    (s) {i} (hi : i ∉ s) :
    let W := z.screen X u t
    (W s).tr + z.noise u (W s) (W s) ≤ (W (plus i s)).tr := by
  dsimp only
  rw [← (safe i).cost h (mild.adjoin (z.screen_expand mild h safe s)),
    ← z.spit_windfall,add_sub_cancel]
  apply Pt.tr_mono
  let Y := z.screen X u t (plus i s)
  let f := z.sound (frac u (t i))
  have l (j) (hj : j ∈ plus i s) : z.spit X (frac u (t j)) ≤ Y :=
    ((z.screen_le _).mp le_rfl).2 j hj
  have fx : X ≤ f.symm Y := by
    rw [← f.le_iff, Arena.Obj.Iso.apply_symm]
    apply le_trans _ (l i (by simp)); rw [z.spit_vivid ((safe i).inv h)]
    exact le_sup_left
  have lift : z.screen X u t s ≤ f.symm Y := by
    rw [screen_le]; refine ⟨fx,fun j hj => ?_⟩
    rw [z.spit_vivid ((safe j).inv h)]; refine sup_le ?_ fx
    rw [← f.le_iff, Arena.Obj.Iso.apply_symm]
    exact (safe i).pair_sound (safe j) (fun e => hi (inj e ▸ hj)) h mild
      (l i (by simp)) (l j (by simp [hj]))
  rw [← f.le_iff, Arena.Obj.Iso.apply_symm] at lift
  rw [z.spit_vivid ((safe i).inv h)]
  exact sup_le lift (by rw [screen_plus]; exact le_sup_left)

/-- If each trial extends a reference hull by trace ≤d, the
whole screen fits for that reference trace plus d per trial. -/
lemma screen_cap (base : X ≤ Y) {d}
    (cap : ∀ i, (Y ⊔ z.spit X (frac u (t i))).tr ≤ Y.tr + d)
    (s) :
    (z.screen X u t s).tr ≤ Y.tr + topS.res (hcard A) * d := by
  refine (Pt.tr_mono ((z.rake_mono s).trans
    (le_sup_right (a:=Y) (b:=z.screen X u t fullP)))).trans ?_
  have q := ipred_le_sum (fun s => (Y ⊔ z.screen X u t s).tr)
    (fun _ => d) (fun s i _ => by
      let W := Y ⊔ z.screen X u t s
      let V := Y ⊔ z.spit X (frac u (t i))
      have e : Y ⊔ z.screen X u t (plus i s) = W ⊔ V := by
        rw [z.screen_plus]; unfold W V; ac_rfl
      rw [e]; change _ ≤ W.tr + d
      have c : V.tr ≤ _ := cap i
      have l : Y ≤ W ⊓ V := le_inf le_sup_left le_sup_left
      linarith only [c,Pt.tr_mono l,Pt.tr_inf_add_tr_sup W V])
  rwa [z.screen_empty,sup_eq_left.mpr base,Scale.sum_const] at q

lemma screen_test [Testable (IPred A)] (mild : z.Gentle X) (h : Soft u)
    (safe : ∀ i, z.Safe u (t i)) (inj : Function.Injective (fun i => t i))
    (base : X ≤ Y) {d}
    (cap : ∀ i, (Y ⊔ z.spit X (frac u (t i))).tr ≤ Y.tr + d) :
    ∃ W, Loss.Expand z.sounds X W ∧ W.tr ≤ Y.tr + topS.res (hcard A) * d ∧
      topS.res (hcard A) * z.noise u W W ≤ Y.tr - X.tr + topS.res (hcard A) * d := by
  let p := z.screen X u t
  have : Nonempty (IPred A) := ⟨emptyP⟩
  obtain ⟨b,hb⟩ := Legal.exists_min (f:=fun s => z.noise u (p s) (p s)) (by legal)
  have q := ipred_ge_sum (fun s => (p s).tr) (fun _ => z.noise u (p b) (p b))
    (fun s _ hi => (add_le_add le_rfl (hb s)).trans (z.screen_progress mild h safe inj s hi))
  rw [show p emptyP = X from z.screen_empty ..,Scale.sum_const] at q
  exact ⟨p b,z.screen_expand mild h safe b,z.screen_cap base cap b,
    by linarith only [q.trans (z.screen_cap base cap fullP)]⟩

end OAI.NumberTheory.RankCircuits.Archive
