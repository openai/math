module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Mobile

/-!
# Generating cuts in ambient spaces

Operations closed on `Generated` cuts; initial construction from routes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

open scoped Ac
open bip

variable {L I G : Type} [Lattice L] [BoundedOrder L] [Ranked L] [Fintype I]
variable {D : Ac.{0}} [Abel D] [Measured D]
variable {X Y Z : D}
variable {A : Action L G X} {B : Action L G Y} {C : Action L G Z}

namespace Action

def plus (A : Action L G X) (B : Action L G Y) : Action L G (bip X Y) where
  amp := {
    toFun := fun x => (A.amp x).prod (B.amp x)
    scale := A.amp.scale + B.amp.scale
    scale_nonneg := add_nonneg A.amp.scale_nonneg B.amp.scale_nonneg
    rk_apply' := fun x => by
      rw [add_mul, ← RankHom.rk_apply, ← RankHom.rk_apply]
      exact (len D).sb_prod _ _
    map_inf' := by intros; ext; simp only [map_inf, Sb.mem_prod, Sb.mem_inf]; exact and_and_and_comm
    map_top' := by ext; simp
    map_bot' := by
      ext z
      simp only [map_bot, Sb.mem_prod, Sb.mem_bot]
      rw [← pair_eq_zero, pair_eta]
    map_sup' := by
      intro x y
      ext z
      simp only [map_sup, Sb.mem_prod, Sb.mem_sup_iff, Mor.map_sub]
      constructor
      · rintro ⟨⟨u,hu,hu'⟩,⟨w,hw,hw'⟩⟩
        exact ⟨pair u w, by rw [fst_pair, snd_pair]; exact ⟨⟨hu,hw⟩,hu',hw'⟩⟩
      · rintro ⟨t,⟨hu,hw⟩,hu',hw'⟩
        exact ⟨⟨_,hu,hu'⟩, ⟨_,hw,hw'⟩⟩ }
  shift h := iso (A.shift h) (B.shift h)
  stable h x := by
    change _ = (A.amp x).prod (B.amp x)
    conv => rhs; rw [← A.stable h x, ← B.stable h x]
    rw [IsoA.push_eq_pull, IsoA.push_eq_pull, IsoA.push_eq_pull]
    ext p
    change map (A.shift h).inv (B.shift h).inv p ∈ (A.amp x).prod (B.amp x) ↔ _
    simp

end Action

/-- Fixed-coordinate maps of ambients. -/
structure Wire (A : Action L G X) (B : Action L G Y) (f : Mor X Y) : Prop where
  perm : ∀ h x, (B.shift h).hom (f x) = f ((A.shift h).hom x)
  sub : ∀ a, ∀ x ∈ A.amp a, f x ∈ B.amp a

namespace Wire

lemma id : Wire A A (aid _) :=
  ⟨by simp, fun _ _ hx => by simpa only [Mor.aid_apply]⟩

lemma zero : Wire A B 0 :=
  ⟨by simp, by simp⟩

lemma neg {f} (hf : Wire A B f) : Wire A B (-f) :=
  ⟨by intros; simp [hf.perm], fun a x hx => by simpa using hf.sub a x hx⟩

lemma seq {f g} (hf : Wire A B f) (hg : Wire B C g) : Wire A C (f ≫ₐ g) :=
  ⟨by intros; simp [hg.perm,hf.perm],
   fun a x hx => by rw [Mor.seq_apply]; exact hg.sub a _ (hf.sub a x hx)⟩

lemma proj₁ : Wire (A.plus B) A fst := by
  refine ⟨fun h x => ?_, fun _ _ hx => hx.1⟩
  change _ = fst.act (map (A.shift h).hom (B.shift h).hom x)
  simp

lemma proj₂ : Wire (A.plus B) B snd := by
  refine ⟨fun h x => ?_, fun _ _ hx => hx.2⟩
  change _ = snd.act (map (A.shift h).hom (B.shift h).hom x)
  simp

lemma pair {f g} (hf : Wire A B f) (hg : Wire A C g) :
    Wire A (B.plus C) (lift f g) := by
  refine ⟨fun h x => ?_, fun a x hx => ?_⟩
  · change map (B.shift h).hom (C.shift h).hom _ = _
    simp [hf.perm, hg.perm]
  · change _ ∈ (B.amp a).prod (C.amp a)
    simpa using And.intro (hf.sub a x hx) (hg.sub a x hx)

end Wire

variable [Add G] {v : I → L} {η : ℝ}

omit [Fintype I] [Measured D] in
lemma hull_push_sup (f : Mor X Y) (s : Finset I) (u : I → Sb X) :
    f.push (s.sup u) = s.sup (fun i => f.push (u i)) :=
  eq_of_forall_ge_iff (by intro; simp only [Mor.push_le_iff, Finset.sup_le_iff])

namespace Generated

variable {u w : (I → G) → Sb X} {c d : ℝ}

lemma mono (hu : Generated A v η c u) (h : c ≤ d) : Generated A v η d u := by
  obtain ⟨r,h1,h2,h3,h4,h5⟩ := hu
  exact ⟨r,h1,h2,fun _ _ _ _ => (h3 ..).trans
    (mul_le_mul_of_nonneg_right h (gap_nonneg ..)),h4,
    fun s => (h5 s).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩

lemma push (hu : Generated A v η c u) {f} (hf : Wire A B f) :
    Generated B v η c (fun s => f.push (u s)) := by
  obtain ⟨r,h1,h2,h3,h4,h5⟩ := hu
  refine ⟨fun i g a => f.push (r i g a), fun i g a => ?_, ?_,
    fun _ _ _ _ => (f.gap_push ..).trans (h3 ..), fun h i g a => ?_, ?_⟩
  · exact Mor.push_le_iff.mpr fun x hx => hf.sub a x (h1 i g a hx)
  · intros; simp only [h2, Mor.push_sup]
  · have eq : f ≫ₐ (B.shift h).hom = (A.shift h).hom ≫ₐ f :=
      Mor.ext fun x => by simpa only [Mor.seq_apply] using hf.perm h x
    rw [← Mor.seq_push, eq, Mor.seq_push, h4]
  · intro s; dsimp only
    rw [← hull_push_sup]
    exact (Mor.dist_push_le ..).trans (h5 s)

lemma sup (hu : Generated A v η c u) (hw : Generated A v η d w) :
    Generated A v η (c+d) (fun s => u s ⊔ w s) := by
  obtain ⟨r,h1,h2,h3,h4,h5⟩ := hu
  obtain ⟨t,k1,k2,k3,k4,k5⟩ := hw
  refine ⟨fun i g a => r i g a ⊔ t i g a, fun _ _ _ => sup_le (h1 ..) (k1 ..),
    ?_, ?_, ?_, fun s => ?_⟩
  · intros; simp only [h2,k2]; exact sup_sup_sup_comm ..
  · intro i g x y; dsimp only
    rw [add_mul]
    exact ((le_add_of_nonneg_right (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)).trans
      (add_le_add (h3 ..) (k3 ..))
  · intros; simp only [Mor.push_sup,h4,k4]
  · change dist (u s ⊔ w s) (Finset.univ.sup
      ((fun i => r i (s i) (v i)) ⊔ (fun i => t i (s i) (v i)))) ≤ _
    rw [Finset.sup_sup, add_mul]
    exact ((le_add_of_nonneg_right dist_nonneg).trans (dist_sup_add_dist_inf ..)).trans
      (add_le_add (h5 s) (k5 s))

lemma bot : Generated A v η 1 (fun _ => ⊥) :=
  ⟨fun _ _ _ => ⊥, by simp, by simp, by simp [gap_nonneg], by simp, by simp⟩

/-- Primitive from patch maps. Only pushed subobjects need to shift covariantly. -/
lemma patches (S : Finset I) (r : I → G → Mor Y X)
    (hs : ∀ i ∈ S, ∀ g x, (r i g).push (B.amp x) ≤ A.amp x)
    (hp : ∀ h, ∀ i ∈ S, ∀ g x,
      (A.shift h).hom.push ((r i g).push (B.amp x)) = (r i (g + h)).push (B.amp x))
    (err : ∀ s, dist (u s) (S.sup (fun i => (r i (s i)).push (B.amp (v i)))) ≤
      B.amp.scale * |η|) :
    Generated A v η B.amp.scale u := by
  classical
  refine ⟨fun i g x => if i ∈ S then (r i g).push (B.amp x) else ⊥,
    ?_, ?_, ?_, ?_, fun s => ?_⟩
  · intro i g x; dsimp only; split
    · exact hs i ‹_› g x
    · exact bot_le
  · intro i g x y; dsimp only; split
    · rw [map_sup, Mor.push_sup]
    · rw [sup_idem]
  · intro i g x y; dsimp only; split
    · exact (Mor.gap_push ..).trans_eq (RankHom.gap_apply ..)
    · rw [gap_self]; exact mul_nonneg B.amp.scale_nonneg (gap_nonneg ..)
  · intro h i g x; dsimp only; split
    · exact hp h i ‹_› g x
    · rw [Mor.push_bot]
  · simpa [Finset.sup_ite] using err s

end Generated

lemma Route.graph {e} (he : Route A v e) :
    Generated (A.plus A) v η A.amp.scale
      (fun s => (lift (aid X) (e s).hom).range) := by
  obtain ⟨S,r,cov,sub,eq,loc⟩ := he
  apply Generated.patches S (fun i g => lift (aid X) (r i g))
  · intro i hi g x
    apply Mor.push_le_iff.mpr
    intro y hy
    rw [Mor.mem_pull]
    change _ ∈ (A.amp x).prod (A.amp x)
    have : r i g y ∈ A.amp x := Mor.push_le_iff.mp (sub i hi g x) hy
    simpa using And.intro hy this
  · intro h i hi g x
    let f := (A.shift h).hom
    have hc : lift (aid X) (r i g) ≫ₐ map f f =
        f ≫ₐ lift (aid X) (r i (g+h)) := by
      apply Mor.ext; intro y
      simp only [Mor.seq_apply, lift_apply, Mor.aid_apply, map_apply, fst_pair, snd_pair]
      rw [← Mor.seq_apply, eq h i hi, Mor.seq_apply]
    change (map f f).push _ = _
    rw [← Mor.seq_push, hc, Mor.seq_push, A.stable]
  · intro s
    apply le_trans _ (mul_nonneg A.amp.scale_nonneg (abs_nonneg _))
    apply le_of_eq; rw [dist_eq_zero]
    rw [← Mor.push_top, ← cov, hull_push_sup]
    apply Finset.sup_congr rfl
    intro i hi; ext z
    rw [Mor.mem_push, Mor.mem_push]
    exact exists_congr fun x => and_congr_right fun hx => by
      rw [lift_apply, loc s i hi x hx, lift_apply]

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
