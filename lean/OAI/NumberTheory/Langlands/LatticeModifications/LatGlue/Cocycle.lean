module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatGlue.Cover
public import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-!
# Patching sections of locally free Witt modules

Given transition functions over a finite principal open cover of a
perfect affine, we show that global sections generate: for each open
there are global sections forming a basis there. We write the argument
directly in terms of matrices in the various Witt rings.

Modulo a finite power of p, sections on a chart can be extended after
multiplication by a sufficiently large power of the defining element.
Subsequently sections modulo p can be successively lifted, by repeatedly
applying the extension lemma and taking advantage of partitions of unity.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.LatGlue
open AG _root_.WittVector Matrix

variable {k : Type} [CommRing k] {p n : ℕ} [Fact p.Prime] {A B C : CommAlgCat.{0} k}

variable {ι : Type} {s : ι → A}

def ev (s : ι → A) (f : A ⟶ B) (i) (hi : IsUnit (f (s i))) :
    W p n (AwayAlg (s i)) →+* W p n B :=
  res (liftAway _ f hi)

lemma ev_self (i) (x : W p n (AwayAlg (s i))) :
    ev s (toAway (s i)) i (isUnit_toAway _) x = x := by
  unfold ev
  have e : liftAway _ (toAway (s i)) (isUnit_toAway _) = 𝟙 _ := by
    rw [← cancel_epi (toAway _), toAway_liftAway, Category.comp_id]
  rw [e]; rfl

lemma ev_comp (f : A ⟶ B) (g : B ⟶ C) (i) (hi) (x : W p n (AwayAlg (s i))) :
    res g (ev s f i hi x) = ev s (f ≫ g) i (hi.map g.hom) x := by
  unfold ev
  rw [res_comp]
  congr 2
  erw [← cancel_epi (toAway _), toAway_liftAway_assoc, toAway_liftAway]

lemma ev_smul (f : A ⟶ B) (i) (hi) (a : WittVector p A)
    (x : W p n (AwayAlg (s i))) :
    ev s f i hi (w (toAway (s i)) a • x) = w f a • ev s f i hi x := by
  rw [ev, res_smul, w_comp, toAway_liftAway]

variable (p n) in
structure Cocycle (s : ι → A) where
  change : ∀ {B : CommAlgCat.{0} k} [PerfectRing B p]
    (f : A ⟶ B) (i j), IsUnit (f (s i)) → IsUnit (f (s j)) → W p n B
  self : ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (f : A ⟶ B) (i) (hi),
    change f i i hi hi = 1
  comp : ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (f : A ⟶ B) (i j l) (hi hj hl),
    change f i j hi hj * change f j l hj hl = change f i l hi hl
  nat : ∀ {B C : CommAlgCat.{0} k} [PerfectRing B p] [PerfectRing C p]
    (f : A ⟶ B) (g : B ⟶ C) (i j) (hi hj),
    res g (change f i j hi hj) = change (f ≫ g) i j (hi.map g.hom) (hj.map g.hom)

variable (p n) in
abbrev Tuple (s : ι → A) := ∀ i, W p n (AwayAlg (s i))

namespace Cocycle
variable (c : Cocycle p n s)

def Good (x : Tuple p n s) : Prop :=
  ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (f : A ⟶ B) (i j) (hi hj),
    ev s f i hi (x i) = c.change f i j hi hj * ev s f j hj (x j)

def Approx (m : ℕ) (x : Tuple p n s) : Prop :=
  ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (f : A ⟶ B) (i j) (hi hj),
    tr m (ev s f i hi (x i)) = tr m (c.change f i j hi hj * ev s f j hj (x j))

variable [ZeroCast k p] [PerfectRing k p] [PerfectRing A p]


open Filter

lemma extend_single (m : ℕ) (l : ι) (x : W p n (AwayAlg (s l))) (i : ι) :
    ∀ᶠ N : ℕ in atTop, ∃ y : W p n (AwayAlg (s i)),
      ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (f : A ⟶ B) (hi hl),
      tr m (ev s f i hi y) =
        tr m ((teichmuller p (f (s l)))^N • (c.change f i l hi hl * ev s f l hl x)) := by
  let a := toAway (s i)
  let b := toAway (a (s l))
  have := perfectRing_away p (s i)
  have := perfectRing_away p (a (s l))
  have hi := isUnit_comp_toAway (s i) b
  have hl : IsUnit ((a ≫ b) (s l)) := isUnit_toAway _
  filter_upwards [tr_lift (a (s l))
    (c.change (a ≫ b) i l hi hl * ev s (a ≫ b) l hl x) m] with N ⟨y,e⟩
  refine ⟨y, ?_⟩
  intro B _ f hi' hl'
  obtain ⟨g,hg⟩ := exists_liftAway (a (s l)) (liftAway _ f hi') (by
    change IsUnit ((toAway (s i) ≫ liftAway _ f hi') (s l))
    rw [toAway_liftAway]; exact hl')
  have hfg : (a ≫ b) ≫ g = f := by rw [Category.assoc, hg, toAway_liftAway]
  have q := tr_res g e
  rw [res_comp, hg, res_smul, map_mul, c.nat, ev_comp, map_pow, w_teich] at q
  subst f
  exact q

variable [Finite ι]

set_option backward.isDefEq.respectTransparency.types false in
lemma extend (m : ℕ) (x : Tuple p n s) (l : ι) :
    ∃ (d : WittVector p A) (y : Tuple p n s), IsUnit (w (toAway (s l)) d) ∧
      c.Approx m y ∧ tr m (y l) = tr m (w (toAway (s l)) d • x l) ∧
      ∀ r ≤ m, c.Approx r x → ∀ i, tr r (y i) = tr r (w (toAway (s i)) d • x i) := by
  obtain ⟨N,hN⟩ := (eventually_all.mpr (c.extend_single m l (x l))).exists
  choose y hy using hN
  let t := teichmuller p (s l)
  refine ⟨t*t^N, fun i ↦ w (toAway (s i)) t • y i, ?_, ?_, ?_, ?_⟩
  · unfold t; rw [map_mul, map_pow, w_teich]
    have h := (isUnit_toAway (s l)).map (teichmuller p)
    exact h.mul (h.pow N)
  · intro B _ f i j hi hj
    rw [ev_smul, ev_smul, mul_smul_comm, w_teich]
    apply tr_kill
    let b := toAway (f (s l))
    have := perfectRing_away p (f (s l))
    have hl : IsUnit ((f ≫ b) (s l)) := isUnit_toAway _
    rw [map_mul (res _), c.nat, ev_comp, ev_comp, map_mul (tr m),
      hy i (f ≫ b) _ hl, hy j (f ≫ b) _ hl, ← map_mul (tr m),
      mul_smul_comm, ← mul_assoc, c.comp]
  · have := perfectRing_away p (s l)
    have h := hy l (toAway (s l)) (isUnit_toAway _) (isUnit_toAway _)
    rw [ev_self, c.self, one_mul, ev_self] at h
    rw [map_mul, mul_smul, tr_smul, tr_smul, h, map_pow, w_teich]
  · intro r hr hx i
    unfold t
    dsimp only
    rw [map_mul, mul_smul, map_pow, w_teich]
    have := perfectRing_away p (s i)
    refine tr_kill (toAway (s i) (s l)) ?_
    let a := toAway (s i)
    let b := toAway (a (s l))
    have := perfectRing_away p (a (s l))
    have hi := isUnit_comp_toAway (s i) b
    have hl : IsUnit ((a ≫ b) (s l)) := isUnit_toAway _
    have h := tr_le hr (hy i (a ≫ b) hi hl)
    rw [tr_smul, ← hx _ i l hi hl, ← tr_smul] at h
    rw [res_smul, map_pow, w_teich]
    rw [← ev_self i (y i), ← ev_self i (x i), ev_comp, ev_comp]
    exact h

lemma step (hs : Cover s) (m : ℕ) (x : Tuple p n s) (hx : c.Approx m x) :
    ∃ y, c.Approx (m+1) y ∧ ∀ i, tr m (x i) = tr m (y i) := by
  let := Fintype.ofFinite ι
  choose d y hu hy _ he using c.extend (m+1) x
  obtain ⟨a,ha⟩ := hs.partition d hu
  refine ⟨fun i ↦ ∑ l, w (toAway (s i)) (a l) • y l i, ?_, ?_⟩
  · intro B _ f i j hi hj
    simp only [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ev_smul, ev_smul, mul_smul_comm, tr_smul, tr_smul, hy l _ i j hi hj]
  · intro i
    symm
    calc
      _ = ∑ l, tr m (w (toAway (s i)) (a l * d l) • x i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [tr_smul, he l m (by omega) hx i, map_mul, mul_smul]
        exact (tr_smul ..).symm
      _ = _ := by rw [← map_sum, ← Finset.sum_smul, ← map_sum, ha, map_one, one_smul]

lemma sections (hs : Cover s) (l : ι) :
    ∃ x : Tuple p n s, c.Good x ∧ IsUnit (x l) := by
  obtain ⟨d,u,hd,hu,hul,-⟩ := c.extend 1 (fun _ ↦ 1) l
  let T m := {x // c.Approx (m+1) x}
  have step' (m) (x : T m) :
      ∃ y : T (m+1), ∀ i, tr (m+1) (x.1 i) = tr (m+1) (y.1 i) := by
    obtain ⟨_,h,h'⟩ := c.step hs _ _ x.2
    exact ⟨⟨_,h⟩, h'⟩
  choose step hstep using step'
  let seq (m : ℕ) : T m := Nat.rec (motive := T) ⟨u,hu⟩ step m
  choose x hx using fun i ↦
    exists_tr_lim (fun m ↦ (seq m).1 i) (fun m ↦ hstep m (seq m) i)
  refine ⟨x, ?_, ?_⟩
  · intro B _ f i j hi hj
    apply ext_tr
    intro m
    have hi' : tr (m+1) (ev s f i hi ((seq m).1 i)) = tr (m+1) (ev s f i hi (x i)) :=
      tr_res _ (hx i m)
    rw [← hi', (seq m).2 f i j hi hj, map_mul, map_mul]
    exact congrArg (_ * ·) (tr_res _ (hx j m))
  · apply (isUnit_tr ((hx l 0).symm.trans hul)).mpr
    rw [isUnit_iff_isUnit_det, det_smul, det_one, mul_one]
    exact hd.pow _

end Cocycle
end OAI.NumberTheory.Langlands.LatticeModifications.LatGlue
