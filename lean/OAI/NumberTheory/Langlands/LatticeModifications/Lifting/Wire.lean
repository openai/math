module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Sight

/-!
# Coefficient wire presentations

A coefficient wire is a wire together with a tag presenting it by tensoring
the distinguished wire with a bundle. Given a window on the distinguished
wire, generate a window (tilted cut) on each such wire. This assignment is
monotone and has near-linearity in normalized degree.

Under lightness, generated windows have routes as required for a panel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open ArithmeticIntersections Arith

variable {R : Arith} {D : Ac.{0}} (S : ActionA D R.RatCat) (T : D)

namespace Wire

/-- A coefficient presentation of a wire. -/
structure Label (X : D) where
  a : R.Bundle
  iso : IsoA (S T a.inRat) X

def coeff : AF R.B D := R.ratClass.incl.seq (S.left T)

def point : Label S T T := ⟨tUnit R.RatCat, S.unit _⟩

variable {S T} {X Y : D}

def Label.b (x : Label S T X) : R.B := x.a

def Label.plus (x : Label S T X) (y : Label S T Y) : Label S T (bip X Y) :=
  ⟨bip x.b y.b,
    ((coeff S T).bipIso x.b y.b).trans (bip.iso x.iso y.iso)⟩

def Label.tensor (x : Label S T X) (a : R.RatCat) : Label S T (S X a) :=
  ⟨x.a.tensor a, (S.assoc T x.a.inRat a).symm.trans ((S.right a).iso x.iso)⟩

variable (S T)

def tags : Tags D where
  tag := Label S T
  zero := ⟨(0 : R.B),(coeff S T).zeroIso⟩
  plus := Label.plus

abbrev Raw := (tags S T).cat

abbrev forget := (tags S T).forget

def root : Raw S T := ⟨_,point S T⟩

variable {S T}

@[instance_reducible]
def label (X : Raw S T) : Label S T (forget S T X) := X.2

variable (S T)

abbrev action : ActionA (Raw S T) R.RatCat :=
  (tags S T).action S fun X a => (label X).tensor a

theorem coherent (h : S.Coherent) : (action S T).Coherent :=
  (tags S T).coherent h _

variable {S T}

namespace Label

open CategoryTheory.Langlands

variable (x : Label S T X) (y : Label S T Y)

/-- Integral connector. -/
def Line (f : Mor X Y) : Prop :=
  ∃ g : Mor x.b y.b, x.iso.hom ≫ₐ f = (coeff S T).map g ≫ₐ y.iso.hom

private theorem plus_hom : (x.plus y).iso.hom =
    ((coeff S T).bipIso x.b y.b).hom ≫ₐ bip.map x.iso.hom y.iso.hom := rfl

theorem fst : (x.plus y).Line x bip.fst := by
  refine ⟨(bip.fst : Mor (bip x.b y.b) _),?_⟩
  erw [plus_hom,Mor.seq_assoc,bip.map_fst,← Mor.seq_assoc,AF.bipIso_hom_fst]
  rfl

theorem inl : x.Line (x.plus y) bip.inl := by
  refine ⟨(bip.inl : Mor _ (bip x.b y.b)),?_⟩
  erw [plus_hom,← Mor.seq_assoc,AF.bipIso_inl_hom,bip.inl_map]
  rfl

theorem snd : (x.plus y).Line y bip.snd := by
  refine ⟨(bip.snd : Mor (bip x.b y.b) _),?_⟩
  erw [plus_hom,Mor.seq_assoc,bip.map_snd,← Mor.seq_assoc,AF.bipIso_hom_snd]
  rfl

theorem inr : y.Line (x.plus y) bip.inr := by
  refine ⟨(bip.inr : Mor _ (bip x.b y.b)),?_⟩
  erw [plus_hom,← Mor.seq_assoc,AF.bipIso_inr_hom,bip.inr_map]
  rfl


variable [Compatible R] {F : AF D R.C} (l : Loom F S)
    (t : R.SlopeTilt) (u : Sb (t.cut (F T)))

/-- Bundle action wire evaluation put at a labelled wire. -/
def aim : IsoA (F T ⊗ₒ x.a.obj) (F X) :=
  (l.move T x.a).trans (F.iso x.iso)

/-- Coherent source presentation. -/
def source : Mor (t.window u ⊗ₒ x.a.obj) (F X) :=
  (t.out u ⊗ₐ aid _) ≫ₐ (x.aim l).hom

def cut : Sb (t.cut (F X)) := t.shadow (x.source l t u)

theorem source_eq :
    x.source l t u = l.arm (t.out u) x.a ≫ₐ F.map x.iso.hom :=
  (Mor.seq_assoc ..).symm

theorem sends {f} (h : x.Line y f) :
    (t.cut.map (F.map f)).Sends (x.cut l t u) (y.cut l t u) := by
  obtain ⟨g,e⟩ := h
  let a : Mor x.a.obj y.a.obj := g
  change x.iso.hom ≫ₐ f = S.map (aid T) (sendRat x.a y.a a) ≫ₐ y.iso.hom at e
  apply Loom.shadow_square t (u := aid _ ⊗ₐ a)
  rw [source_eq,source_eq,Mor.seq_assoc, ← F.map_seq,e,F.map_seq,← Mor.seq_assoc,
    ← Mor.seq_assoc,l.arm_coeff _ x.a y.a a]

theorem shadow_left {A B E : R.C} (e : IsoA A B) (f : Mor B E) :
    t.shadow (e.hom ≫ₐ f) = t.shadow f := by
  erw [AbTilt.shadow,AF.map_seq, (t.cut.iso e).hom_epic.range_seq]
  rfl

theorem point_cut : (point S T).cut l t u = u := by
  have e : (point S T).source l t u = (tRUnit _).hom ≫ₐ t.out u :=
    ((point S T).source_eq l t u).trans (l.arm_unit _)
  erw [cut,e,shadow_left,t.shadow_out]

theorem source_tensor (a : R.Bundle) :
    l.arm (x.source l t u) a =
      (tAssoc ..).hom ≫ₐ (x.tensor a.inRat).source l t u := by
  have q :
      (S.assoc T x.a.inRat a.inRat).hom ≫ₐ (x.tensor a.inRat).iso.hom =
        S.map x.iso.hom (aid _) :=
    (S.assoc ..).hom_inv_seq _
  have h :
      l.arm (l.arm (t.out u) x.a ≫ₐ F.map x.iso.hom) a =
        l.arm (l.arm (t.out u) x.a) a ≫ₐ F.map (S.map x.iso.hom (aid _)) := by
    unfold Loom.arm
    rw [Mor.seq_assoc (_ ⊗ₐ aid a.obj),← l.nat, ← Mor.seq_assoc, ← tMap_seq]
    rw [Mor.aid_seq]
  erw [source_eq,source_eq,h,← q,F.map_seq, ← Mor.seq_assoc,l.arm_assoc,Mor.seq_assoc]
  rfl

theorem cut_tensor (a : R.Bundle) :
    (x.tensor a.inRat).cut l t u = t.shadow (l.arm (x.source l t u) a) := by
  erw [source_tensor,shadow_left]; rfl

theorem cut_mono {u v} (h : u ≤ v) :
    x.cut l t u ≤ x.cut l t v := by
  obtain ⟨q,e⟩ := (t.through (t.high u) v (t.out u)).mp ((t.shadow_out u).trans_le h)
  have eq :
      x.source l t u = (q ⊗ₐ aid _) ≫ₐ x.source l t v := by
    rw [source, source, ← Mor.seq_assoc, ← tMap_seq,e,Mor.aid_seq]
  rw [cut,cut,AbTilt.shadow,AbTilt.shadow,eq,AF.map_seq]
  exact Mor.range_seq_le ..

theorem cut_size :
    |t.length.sb (x.cut l t u) - t.length.sb u * len _ x.a.inRat| ≤
      R.rk (t.window u) * R.bill x.a.obj := by
  have h := l.arm_size t (t.out u) x.a
  rw [t.shadow_out] at h
  change |t.length.rk (t.cut.map (x.source l t u)) - _| ≤ _
  erw [source_eq,AF.map_seq,t.length.rk_seq_monic _ (t.cut.iso (F.iso x.iso)).hom_monic]
  exact h

end Label

def mass (X : Raw S T) := len _ (label X).a.inRat

theorem mass_root : mass (root S T) = 1 := len_tUnit R.RatCat

theorem mass_add (X Y : Raw S T) :
    mass (bip X Y) = mass X + mass Y :=
  (len R.RatCat).bip (label X).a.inRat (label Y).a.inRat

def Honest (S : ActionA D R.RatCat) (T : D) : Prop :=
  ∀ {X Y : Raw S T}, IsoA X Y → mass X = mass Y

theorem honest [Abel D] [Measured D]
    (len_eq : ∀ a, len D (S T a) = len _ a) :
    Honest S T := by
  have e (X : Raw S T) :
      mass X = len D (forget S T X) :=
    (len_eq _).symm.trans ((len D).iso (label X).iso)
  intro X Y h
  rw [e,e]
  exact (len D).iso ((forget S T).iso h)

variable {I : Type} {F : I → AF D R.C}

abbrev eval (S : ActionA D R.RatCat) (T : D) (F : I → AF D R.C) :=
  fun i => (forget S T).seq (F i)

@[instance_reducible]
def looms (l : Looms F S) : Looms (eval S T F) (action S T) :=
  l.tags (tags S T) _

variable [Compatible R] {t : R.SlopeTilt} (l : Looms F S) (u : Cut (view t F) T)

/-- Panel generated by a unit-wire cut. -/
def deck : Panel (view t (eval S T F)) where
  cut i X := (label X).cut (l.spot i) t (u i)
  fst i X Y := (Label.sends _ _ (l.spot i) t (u i) ((label X).fst (label Y)) :)
  snd i X Y := (Label.sends _ _ (l.spot i) t (u i) ((label X).snd (label Y)) :)
  inl i X Y := (Label.sends _ _ (l.spot i) t (u i) ((label X).inl (label Y)) :)
  inr i X Y := (Label.sends _ _ (l.spot i) t (u i) ((label X).inr (label Y)) :)

variable (Z : Raw S T)

theorem deck_mono {u v : Cut (view t F) T} (h : u ≤ v) :
    (deck l u).on Z ≤ (deck l v).on Z :=
  fun i => (label Z).cut_mono (l.spot i) t (h i)

theorem deck_root i :
    (deck l u).cut i (root S T) = u i :=
  Label.point_cut (l.spot i) t (u i)

def src (i : I) : R.C :=
  u.ob i ⊗ₒ (label Z).a.obj

def paint (i) : Mor (src u Z i) (eval S T F i Z) :=
  (label Z).source (l.spot i) t (u i)

variable {w : Coin I} {U : Filter I}

theorem deck_route (h : w.Light U u.ob) :
    Route ((looms l).spectator t w) U ((deck l u).on Z)
      (fun a => (deck l u).on (action S T Z a)) := by
  have e :
      (fun a => (deck l u).on (action S T Z a)) =
      (fun a => shadow t (fun i => ((looms l).spot i).arm (paint l u Z i) a)) :=
    funext fun a => Cut.ext fun i => (label Z).cut_tensor (l.spot i) t (u i) a
  rw [e]
  exact (looms l).route t w (paint l u Z) (h.tensor _)

theorem shadow_rk_le (t : R.SlopeTilt) {A B : R.C} (f : Mor A B) :
    R.rk (t.window (t.shadow f)) ≤ R.rk A := by
  obtain ⟨k,_,e⟩ := t.window_short f.ker.incl_monic f.exact_ker rfl
  apply le_trans (b := R.rk (R.signPair.part A).obj)
  · exact (R.rk_exact e).ge.trans' (le_add_of_nonneg_left (R.rk_nonneg _))
  · rw [R.rk_exact (R.signPair.part A).short]
    exact le_add_of_nonneg_right (R.rk_nonneg _)

theorem deck_thin (h : w.Thin U u.ob) :
    w.Thin U ((deck l u).on Z).ob := by
  unfold Coin.Thin at h
  have k := h.mul_const (R.rk (label Z).a.obj)
  rw [zero_mul] at k
  refine squeeze_zero (fun i => mul_nonneg (w.r_nonneg i) (R.rk_nonneg _)) ?_ k
  intro i
  rw [mul_assoc,← R.rk_tensor]
  exact mul_le_mul_of_nonneg_left (shadow_rk_le _ (paint l u Z i)) (w.r_nonneg i)

open Filter Topology

theorem deck_size (h : w.Light U u.ob) :
    Tendsto (fun i => (w.len t i).sb ((deck l u).cut i Z) -
      (w.len t i).sb (u i) * mass Z) U (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  unfold Coin.Light at h
  have k := h.mul_const (R.bill (label Z).a.obj)
  rw [zero_mul] at k
  apply squeeze_zero (fun _ => norm_nonneg _) _ k
  intro i
  rw [w.sb,w.sb,mul_assoc,mul_assoc, ← mul_sub, Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (w.nonneg i)]
  exact mul_le_mul_of_nonneg_left ((label Z).cut_size (l.spot i) t (u i)) (w.nonneg i)

end Wire
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
