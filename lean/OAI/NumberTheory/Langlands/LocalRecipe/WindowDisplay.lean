module

public import OAI.NumberTheory.Langlands.LocalRecipe.WindowCompare

/-!
# Transfer comparison identities via shallow representatives
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalRecipe

open CategoryTheory.Langlands

open Filter MeasureTheory Depths
open scoped Ac Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
variable (R : LocalRecipe U C)
variable [Serre.Available.{max u v}] [LocalLimitsKit.{u,v}]

variable {X Y X' Y' Z Z' : R.cat} {d : ℝ}

set_option linter.unusedSectionVars false

structure Display (X : R.cat) where
  obj : R.cat
  e : IsoA obj X

variable {R}

namespace Display

variable (a : R.Display X) (b : R.Display Y) (c : R.Display Z)
  (a' : R.Display X') (b' : R.Display Y')

def shallow (d : ℝ) := R.Shallow d a.obj

theorem shallow.killed {a : R.Display X} (hx : a.shallow d) : Killed d X := by
  have h := Shallow.killed hx
  rw [killed_iff_tau] at h ⊢
  exact a.e.hom_isIso.cancel_left.mp (by rw [← tau_nat, h, Mor.zero_seq, Mor.seq_zero])

theorem exists_shallow (hx : Killed d X) : ∃ a : R.Display X, a.shallow d :=
  ⟨⟨_, ((tailProj_winTail d X).isIso hx).iso.symm⟩, R.shallow_c ..⟩

@[instance_reducible] def tensor : R.Display (X ⊗ₒ Y) :=
  ⟨_, a.e.tensor b.e⟩

@[instance_reducible] def star : R.Display (X ⋆ₒ Y) :=
  ⟨_, R.starIso a.e b.e⟩

theorem star_shallow (hy : b.shallow d) : (a.star b).shallow d :=
  hy.mono fun _ h => h.star_left _

abbrev rep := a.obj.rep

def Sees (f : Mor X Y) (l : ∀ i, Mor (a.rep i) (b.rep i)) : Prop :=
  a.e.hom ≫ₐ f = R.plan.map _ _ l ≫ₐ b.e.hom

theorem sees_id : a.Sees a (aid X) (fun i => aid (a.rep i)) := by
  unfold Sees
  rw [Mor.seq_aid, ULPlan.map_aid, Mor.aid_seq]

theorem sees_passage (hx : a.shallow d) (hy : b.shallow d) :
    (a.tensor b).Sees (a.star b) (R.passage d X Y)
      (fun i => winComp (R.depth i d) (a.rep i) (b.rep i)) := by
  change a.e.hom ⊗ₐ b.e.hom ≫ₐ _ = R.rawComp d a.obj b.obj ≫ₐ _
  rw [← R.passage_eq hx hy]
  exact (R.passage_nat (Shallow.killed hx) (Shallow.killed hy)
    hx.killed hy.killed _ _).symm

@[instance_reducible] def unit (R : LocalRecipe U C) (d : ℝ) :
    R.Display (win d (winUnit R.cat)) := ⟨_, .refl _⟩

theorem sees_winTail (d : ℝ) :
    a.Sees (a.tensor (unit R d)) (winTail d X)
      (fun i => winTail (R.depth i d) (a.rep i)) :=
  winTail_nat _ a.e.hom

theorem sees_pref (d : ℝ) :
    (a.star (unit R d)).Sees a (R.pref d X)
      (fun i => winPref (R.depth i d) (a.rep i)) :=
  (R.pref_nat _ a.e.hom).symm

theorem sees_tAssoc :
    ((a.tensor b).tensor c).Sees (a.tensor (b.tensor c)) (tAssoc X Y Z).hom
      (fun i => (tAssoc (a.rep i) (b.rep i) (c.rep i)).hom) :=
  tAssoc_nat a.e.hom b.e.hom c.e.hom

theorem sees_tBraid :
    (a.tensor b).Sees (b.tensor a) (tBraid X Y).hom
      (fun i => (tBraid (a.rep i) (b.rep i)).hom) :=
  tBraid_nat a.e.hom b.e.hom

theorem sees_sAssoc :
    ((a.star b).star c).Sees (a.star (b.star c)) (sAssoc X Y Z).hom
      (fun i => (sAssoc (a.rep i) (b.rep i) (c.rep i)).hom) :=
  sAssoc_nat a.e.hom b.e.hom c.e.hom

theorem sees_sBraid :
    (a.star b).Sees (b.star a) (sBraid X Y).hom
      (fun i => (sBraid (a.rep i) (b.rep i)).hom) :=
  sBraid_nat a.e.hom b.e.hom

variable {a b c a' b'}

theorem Sees.seq {f : Mor X Y} {g : Mor Y Z} {l m}
    (hf : a.Sees b f l) (hg : b.Sees c g m) :
    a.Sees c (f ≫ₐ g) (fun i => l i ≫ₐ m i) := by
  unfold Sees at *
  rw [← Mor.seq_assoc, hf, Mor.seq_assoc, hg, ← Mor.seq_assoc, ← ULPlan.map_seq]

theorem Sees.tensor {f : Mor X X'} {g : Mor Y Y'} {l m}
    (hf : a.Sees a' f l) (hg : b.Sees b' g m) :
    (a.tensor b).Sees (a'.tensor b') (f ⊗ₐ g) (fun i => l i ⊗ₐ m i) := by
  change a.e.hom ⊗ₐ b.e.hom ≫ₐ _ = _ ≫ₐ a'.e.hom ⊗ₐ b'.e.hom
  erw [← tMap_seq, hf, hg, tMap_seq, ← ULPlan.map_tensor]
  rfl

theorem Sees.star {f : Mor X X'} {g : Mor Y Y'} {l m}
    (hf : a.Sees a' f l) (hg : b.Sees b' g m) :
    (a.star b).Sees (a'.star b') (f ⋆ₐ g) (fun i => l i ⋆ₐ m i) := by
  change a.e.hom ⋆ₐ b.e.hom ≫ₐ _ = _ ≫ₐ a'.e.hom ⋆ₐ b'.e.hom
  erw [← sMap_seq, hf, hg, sMap_seq, ← map_star]
  rfl

theorem Sees.eq {f g : Mor X Y} {l m} (hf : a.Sees b f l) (hg : a.Sees b g m)
    (e : ∀ᶠ i in U.f, l i = m i) : f = g := by
  apply a.e.hom_isIso.cancel_left.mp
  unfold Sees at *
  rw [hf,hg,R.plan.map_congr_ae _ _ e]

end Display
open Display

variable (R)

theorem passage_braid (hx : Killed d X) (hy : Killed d Y) :
    R.passage d X Y ≫ₐ (sBraid X Y).hom =
      (tBraid X Y).hom ≫ₐ R.passage d Y X := by
  obtain ⟨a,ha⟩ := exists_shallow hx
  obtain ⟨b,hb⟩ := exists_shallow hy
  refine ((a.sees_passage b ha hb).seq (a.sees_sBraid b)).eq
    ((a.sees_tBraid b).seq (b.sees_passage a hb ha)) ?_
  filter_upwards [ha,hb] with i x y using winComp_braid x y

theorem passage_unit (hx : Killed d X) :
    winTail d X ≫ₐ R.passage d X (win d (winUnit R.cat)) ≫ₐ R.pref d X = aid X := by
  obtain ⟨a,ha⟩ := exists_shallow hx
  refine ((a.sees_winTail d).seq ((a.sees_passage (unit R d) ha (R.shallow_unit d)).seq
    (a.sees_pref d))).eq a.sees_id ?_
  filter_upwards [ha] with i x using winComp_unit x

theorem passage_assoc (hx : Killed d X) (hy : Killed d Y) (hz : Killed d Z) :
    R.passage d X Y ▷ₐ Z ≫ₐ R.passage d (X ⋆ₒ Y) Z ≫ₐ (sAssoc X Y Z).hom =
    (tAssoc X Y Z).hom ≫ₐ X ◁ₐ R.passage d Y Z ≫ₐ R.passage d X (Y ⋆ₒ Z) := by
  obtain ⟨a,ha⟩ := exists_shallow hx
  obtain ⟨b,hb⟩ := exists_shallow hy
  obtain ⟨c,hc⟩ := exists_shallow hz
  refine Sees.eq
    (((a.sees_passage b ha hb).tensor c.sees_id).seq
      ((sees_passage (a.star b) c (star_shallow _ _ hb) hc).seq (a.sees_sAssoc b c)))
    ((a.sees_tAssoc b c).seq ((a.sees_id.tensor (b.sees_passage c hb hc)).seq
      (a.sees_passage (b.star c) ha (star_shallow _ _ hc)))) ?_
  filter_upwards [ha,hb,hc] with i x y z using winComp_assoc x y z

private theorem killed_pair {A : Ac} [Abel A] [TauDepth A]
    {d d' : ℝ} (h : d ≤ d') {Y Y' : A} {p : Mor Y Y'} {i : Mor Y' Y}
    (hp : p.Epic) (hi : i.Monic) (hpi : p ≫ₐ i = tau (d'-d) Y)
    (hy : Killed d' Y) : Killed d Y' := by
  rw [killed_iff_tau, ← hi.cancel, ← hp.cancel, tau_nat, ← Mor.seq_assoc,
    hpi, Mor.zero_seq, Mor.seq_zero]
  rcases le_total d 0 with hd|hd
  · rw [tau_nonpos hd, Mor.seq_aid]
    exact killed_iff_tau.mp (hy.mono (by linarith))
  rw [← tau_add (sub_nonneg.mpr h) hd, sub_add_cancel]
  exact killed_iff_tau.mp hy

theorem passage_subdivide {d' : ℝ} (h : d ≤ d')
    (hx : Killed d X) (hy : Killed d' Y)
    {p : Mor Y Y'} {i : Mor Y' Y}
    (hp : p.Epic) (hi : i.Monic) (hpi : p ≫ₐ i = tau (d'-d) Y) :
    X ◁ₐ p ≫ₐ R.passage d X Y' ≫ₐ X ◁ₛ i = R.passage d' X Y := by
  obtain ⟨a,ha⟩ := exists_shallow hx
  obtain ⟨b,hb⟩ := exists_shallow hy
  have ha' : a.shallow d' := ha.mono fun j x => x.mono (R.depth_mono j h)
  let t j := tau (R.depth j (d' - d)) (b.rep j)
  let P j := (t j).factor
  let M j := (t j).range.incl
  have eP j : (P j).Epic := Mor.factor_epic _
  have eM j : (M j).Monic := Sb.incl_monic _
  have pm j : P j ≫ₐ M j = tau (R.depth j d' - R.depth j d) (b.rep j) :=
    ((t j).factor_incl).trans (by rw [← R.depth_sub])
  let W := R.plan.obj (fun j => (t j).range.obj)
    (R.plan.ok_monic M eM (R.plan.ok_rep b.obj))
  have eq :
      R.plan.map b.obj W P ≫ₐ R.plan.map W b.obj M ≫ₐ b.e.hom =
      (b.e.hom ≫ₐ p) ≫ₐ i := by
    rw [Mor.seq_assoc b.e.hom, hpi, ← tau_nat, ← Mor.seq_assoc, ← ULPlan.map_seq,
      ← R.map_tau]
    exact congrArg (· ≫ₐ b.e.hom) (R.plan.map_congr _ _ fun j => (t j).factor_incl)
  have e := R.plan.map_epic b.obj W (Eventually.of_forall eP)
  have m := (R.plan.map_monic W b.obj (Eventually.of_forall eM)).seq b.e.hom_monic
  have er : (R.plan.map W b.obj M ≫ₐ b.e.hom).range = i.range := by
    rw [← e.range_seq, eq, (b.e.hom_epic.seq hp).range_seq]
  let c : R.Display Y' := ⟨W, m.iso hi er⟩
  have cm : c.Sees b i M := m.iso_hom hi er
  have cp : b.Sees c p P := by
    apply hi.cancel.mp
    erw [Mor.seq_assoc (R.plan.map b.obj c.obj P), cm]
    exact eq.symm
  have hc : c.shallow d :=
    hb.mono fun j y => killed_pair (R.depth_mono j h) (eP j) (eM j) (pm j) y
  refine ((a.sees_id.tensor cp).seq ((a.sees_passage c ha hc).seq (a.sees_id.star cm))).eq
    (a.sees_passage b ha' hb) ?_
  filter_upwards [ha,hb,hc] with j x y z
  exact winComp_subdivide (R.depth_mono j h) x y z (eP j) (eM j) (pm j)

end OAI.NumberTheory.Langlands.LocalRecipe
