module

public import OAI.NumberTheory.Transcendence.Geo.QC.HFinite
public import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbShift

/-!
# Dévissage of complexes of sheaves

* For `P : Cx.MapDevissage σ`, one can check `P.good` after derived
  sections on the arrows of terms (if bounded) or of cohomology sheaves
  (if cohomologically bounded).
* Corollaries for finiteness of cohomology and (flat) base change.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function


universe s t u v

variable {S : Site.{s}} {T : Site.{t}}
variable {X Y Z : CxSh.{s,u} S} {X' Y' Z' : CxSh.{t,v} T}

lemma CxSh.acyclic_cochains_stalk (U : Sh S)
    (h : ∀ p, U p → (X.stalk p).Acyclic) :
    (X.cochains U).Acyclic := by
  have q := (0 : X.Hom X).qiso_onCochains U (fun p a i =>
    Cx.bijective_of_subsingletons _ (h p a i) (h p a i))
  rw [CxSh.Hom.onCochains_zero] at q
  exact fun i => ⟨fun _ _ => (q i).1 (by simp)⟩

lemma CxSh.acyclic_rg_stalk (h : ∀ p, (X.stalk p).Acyclic) :
    X.Rsections.Acyclic :=
  acyclic_cochains_stalk _ (fun p _ => h p)

lemma CxSh.comm_rg {f : X.Arrow X'} {g : Y.Arrow Y'} {a : X.Hom Y} {b : X'.Hom Y'}
    (w : b.arrow.comp f = g.comp a.arrow) :
    b.rg.comp f.rg = g.rg.comp a.rg := by
  rw [← Hom.rg_arrow, ← Hom.rg_arrow, ← Arrow.rg_comp, ← Arrow.rg_comp, w]

open CxSh

variable {A B : Type*} [CommRing A] [CommRing B] {σ : A →+* B}

namespace Cx.MapDevissage

attribute [local irreducible] CxSh.Hom.rg CxSh.Arrow.rg

variable [X.Scalar A] [Y.Scalar A] [Z.Scalar A]
  [X'.Scalar B] [Y'.Scalar B] [Z'.Scalar B]
variable (P : MapDevissage.{max s u, max t v} σ)
variable {f : X.Arrow X'}

lemma rg_iff_qiso {g : Y.Arrow Y'} {a : X.Hom Y} {b : X'.Hom Y'}
    (hf : f.Semilinear σ) (hg : g.Semilinear σ)
    (ha : a.Linear A) (hb : b.Linear B) (qa : a.Qiso) (qb : b.Qiso)
    (w : b.arrow.comp f = g.comp a.arrow) :
    P.good f.rg ↔ P.good g.rg :=
  P.iff_qiso hf.rg hg.rg ha.rg hb.rg qa.rg qb.rg (comm_rg w)

lemma rg_short {f : X.Arrow X'} {g : Y.Arrow Y'} {h : Z.Arrow Z'}
    {i : X.Hom Y} {p : Y.Hom Z} {i' : X'.Hom Y'} {p' : Y'.Hom Z'}
    (e : CxSh.ShortExact i p) (e' : CxSh.ShortExact i' p')
    (hf : f.Semilinear σ) (hg : g.Semilinear σ) (hh : h.Semilinear σ)
    (hi : i.Linear A) (hp : p.Linear A) (hi' : i'.Linear B) (hp' : p'.Linear B)
    (wi : i'.arrow.comp f = g.comp i.arrow) (wp : p'.arrow.comp g = h.comp p.arrow)
    (hz : P.good h.rg) : P.good f.rg ↔ P.good g.rg :=
  P.short e.rg e'.rg hf.rg hg.rg hh.rg hi.rg hp.rg hi'.rg hp'.rg
    (comm_rg wi) (comm_rg wp) hz

lemma rg_cut (hf : f.Semilinear σ)
    (bx : X.BoundedAbove) (bx' : X'.BoundedAbove) (n : ℤ)
    (h : ∀ i ≥ n, P.good ((f.term i).single i).rg) :
    P.good (f.restrict (CxSh.cut.mapsTo f n)).rg := by
  obtain ⟨a,ha⟩ := bx
  obtain ⟨b,hb⟩ := bx'
  by_contra hn
  have climb (i : ℤ) (hi : n ≤ i) :
      ¬P.good (f.restrict (CxSh.cut.mapsTo f i)).rg := by
    induction i,hi using Int.leInduction with
    | base => exact hn
    | succ i hi ih =>
      exact mt (P.rg_short
        (CxSh.cut.shortExact X rfl) (CxSh.cut.shortExact X' rfl)
        (hf.restrict _) (hf.restrict _) ((hf.term i).single i)
        (CxSh.Subcomplex.linear_inclusion _) CxSh.cut.linear_proj
        (CxSh.Subcomplex.linear_inclusion _) CxSh.cut.linear_proj
        (f.restrict_inclusion _ _ _ _).symm
        (CxSh.cut.naturality f i).symm (h i hi)).mp ih
  let m := max n (max a b + 1)
  apply climb m (le_max_left ..)
  refine P.zero (hf.restrict _).rg (acyclic_rg_stalk ?_) (acyclic_rg_stalk ?_)
  · intro p i
    have := CxSh.cut.zero_of_lt ha (show a < m by unfold m; omega) p i
    infer_instance
  · intro p i
    have := CxSh.cut.zero_of_lt hb (show b < m by unfold m; omega) p i
    infer_instance

lemma rg_of_terms (hf : f.Semilinear σ)
    (bx : X.Bounded) (bx' : X'.Bounded)
    (h : ∀ i, P.good ((f.term i).single i).rg) :
    P.good f.rg := by
  obtain ⟨a,ha⟩ := bx.1
  obtain ⟨b,hb⟩ := bx'.1
  exact (P.rg_iff_qiso (hf.restrict _) hf
    (X.cut (min a b)).linear_ι (X'.cut (min a b)).linear_ι
    (CxSh.cut.ι_qiso (fun p i hi => ha p i (lt_min_iff.mp hi).1))
    (CxSh.cut.ι_qiso (fun p i hi => hb p i (lt_min_iff.mp hi).2))
    (f.ι_restrict _)).mp (P.rg_cut hf bx.2 bx'.2 _ (fun i _ => h i))

lemma rg_truncLE (hf : f.Semilinear σ)
    (bx : X.HBoundedBelow) (bx' : X'.HBoundedBelow) (n : ℤ)
    (h : ∀ i ≤ n, P.good ((f.H i).single i).rg) :
    P.good (f.restrict (CxSh.truncLE.mapsTo f n)).rg := by
  obtain ⟨a,ha⟩ := bx
  obtain ⟨b,hb⟩ := bx'
  let m := min n (min a b - 1)
  suffices ∀ j, m ≤ j → j ≤ n →
      P.good (f.restrict (CxSh.truncLE.mapsTo f j)).rg from
    this n (min_le_left ..) le_rfl
  intro j hj
  induction j,hj using Int.leInduction with
  | base =>
    exact fun _ => P.zero (hf.restrict _).rg
      (acyclic_rg_stalk (CxSh.truncLE.acyclic_of_lt ha (by unfold m; omega)))
      (acyclic_rg_stalk (CxSh.truncLE.acyclic_of_lt hb (by unfold m; omega)))
  | succ i _ ih =>
    intro hi
    apply (P.rg_short
      (CxSh.truncLE.shortExact X _) (CxSh.truncLE.shortExact X' _)
      (hf.restrict (CxSh.truncGEKer.mapsTo f _)) (hf.restrict _)
      ((hf.H _).single _)
      (CxSh.Subcomplex.linear_inclusion _) CxSh.truncLE.linear_proj
      (CxSh.Subcomplex.linear_inclusion _) CxSh.truncLE.linear_proj
      (f.restrict_inclusion _ _ _ _).symm
      (CxSh.truncLE.naturality f _).symm (h _ hi)).mp
    exact (P.rg_iff_qiso (hf.restrict _) (hf.restrict _)
      (CxSh.Subcomplex.linear_inclusion _) (CxSh.Subcomplex.linear_inclusion _)
      (CxSh.truncGEKer.qiso_inclusion rfl) (CxSh.truncGEKer.qiso_inclusion rfl)
      (f.restrict_inclusion _ _ _ _).symm).mp (ih (by omega))

lemma rg_of_H (hf : f.Semilinear σ)
    (bx : X.HBounded) (bx' : X'.HBounded)
    (h : ∀ i, P.good ((f.H i).single i).rg) :
    P.good f.rg := by
  obtain ⟨a,ha⟩ := bx.2
  obtain ⟨b,hb⟩ := bx'.2
  exact (P.rg_iff_qiso (hf.restrict _) hf
    (X.truncLE (max a b)).linear_ι (X'.truncLE (max a b)).linear_ι
    (CxSh.truncLE.qiso_iff.mpr (fun p i hi => ha p i (max_lt_iff.mp hi).1))
    (CxSh.truncLE.qiso_iff.mpr (fun p i hi => hb p i (max_lt_iff.mp hi).2))
    (f.ι_restrict _)).mp (P.rg_truncLE hf bx.1 bx'.1 _ (fun i _ => h i))

end Cx.MapDevissage

/-! ### Finiteness -/

namespace AbSh

/-- Finiteness of cohomology of an abelian sheaf. -/
abbrev IsHFinite (A : Type*) [CommRing A] (F : AbSh S) [F.Scalar A] : Prop :=
  (F.single 0).Rsections.IsHFinite A

lemma IsHFinite.single {F : AbSh S} [F.Scalar A] (h : F.IsHFinite A) (m : ℤ) :
    (F.single m).Rsections.IsHFinite A :=
  Cx.IsHFinite.of_equiv h (· - m) sub_left_injective fun i =>
    { F.shiftEquiv (sub_add_cancel i m) with map_smul' := shiftEquiv_smul _ }

end AbSh

namespace CxSh

variable [X.Scalar A] [IsNoetherianRing A]

lemma isHFinite_terms (b : X.Bounded) (h : ∀ i, (X.term i).IsHFinite A) :
    X.Rsections.IsHFinite A :=
  (Cx.MapDevissage.hFinite (RingHom.id A)).rg_of_terms
    (f := Arrow.id X) Arrow.linear_id.semi b b (fun i => (h i).single i)

lemma isHFinite_H (b : X.HBounded) (h : ∀ i, (X.H i).IsHFinite A) :
    X.Rsections.IsHFinite A :=
  (Cx.MapDevissage.hFinite (RingHom.id A)).rg_of_H
    (f := Arrow.id X) Arrow.linear_id.semi b b (fun i => (h i).single i)

lemma isHFinite_cut (b : X.BoundedAbove) (n : ℤ)
    (h : ∀ i ≥ n, (X.term i).IsHFinite A) :
    (X.cut n).cx.Rsections.IsHFinite A :=
  (Cx.MapDevissage.hFinite (RingHom.id A)).rg_cut
    (f := Arrow.id X) Arrow.linear_id.semi b b n (fun i e => (h i e).single i)

end CxSh

/-! ### Ordinary base change -/

namespace AbSh.Arrow

variable {F : AbSh S} {G : AbSh T} [F.Scalar A] [G.Scalar B]
variable {U : Sh S} {V : Sh T}
variable {f : F.Arrow G}

lemma isBC_shiftEquivOn (k : Sh.Piece f.base U V) {i j m : ℤ} (e : i + m = j) :
    IsBC σ (((f.single m).onCochains k).H j) ↔ IsBC σ (f.HOn k i) :=
  IsBC.iff_equiv_square
    { F.shiftEquivOn U e with map_smul' := shiftEquivOn_smul U e }
    { G.shiftEquivOn V e with map_smul' := shiftEquivOn_smul V e }
    (f.shiftEquivOn k e)

lemma hbc_singleOn (hf : f.Semilinear σ) (k : Sh.Piece f.base U V)
    (h : ∀ i, IsBC σ (f.HOn k i)) (m : ℤ) :
    ((f.single m).onCochains k).HBC σ :=
  ⟨(hf.single m).onCochains k, fun i =>
    (isBC_shiftEquivOn k (sub_add_cancel i m)).mpr (h _)⟩

lemma hbc_single (hf : f.Semilinear σ)
    (h : ∀ i, IsBC σ (f.H i)) (m : ℤ) :
    (f.single m).rg.HBC σ :=
  hbc_singleOn hf _ h m

end AbSh.Arrow

namespace CxSh.Arrow

variable [X.Scalar A] [X'.Scalar B] {f : X.Arrow X'}

lemma hbc_terms (hf : f.Semilinear σ) (flat : σ.Flat)
    (b : X.Bounded) (b' : X'.Bounded)
    (h : ∀ i j, IsBC σ ((f.term i).H j)) :
    f.rg.HBC σ :=
  (Cx.MapDevissage.hbc flat).rg_of_terms hf b b' fun i =>
    AbSh.Arrow.hbc_single (hf.term i) (h i) i

lemma hbc_H (hf : f.Semilinear σ) (flat : σ.Flat)
    (b : X.HBounded) (b' : X'.HBounded)
    (h : ∀ i j, IsBC σ ((f.H i).H j)) :
    f.rg.HBC σ :=
  (Cx.MapDevissage.hbc flat).rg_of_H hf b b' fun i =>
    AbSh.Arrow.hbc_single (hf.H i) (h i) i

lemma hbc_cut (hf : f.Semilinear σ) (flat : σ.Flat)
    (b : X.BoundedAbove) (b' : X'.BoundedAbove) (n : ℤ)
    (h : ∀ i ≥ n, ∀ j, IsBC σ ((f.term i).H j)) :
    (f.restrict (cut.mapsTo f n)).rg.HBC σ :=
  (Cx.MapDevissage.hbc flat).rg_cut hf b b' n fun i e =>
    AbSh.Arrow.hbc_single (hf.term i) (h i e) i

end CxSh.Arrow

end OAI.NumberTheory.Transcendence
