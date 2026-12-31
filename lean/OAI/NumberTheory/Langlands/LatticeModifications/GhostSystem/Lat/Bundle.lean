module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Graded

import OAI.NumberTheory.Langlands.LatticeModifications.Modify
import OAI.NumberTheory.Langlands.HasRank.Spanning

/-! # Equivariant residue bundles and their quotients -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt LatticeModifications.Lat

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p] {X Y : Space k}
    {G : GD X} {H : GD Y} {s : GhostSystem p G n}
    {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (L M : s.Lat)

lemma down_shrink : Down n L (L.shrink 1) := fun _ _ _ => down_full.mpr rfl

lemma Down.shrink_le {L M : s.Lat} {r} (h : Down r L M) : L.shrink 1 ≤ M :=
  fun _ _ x => by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := (mem_transport ..).mp hv
    rw [scale_one]
    exact (h x).smul_mem hw

variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]

section
variable {L M} {r : ℕ}

lemma Down.hasRank (h : Down r L M) : (L.quot M h.le).val.HasRank r :=
  QC.HasRank.of_perfect p fun _ _ x => (h x).hasRank.equiv (L.quotEquiv M h.le x)

omit [PerfectLocal p G.arr] in
lemma Down.proj_eq_zero (h : Down r L M) (x : X A) (v : (L.atPt x).sub) :
    L.proj M h.le x v = 0 ↔ v.val ∈ (M.atPt x).sub := by
  rw [proj_apply, LinearEquiv.map_eq_zero_iff]
  exact stepQuot_eq_zero (leg_p ..) (h x).smul_mem _

end

/-- Reduction modulo p. -/
abbrev red : EQC G := L.quot (L.shrink 1) L.down_shrink.le

lemma hasRank_red : L.red.val.HasRank n := L.down_shrink.hasRank

/-- Projection to reduction. -/
abbrev residue (x : X A) :
    (L.atPt x).sub →ₛₗ[WittVector.constantCoeff (p := p) (R := A)] L.red.val.obj x :=
  L.proj _ L.down_shrink.le x

lemma residue_surj (x : X A) : Function.Surjective (L.residue x) := L.surj_proj _ _ _

lemma residue_ker (x : X A) (v : (L.atPt x).sub) :
    L.residue x v = 0 ↔ v.val ∈ (shrinkBy 1 (L.atPt x)).sub :=
  L.down_shrink.proj_eq_zero x v

lemma isBC_residue (x : X A) : IsBC (L.residue x) := by
  have h := (L.atPt x).isBC_red
  have sur : Function.Surjective (h.lift (L.residue x)) := by
    intro w
    obtain ⟨v,rfl⟩ := L.residue_surj x w
    exact ⟨_,h.lift_apply _ v⟩
  exact h.iff_bijective_lift.mpr
    ⟨(L.atPt x).rank_red.injective_of_surjective (L.hasRank_red x) sur,sur⟩

def redEquiv (x : X A) : (L.atPt x).Red ≃ₗ[A] L.red.val.obj x :=
  (L.atPt x).isBC_red.compare (L.isBC_residue x)

lemma redEquiv_red (x : X A) (v) :
    L.redEquiv x ((L.atPt x).red v) = L.residue x v :=
  (L.atPt x).isBC_red.compare_apply (L.isBC_residue x) v

variable {L}

lemma Rule.vanish {E : EQC G} (f : L.Rule E)
    (x : X A) (v : (L.atPt x).sub) (hv : v.val ∈ (shrinkBy 1 (L.atPt x)).sub) :
    f.app x v = 0 := by
  rw [← (L.isBC_residue x).lift_apply, (L.residue_ker x v).mpr hv,map_zero]

def Rule.desc {E : EQC G} (f : L.Rule E) : L.red ⟶ E :=
  L.desc _ L.down_shrink.le f (fun _ _ => f.vanish)

lemma Rule.desc_residue {E : EQC G} (f : L.Rule E) (x : X A) (v) :
    f.desc.hom.app x (L.residue x v) = f.app x v :=
  L.desc_proj _ L.down_shrink.le f (fun _ _ => f.vanish) x v

variable (L) (h : M ≤ L)

/-- Projection from reduction. -/
def π : L.red ⟶ L.quot M h :=
  (L.projRule M h).desc

lemma π_residue (x : X A) (v) :
    (L.π M h).hom.app x (L.residue x v) = L.proj M h x v :=
  (L.projRule M h).desc_residue _ _

lemma surjective_π : QC.Surjective (L.π M h).hom :=
  QC.Surjective.of_perfect p fun _ _ x w => by
    obtain ⟨v,rfl⟩ := L.surj_proj M h x w
    exact ⟨_,L.π_residue M h x v⟩

def Rule.restrict {L : s.Lat} (M : s.Lat) {E : EQC G} (f : L.Rule E) (h : M ≤ L) :
    M.Rule E where
  app x := (f.app x).comp (Submodule.inclusion (h x))
  map φ e _ := f.map φ e _
  act e _ := f.act e _

variable {L M} {L' M' : s.Lat}

/-- Comparator on quotients. -/
def cmp (h' : M' ≤ L') (a : L ≤ L') (b : M ≤ M') :
    L.quot M h ⟶ L'.quot M' h' :=
  L.desc M h ((L'.projRule M' h').restrict L a) (fun _ _ x _ hv =>
    L'.proj_zero M' h' _ (b x hv))

lemma cmp_proj (h' : M' ≤ L') (a : L ≤ L') (b : M ≤ M')
    (x : X A) (v : (L.atPt x).sub) :
    (cmp h h' a b).hom.app x (L.proj M h x v) = L'.proj M' h' x ⟨_,a x v.2⟩ :=
  L.desc_proj M h _ _ x v

def redMap (a : L ≤ L') : L.red ⟶ L'.red :=
  cmp L.down_shrink.le L'.down_shrink.le a (fun _ _ x => shrinkBy_mono _ (a x))

lemma redMap_residue (a : L ≤ L') (x : X A) (v) :
    (redMap a).hom.app x (L.residue x v) = L'.residue x ⟨_,a x v.2⟩ :=
  cmp_proj _ _ a _ _ _

variable {f : Y ⟶ X} (u : H.Map G f)

def Rule.pull {E : EQC G} (r : L.Rule E) :
    (L.pull u).Rule ((EQC.pull u).obj E) where
  app x := r.app (f.app x)
  map φ e _ := r.map φ (by rw [← f.naturality,e]) _
  act e _ := r.act (e.push u) _

omit [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr] in
include h in
lemma pull_le : M.pull u ≤ L.pull u :=
  fun _ _ y => h (f.app y)

variable (L M) [PerfectLocal p Y] [PerfectLocal p H.arr]

def toPull :
    (L.pull u).quot (M.pull u) (pull_le h u) ⟶ (EQC.pull u).obj (L.quot M h) :=
  desc _ _ _ ((L.projRule M h).pull u) (fun _ _ _ => L.proj_zero M h)

lemma toPull_proj (x : Y A) (v) :
    (L.toPull M h u).hom.app x ((L.pull u).proj _ (pull_le h u) x v) =
      L.proj M h (f.app x) v :=
  desc_proj _ _ _ _ _ _ _

instance : IsIso (L.toPull M h u) := by
  refine EQC.isIso_of_perfect p _ fun A _ x => ?_
  let e := (L.pull u).quotEquiv _ (pull_le h u) x
  let e' := L.quotEquiv M h (f.app x)
  have eq : (L.toPull M h u).hom.app x = e' ∘ e.symm := by
    funext m
    obtain ⟨v,rfl⟩ := (L.pull u).surj_proj _ (pull_le h u) x m
    refine (toPull_proj ..).trans ?_
    exact congrArg e' (e.symm_apply_apply _).symm
  rw [eq]
  exact e'.bijective.comp e.symm.bijective

def redPull :
    (L.pull u).red ≅ (EQC.pull u).obj L.red :=
  let e := asIso (L.toPull _ L.down_shrink.le u)
  e

lemma redPull_residue (x : Y A) (v) :
    (L.redPull u).hom.hom.app x ((L.pull u).residue x v) = L.residue (f.app x) v :=
  L.toPull_proj _ L.down_shrink.le u x v

end OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
