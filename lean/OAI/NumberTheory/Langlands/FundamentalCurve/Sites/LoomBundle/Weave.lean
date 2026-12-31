module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.Hem
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.Beam

/-!
# Equivalence between framed bundles and module formulation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle

open CategoryTheory

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

variable {ι j n : Type}

open scoped Matrix
open Pre

variable {S : Type} {P : Sheet D S}

variable {A B : (Slice P).Test} [Fintype ι] [DecidableEq ι]


variable [Fintype j] [DecidableEq j] [Fintype n] [DecidableEq n]

/-- On the slice site, the module given by the transition matrices. -/
abbrev weave (V : SheetBundle P ι) := hem (seam V)

variable {V : SheetBundle P ι} {W : SheetBundle P j} {R : SheetBundle P n}

def pins (a : V.Hom W) : Needle (seam V) (seam W) where
  val A := ⟨fun x => a.val ((base P).obj A) x (color A x),
    continuous_read (a.val ((base P).obj A)).continuous (lc_color A)⟩
  natural := by
    intro A B g x
    simp only [ContinuousMap.coe_mk]
    rw [color_map g]
    exact a.natural _ _ _

def weaveMap (a : V.Hom W) : (weave V).Hom (weave W) := stitch (pins a)

theorem weaveId : weaveMap (.id V) = .id (weave V) := stitch_id

theorem weaveComp (b : W.Hom R) (a : V.Hom W) :
    weaveMap (b.comp a) = (weaveMap b).comp (weaveMap a) :=
  stitch_comp (pins b) (pins a)

variable [IsSite D]


def strand (V : SheetBundle P ι)
    (A : (Slice P).Test) (f : (base P).obj A ⟶ X) (x) :=
  V.mat f x (dye A f x)

omit [IsSite D] in
theorem strand_factor (V : SheetBundle P ι) (g : A ⟶ B)
    (f : (base P).obj B ⟶ X) x :
    strand V A ((base P).map g ≫ f) x =
      (seam V).trans g x * strand V B f (locMap g x) := by
  rw [strand,dye_map,V.mat_comp,dye,locMap_map,Shuffle.apply_inv_apply]
  rfl

private theorem slide (a : Needle (seam V) (seam W))
    (A : (Slice P).Test) (f : (base P).obj A ⟶ X) (x) :
    a.val A x * (strand V A f x).val =
      (strand W A f x).val * a.val (plain P X (dye A f x)) (locMap f x) := by
  have h := one_dye (fun A f x =>
    (strand W A f x)⁻¹.val * (a.val A x * (strand V A f x).val))
    (by
      intro A B g f x
      rw [strand_factor,strand_factor,mul_inv_rev,Units.val_mul,Units.val_mul,
        ← Matrix.mul_assoc (a.val _ _),a.natural]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc _ ((seam W).trans g x).val,Units.inv_mul,Matrix.one_mul]) A f x
  simp only [strand, SheetBundle.mat_id, inv_one, Units.val_one, Matrix.mul_one, Matrix.one_mul] at h
  unfold strand
  rw [← h, ← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul]

theorem pins_bijective :
    Function.Bijective (pins (V := V) (W := W)) := by
  constructor
  · intro a b h
    apply SheetBundle.Hom.ext
    funext X
    exact ContinuousMap.ext fun x => funext fun s =>
      congrArg (fun a => a.val (plain P X s) x) h
  intro a
  let b : V.Hom W := {
    val X := ⟨fun x s => a.val (plain P X s) x,
      continuous_pi fun s => (a.val (plain P X s)).continuous⟩
    natural := by
      intro X Y f x s
      let A := plain P X (P.trans f x s)
      have ed : dye A f x = s := Shuffle.inv_apply_apply ..
      have h := slide a A f x
      rw [strand,strand,ed] at h
      exact h
  }
  refine ⟨b,Needle.ext ?_⟩
  funext A
  apply ContinuousMap.ext
  intro x
  have h := slide a A (𝟙 _) x
  simp only [strand, SheetBundle.mat_id,Units.val_one,locMap_id,
    Matrix.mul_one, Matrix.one_mul] at h
  let y (s) := a.val (plain P ((base P).obj A) s) x
  have e : y (dye A (𝟙 _) x) = a.val A x := h.symm
  rw [dye_id] at e
  exact e

theorem weave_bijective (V : SheetBundle P ι) (W : SheetBundle P j) :
    Function.Bijective (weaveMap (V := V) (W := W)) :=
  (stitch_bijective (seam V) (seam W)).comp pins_bijective

theorem weave_rank (V : SheetBundle P ι) : (weave V).Rank ι :=
  hem_rank (seam V)


variable [Finite S]

theorem slice_monoColor (c : SheetConnected P)
    (test : ∃ X : D.Test, Nonempty X.base.space) : MonoColor (Slice P) := by
  intro r nat
  let w (X : D.Test) (x : X.base.space) (s) := r (plain P X s) x
  have key {X} (A : (Slice P).Test) (f : (base P).obj A ⟶ X) x :
      r A x = w X (locMap f x) (dye A f x) :=
    one_dye (fun A _ x => r A x) (fun g _ x => (nat g x).symm) A f x
  let a : SheetMap P (TransLaw.trivial D (Shuffle ℕ)) := {
    val := w
    locally X := locallyDiscrete (continuous_pi fun s => (r (plain P X s)).continuous)
    natural := by
      intro X Y f x s
      let A := plain P X (P.trans f x s)
      have ed : dye A f x = s := Shuffle.inv_apply_apply ..
      have h := key A f x
      rw [ed] at h
      exact h
  }
  obtain ⟨n,hn⟩ := c.rank test a
  exact ⟨n,fun A x => (key A (𝟙 _) x).trans (hn _ _ _)⟩

variable {G : Type} [Group G] [TopologicalSpace G] {L : TransLaw D G}
  {σ : Sheeting G S} {M : Vest (Slice (L.push σ))}

theorem weave_iso (u : Universal L) (h : M.Rank ι) :
    ∃ V : SheetRep σ ι, Nonempty ((weave (V.bundle L)).Iso M) := by
  obtain ⟨V,⟨p⟩⟩ := u.bundle_object (wreath h.torsor)
  exact ⟨V,⟨hemIso h (unwind _ _ p)⟩⟩

theorem weave_essSurj (u : Universal L) (c : SheetConnected (L.push σ)) (h : M.FLF) :
    ∃ (n : ℕ) (V : SheetRep σ (Fin n)), Nonempty ((weave (V.bundle L)).Iso M) := by
  obtain ⟨n,hn⟩ := h.uniform (slice_monoColor c u.hasTest)
  exact ⟨n,weave_iso u hn⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle
