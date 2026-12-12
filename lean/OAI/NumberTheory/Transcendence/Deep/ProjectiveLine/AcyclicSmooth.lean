module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Acyclic
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.LocalSurj
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Smooth
import OAI.NumberTheory.Transcendence.Deep.Et.LocFlat
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-!
# Stability of acyclicity under smooth base change

Given `EtLineLocalSurj`, we show that acyclicity for constant mod-ℓ
coefficients (assuming a primitive root) is preserved by smooth
base change, for qcqs maps.

We first handle base change to the projective line. This can be tested
locally on the base, so we reduce at each point to the case where the
base is strictly local with center the image of that point, then apply
`EtLineLocalSurj`. Finally we cover a smooth morphism by charts étale
over iterated lines.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProjectiveLine

namespace OAI.NumberTheory.Transcendence.Et

variable {S T V X Y : Scheme.{0}}

private theorem qcqs {f : X ⟶ S} {g : T ⟶ S} [QuasiCompact g] [QuasiSeparated g]
    {j : Y ⟶ T} {i : Y ⟶ X} (sq : IsPullback j i g f) :
    QuasiCompact i ∧ QuasiSeparated i :=
  ⟨MorphismProperty.of_isPullback (P := @QuasiCompact) sq inferInstance,
    MorphismProperty.of_isPullback (P := @QuasiSeparated) sq inferInstance⟩

variable {ℓ : ℕ} [Fact ℓ.Prime]
variable [EtLocalBC.{0}] [EtLineLocalSurj]

local notation "Λ" => ZMod ℓ

/-! ## Projective line -/

attribute [local irreducible] CxSh.Arrow.rg

omit [EtLocalBC] in
private theorem local_augMap (z : KummerRoot.On ℓ S)
    {x : V ⟶ ProjectiveLine S} [StrictUniqueLift x] [Flat x] (v : V.GeomPt)
    (hv : IsStrictCenter v.center) (hs : IsStrictCenter (π S (x v.center)))
    {g : T ⟶ S} [QuasiCompact g] [QuasiSeparated g] (hg : Acyclic Λ g)
    {y : X ⟶ ProjectiveLine T} {h : X ⟶ V}
    (sq : IsPullback y h (map g) x) :
    (augMap X Λ).Qiso := by
  obtain ⟨i, hi⟩ := exists_mem_chart (x v.center)
  have hx : Lands x i := fun a _ =>
    (hv.specializes a).mem_open (x ⁻¹ᵁ chart S i).isOpen hi
  have hcenter : IsStrictCenter (v.push (x ≫ π S)).center := by
    rw [OverPoint.center_push, Scheme.Hom.comp_apply]; exact hs
  have qt := (acyclicAt_strict Λ hcenter).mp (hg.atPt _)
  have : Surjective (x ≫ π S) := by
    constructor
    intro s
    obtain ⟨a, _, e⟩ := Flat.generalizingMap (x ≫ π S) (a := v.center) (hs.specializes s)
    exact ⟨a, e⟩
  have : Surjective (y ≫ π T) :=
    MorphismProperty.of_isPullback (P := @Surjective)
      (sq.paste_horiz (isPullback_map g).flip).flip inferInstance
  have : Nonempty X := by
    obtain ⟨t⟩ := nonempty_of_augMap_qiso Λ qt
    obtain ⟨a, _⟩ := (y ≫ π T).surjective t
    exact ⟨a⟩
  intro n
  refine ⟨augMap_H_injective Λ n, ?_⟩
  rw [← pull_augMap (y ≫ π T), Cx.Hom.comp_H]
  exact (EtLineLocalSurj.surj z hx hv hs sq n).comp (qt n).2

private theorem projective_strict (z : KummerRoot.On ℓ S)
    {g : T ⟶ S} [QuasiCompact g] [QuasiSeparated g] (hg : Acyclic Λ g)
    (x : (ProjectiveLine S).GeomPt) (hs : IsStrictCenter (π S x.center)) :
    AcyclicAt Λ (map g) x := by
  obtain ⟨_, _⟩ := qcqs (isPullback_map g).flip
  rw [acyclicAt_loc Λ x (IsPullback.of_hasPullback (map g) x.locMap)]
  exact local_augMap z x.locPt x.strict_loc (by
    rw [← OverPoint.center_push, x.push_locPt]; exact hs) hg (.of_hasPullback ..)

omit [EtLocalBC] [EtLineLocalSurj] in
private theorem map_square {j : X ⟶ T} {u : X ⟶ V} {g : T ⟶ S} {f : V ⟶ S}
    (sq : IsPullback j u g f) :
    IsPullback (map j) (map u) (map g) (map f) := by
  apply IsPullback.of_bot _ _ (isPullback_map f)
  · rw [map_π, map_π]
    exact (isPullback_map j).paste_vert sq
  · rw [← map_comp, ← map_comp, sq.w]

/-- Acyclicity is preserved after passing to projective lines. -/
public theorem Acyclic.projectiveLine {g : T ⟶ S} [QuasiCompact g] [QuasiSeparated g]
    (hg : Acyclic Λ g) (z : KummerRoot.On ℓ S) : Acyclic Λ (map g) := by
  refine acyclic_of_center (fun p => ?_)
  obtain ⟨s, hs⟩ := OverPoint.center_surjective (π S p)
  obtain ⟨p', hx, hy⟩ := Scheme.exists_preimage_of_isPullback
    (isPullback_map s.locMap) p s.locPt.center (by
      rw [← OverPoint.center_push, s.push_locPt, hs])
  obtain ⟨y, rfl⟩ := OverPoint.center_surjective p'
  refine ⟨y.push (map s.locMap), ?_, ?_⟩
  · rw [OverPoint.center_push]
    exact hx
  · obtain ⟨_, _⟩ := qcqs (isPullback_map g).flip
    have := StrictUniqueLift.base_change (isPullback_map s.locMap).flip
    have sq := IsPullback.of_hasPullback g s.locMap
    apply (acyclicAt_sul Λ (map_square sq) y).mp
    obtain ⟨_, _⟩ := qcqs sq
    apply projective_strict (z.pull s.locMap) (hg.sul sq)
    change π s.loc y.center = s.locPt.center at hy
    rw [hy]
    exact s.strict_loc

/-! ## Smooth -/

private def StableAt (ℓ : ℕ) (f : X ⟶ S) (p : X) : Prop :=
  ∀ (_ : KummerRoot.On ℓ S) {T Y : Scheme.{0}} {g : T ⟶ S}
    [QuasiCompact g] [QuasiSeparated g], Acyclic (ZMod ℓ) g →
    ∀ {j : Y ⟶ T} {i : Y ⟶ X}, IsPullback j i g f →
      ∀ x : X.GeomPt, x.center = p → AcyclicAt (ZMod ℓ) i x

omit [Fact ℓ.Prime] [EtLineLocalSurj] in
private lemma shrink {f : X ⟶ S} {p : X} (U : X.Opens) (hp : p ∈ U)
    (hU : StableAt ℓ (U.ι ≫ f) ⟨p,hp⟩) : StableAt ℓ f p := by
  intro z T Y g _ _ hg j i sq x hx
  obtain ⟨v, hv⟩ := OverPoint.center_surjective (X := U.toScheme) ⟨p,hp⟩
  have sub := IsPullback.of_hasPullback i U.ι
  have hu := hU z hg (sub.paste_horiz sq) v hv
  refine ((acyclicAt_etale Λ sub v).mp hu).of_eq ?_
  change (v.push U.ι).center = _
  rw [OverPoint.center_push, hv, hx]
  rfl

private lemma post_π {p : X} (r : X ⟶ ProjectiveLine S)
    (hr : StableAt ℓ r p) : StableAt ℓ (r ≫ π S) p := by
  intro z T Y g _ _ hg j i sq x hx
  have w : j ≫ g = (i ≫ r) ≫ π S := by rw [Category.assoc, sq.w]
  have pb := (isPullback_map g).flip
  obtain ⟨_, _⟩ := qcqs pb
  refine hr (z.pull (π S)) (hg.projectiveLine z) (?_ :
    IsPullback (pb.lift j (i ≫ r) w) i (map g) r) x hx
  refine .of_right ?_ (pb.lift_snd ..) pb
  rw [pb.lift_fst]
  exact sq

omit [Fact ℓ.Prime] [EtLineLocalSurj] in
private lemma stable_zero {f : X ⟶ S} [Smooth f] {p : X} (h : f.rdim p = 0) :
    StableAt ℓ f p := by
  obtain ⟨U, hx, he⟩ := ((f.smoothAt p).etaleAt h).nhds
  apply shrink U hx
  intro _ _ _ _ _ _ hg _ _ sq x _
  exact (hg.etale sq).atPt x

set_option maxHeartbeats 700000 in
private lemma stable_smooth {f : X ⟶ S} [Smooth f] {p : X} :
    StableAt ℓ f p := by
  induction e : f.rdim p generalizing X S with
  | zero => exact stable_zero e
  | succ n ih =>
    obtain ⟨_, hz⟩ := (f.smoothAt p).exists_chart
    obtain ⟨U, hp, a, h, w, _⟩ :=
      (hz.coord.restrict (e := fun _ : Unit => ⟨0, by omega⟩)
        (fun _ _ _ => rfl)).exists_affineSpace
    apply shrink U hp
    have v : U.ι ≫ f = (a ≫ ofAffine S 0) ≫ π S := by
      rw [Category.assoc, ofAffine_π, w]
    rw [v]
    apply post_π
    apply ih
    erw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale (ofAffine S 0), add_zero]
    have d : (a ≫ 𝔸(Unit; S) ↘ S).rdim ⟨p, hp⟩ = n+1 := by
      erw [w, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add]
      exact e
    have hd := Scheme.Hom.rdim_comp a (𝔸(Unit; S) ↘ S) (⟨p, hp⟩ : U)
    rw [AffineSpace.rdim, show Nat.card Unit = 1 by simp] at hd
    rw [hd] at d
    exact Nat.succ.inj d

/-- Acyclicity is preserved under smooth base change. -/
public theorem Acyclic.smooth {f : X ⟶ S} [Smooth f] {g : T ⟶ S}
    [QuasiCompact g] [QuasiSeparated g] (hg : Acyclic Λ g) (z : KummerRoot.On ℓ S)
    {j : Y ⟶ T} {i : Y ⟶ X} (sq : IsPullback j i g f) :
    Acyclic Λ i :=
  fun x => stable_smooth z hg sq x rfl

end OAI.NumberTheory.Transcendence.Et
