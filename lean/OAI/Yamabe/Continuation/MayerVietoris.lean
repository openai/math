module

public import OAI.Yamabe.Cohomology.CohomologyAlgebra
public import Mathlib.Topology.Separation.Regular
import OAI.Yamabe.Cohomology.ExactSequence

namespace OAI

/-!
# Mayer–Vietoris for Alexander–Spanier cohomology

For a two-open cover of a normal space we have a short exact sequence of
(total) cochain complexes; gluing uses a subordinate 0-cochain. The
connecting morphism is right-linear over global classes.
-/

set_option autoImplicit false

noncomputable section

namespace Yamabe.Continuation.RationalCohomology.LoopCohomology

open Set Topology Yamabe.Cohomology.AlexanderSpanier

variable {X : Type} [TopologicalSpace X]

@[expose] public section

structure Cover (u v : Set X) : Prop where
  left : IsOpen u
  right : IsOpen v
  union : u ∪ v = univ

def incl (u : Set X) : C(u, X) := ⟨_, continuous_subtype_val⟩

variable (u v : Set X)

def L : C(↥(u ∩ v), u) := .inclusion inter_subset_left

def R : C(↥(u ∩ v), v) := .inclusion inter_subset_right

theorem pull_L (a : H X) : H.pull (L u v) (H.pull (incl u) a) = H.pull (incl (u ∩ v)) a :=
  (H.pull_comp ..).symm

theorem pull_R (a : H X) : H.pull (R u v) (H.pull (incl v) a) = H.pull (incl (u ∩ v)) a :=
  (H.pull_comp ..).symm

end

namespace Cover

variable {u v : Set X}

private theorem res_eq (hu : IsOpen u) (a b : cochainComplex X) :
    cochainComplex.pull (incl u) a = cochainComplex.pull (incl u) b ↔ ∀ x ∈ u, GermEq x a b := by
  rw [cochainComplex.pull_eq (show IsOpenMap (incl u) from hu.isOpenMap_subtype_val)]
  exact Subtype.forall

private theorem separated (c : Cover u v) {a b : cochainComplex X}
    (h : cochainComplex.pull (incl u) a = cochainComplex.pull (incl u) b)
    (h' : cochainComplex.pull (incl v) a = cochainComplex.pull (incl v) b) : a = b := by
  rw [res_eq c.left] at h
  rw [res_eq c.right] at h'
  exact GermEq.ext fun x => (show x ∈ u ∨ x ∈ v from c.union.ge (mem_univ _)).elim (h x) (h' x)

private theorem cut [NormalSpace X] (c : Cover u v) :
    ∃ t : cochainComplex X, (∀ x ∉ u, GermEq x t 0) ∧ (∀ x ∉ v, GermEq x t 1) := by
  have h : vᶜ ⊆ u := fun x hx =>
    (show x ∈ u ∨ x ∈ v from c.union.ge (mem_univ _)).resolve_right hx
  obtain ⟨w, hw, hvw, hwu⟩ := normal_exists_closure_subset c.right.isClosed_compl c.left h
  refine ⟨cochainComplex.embed (w.indicator 1), fun x hx => ?_, fun x hx => ?_⟩
  · rw [← map_zero cochainComplex.embed, cochainComplex.near_embed]
    have hx' : x ∉ closure w := fun h => hx (hwu h)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
    exact indicator_of_notMem (fun h => hy (subset_closure h)) _
  · suffices GermEq x (cochainComplex.embed (w.indicator 1)) (cochainComplex.embed 1) by simpa
    rw [cochainComplex.near_embed]
    filter_upwards [hw.mem_nhds (hvw hx)] with y hy
    exact indicator_of_mem hy _

private theorem pull_L' (u v : Set X) (a : cochainComplex X) :
    cochainComplex.pull (L u v) (cochainComplex.pull (incl u) a) = cochainComplex.pull (incl (u ∩ v)) a :=
  (cochainComplex.pull_comp ..).symm

private theorem pull_R' (u v : Set X) (a : cochainComplex X) :
    cochainComplex.pull (R u v) (cochainComplex.pull (incl v) a) = cochainComplex.pull (incl (u ∩ v)) a :=
  (cochainComplex.pull_comp ..).symm

private theorem glue [NormalSpace X] (c : Cover u v) {l : cochainComplex u} {r : cochainComplex v}
    (h : cochainComplex.pull (L u v) l = cochainComplex.pull (R u v) r) :
    ∃ a, cochainComplex.pull (incl u) a = l ∧ cochainComplex.pull (incl v) a = r := by
  obtain ⟨a, rfl⟩ := cochainComplex.pull_surjective (incl u) Subtype.val_injective l
  obtain ⟨b, rfl⟩ := cochainComplex.pull_surjective (incl v) Subtype.val_injective r
  rw [pull_L', pull_R', res_eq (c.left.inter c.right)] at h
  obtain ⟨t, htu, htv⟩ := cut c
  let z := t * (a - b) + b
  have ov (x) (hx : x ∈ u ∩ v) : GermEq x z b := by
    simpa using (GermEq.refl (a := t) |>.mul (GermEq.sub_zero.mpr (h x hx))).add (GermEq.refl (a := b))
  refine ⟨z, (res_eq c.left ..).mpr fun x hu => ?_, (res_eq c.right ..).mpr fun x hv => ?_⟩
  · by_cases hv : x ∈ v
    · exact (ov x ⟨hu, hv⟩).trans (h x ⟨hu, hv⟩).symm
    · simpa using ((htv x hv).mul (GermEq.refl (a := a - b))).add (GermEq.refl (a := b))
  · by_cases hu : x ∈ u
    · exact ov x ⟨hu, hv⟩
    · simpa using ((htu x hu).mul (GermEq.refl (a := a - b))).add (GermEq.refl (a := b))

/-! Product complex. -/

variable (P Q : RationalComplex.{0})

private def Pair : RationalComplex.{0} where
  carrier := P × Q
  p n := (P.p n).prodMap (Q.p n)
  d := P.d.prodMap Q.d
  project_comp m n x := by
    apply Prod.ext <;> simp [RationalComplex.project_comp] <;> split <;> rfl
  d_comp_d x := Prod.ext (P.d_comp_d x.1) (Q.d_comp_d x.2)
  d_project n x := Prod.ext (P.d_project n x.1) (Q.d_project n x.2)

private def fst : (Pair P Q).Hom P := ⟨LinearMap.fst .., fun _ => rfl, fun _ _ => rfl⟩
private def snd : (Pair P Q).Hom Q := ⟨LinearMap.snd .., fun _ => rfl, fun _ _ => rfl⟩

private theorem pair_zero (x : (Pair P Q).H) :
    x = 0 ↔ (fst P Q).onCohomology x = 0 ∧ (snd P Q).onCohomology x = 0 := by
  refine ⟨by rintro rfl; simp, ?_⟩
  obtain ⟨a, ha, rfl⟩ := (Pair P Q).cl_surjective x
  rw [(fst P Q).h_cl ha, (snd P Q).h_cl ha,
    P.cl_zero ((fst P Q).dx ha), Q.cl_zero ((snd P Q).dx ha), (Pair P Q).cl_zero ha]
  rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
  exact ⟨(s, t), Prod.ext hs ht⟩

private theorem pair_surjective (l : P.H) (r : Q.H) :
    ∃ x, (fst P Q).onCohomology x = l ∧ (snd P Q).onCohomology x = r := by
  have h : (Pair P Q).d (P.representative l, Q.representative r) = 0 := Prod.ext (P.dr l) (Q.dr r)
  refine ⟨_, ((fst P Q).h_cl h).trans (P.clr l), ((snd P Q).h_cl h).trans (Q.clr r)⟩

variable (u v)

private def f : (cochainComplex X).Hom (Pair (cochainComplex u) (cochainComplex v)) where
  f := (cochainComplex.pull (incl u)).toLinearMap.prod (cochainComplex.pull (incl v)).toLinearMap
  d _ := Prod.ext (cochainComplex.d_pull ..) (cochainComplex.d_pull ..)
  p _ _ := Prod.ext (cochainComplex.p_pull ..) (cochainComplex.p_pull ..)

private def g : (Pair (cochainComplex u) (cochainComplex v)).Hom (cochainComplex ↥(u ∩ v)) where
  f := ((cochainComplex.pull (L u v)).toLinearMap.comp (fst ..).f) -
    ((cochainComplex.pull (R u v)).toLinearMap.comp (snd ..).f)
  d x := by
    change (cochainComplex _).d (cochainComplex.pull _ x.1 - cochainComplex.pull _ x.2) = _
    rw [map_sub, cochainComplex.d_pull, cochainComplex.d_pull]; rfl
  p n x := by
    change (cochainComplex _).p n (cochainComplex.pull _ x.1 - cochainComplex.pull _ x.2) = _
    rw [map_sub, cochainComplex.p_pull, cochainComplex.p_pull]; rfl

private theorem g_apply (x : Pair (cochainComplex u) (cochainComplex v)) :
    (g u v).f x = cochainComplex.pull (L u v) x.1 - cochainComplex.pull (R u v) x.2 := rfl

private theorem fst_f (a : H X) :
    (fst ..).onCohomology ((f u v).onCohomology a) = H.pull (incl u) a :=
  (RationalComplex.Hom.comp_h ..).symm

private theorem snd_f (a : H X) :
    (snd ..).onCohomology ((f u v).onCohomology a) = H.pull (incl v) a :=
  (RationalComplex.Hom.comp_h ..).symm

private theorem g_h (x : (Pair (cochainComplex u) (cochainComplex v)).H) :
    (g u v).onCohomology x =
      H.pull (L u v) ((fst ..).onCohomology x) - H.pull (R u v) ((snd ..).onCohomology x) := by
  obtain ⟨a, ha, rfl⟩ := (Pair _ _).cl_surjective x
  rw [(g u v).h_cl ha, (fst ..).h_cl ha, (snd ..).h_cl ha,
    H.pull_cl _ ((fst ..).dx ha), H.pull_cl _ ((snd ..).dx ha), ← map_sub]
  rfl

variable {u v} [NormalSpace X]

private theorem short (c : Cover u v) : RationalComplex.ShortExact (f u v) (g u v) where
  inj _ _ h := separated c (congrArg Prod.fst h) (congrArg Prod.snd h)
  surj a := by
    obtain ⟨x, rfl⟩ := cochainComplex.pull_surjective (L u v) (Set.inclusion_injective inter_subset_left) a
    exact ⟨(x, 0), by rw [g_apply u v (x, 0)]; simp⟩
  middle y := by
    rw [g_apply, sub_eq_zero]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨a, hl, hr⟩ := glue c h
      exact ⟨a, Prod.ext hl hr⟩
    · rintro ⟨a, rfl⟩
      exact (pull_L' ..).trans (pull_R' ..).symm

public def δ (c : Cover u v) : H ↥(u ∩ v) →ₗ[ℚ] H X :=
  (short c).δ

public theorem on_δ (c : Cover u v) {k : ℤ} {x : H ↥(u ∩ v)}
    (hx : (cochainComplex _).ClassHasDegree k x) : (cochainComplex X).ClassHasDegree (k+1) (c.δ x) :=
  (short c).maps_classHasDegree hx

public theorem atX (c : Cover u v) (a : H X) :
    H.pull (incl u) a = 0 ∧ H.pull (incl v) a = 0 ↔ ∃ x, c.δ x = a := by
  rw [← fst_f u v, ← snd_f u v, ← pair_zero]
  exact (short c).atX a

public theorem restrict_δ (c : Cover u v) (x : H ↥(u ∩ v)) :
    H.pull (incl u) (c.δ x) = 0 ∧ H.pull (incl v) (c.δ x) = 0 :=
  (c.atX _).mpr ⟨x, rfl⟩

public theorem lift (c : Cover u v) {l : H u} {r : H v}
    (h : H.pull (L u v) l = H.pull (R u v) r) :
    ∃ a, H.pull (incl u) a = l ∧ H.pull (incl v) a = r := by
  obtain ⟨b, rfl, rfl⟩ := pair_surjective _ _ l r
  rw [← sub_eq_zero, ← g_h] at h
  obtain ⟨a, rfl⟩ := ((short c).atY b).mp h
  exact ⟨a, (fst_f ..).symm, (snd_f ..).symm⟩

public theorem atInter (c : Cover u v) (x : H ↥(u ∩ v)) :
    c.δ x = 0 ↔ ∃ l r, H.pull (L u v) l - H.pull (R u v) r = x := by
  rw [δ, (short c).atZ]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨_, _, (g_h u v b).symm⟩
  · rintro ⟨l, r, rfl⟩
    obtain ⟨b, rfl, rfl⟩ := pair_surjective _ _ l r
    exact ⟨b, g_h u v b⟩

public theorem projection (c : Cover u v) (x : H ↥(u ∩ v)) (a : H X) :
    c.δ (x * H.pull (incl (u ∩ v)) a) = c.δ x * a := by
  obtain ⟨z, hz, rfl⟩ := (cochainComplex X).cl_surjective a
  obtain ⟨b, w, h, rfl⟩ := (short c).lift x
  rw [δ, (short c).δ_eq h, H.pull_cl _ hz,
    ← cochainComplex.cl_mul ((short c).dgy h) (by rw [cochainComplex.d_pull, hz, map_zero]),
    ← cochainComplex.cl_mul ((short c).dx h) hz]
  let b' : Pair (cochainComplex u) (cochainComplex v) := (b.1 * cochainComplex.pull (incl u) z, b.2 * cochainComplex.pull (incl v) z)
  have he : (g u v).f b' = (g u v).f b * cochainComplex.pull (incl (u ∩ v)) z := by
    rw [g_apply, g_apply]
    simp [b', pull_L', pull_R', sub_mul]
  rw [← he]
  apply (short c).δ_eq
  have h₁ : (cochainComplex u).d b.1 = cochainComplex.pull (incl u) w := congrArg Prod.fst h
  have h₂ : (cochainComplex v).d b.2 = cochainComplex.pull (incl v) w := congrArg Prod.snd h
  apply Prod.ext
  · change (cochainComplex u).d (_ * _) = cochainComplex.pull (incl u) (w * z)
    simp [cochainComplex.d_mul, h₁, cochainComplex.d_pull, hz]
  · change (cochainComplex v).d (_ * _) = cochainComplex.pull (incl v) (w * z)
    simp [cochainComplex.d_mul, h₂, cochainComplex.d_pull, hz]

end Cover
end Yamabe.Continuation.RationalCohomology.LoopCohomology

end

end OAI
